import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4c112e94b252b94a652541a0468219c12e84b212b8494c4b81364824134ca5c13588210f083bb0f043bf4b192b649448ac4ad52501d18184493c1140454730046811704601402074819205872f02501720438111485c0d113291e301240a8029c0a6011c16f04cc0e4007001b006805f else 0x4d713534c693094bb92d04af925a1a2468c1a2c68a3255223331c63218ccc3e3298c3c4d1d24647b4cb72f3c56516b05ae16c45ab16b4c7516bcca44884c98116445a4880b9c2fe52bc495cb3a065418b064018f4c552eb4aed256047411e047c12105241472edd24347a4bb3031d21f) else (if page < 3 then 0x31b13a34c792f14b512c24a8925c251094725189453478d1d4e5534c492d1f23518c1324348f923f08fb23e893d310893f3110940311493c3104d1024f8c4334ad3a84d2d226221c86c22cc8b922dd3a74e4d34a48951f034847b01ec480433f8d0d496cd0c1d213924d2522447bd181 else 0x48a51f52b28ac22afcabd2bb0aed33ccaee2bc4cf433d8aef2bc8cf52be0cf73590cf8364d3cc4f1d3a64d893214c412f44b5d2c5497ca8b2a24a863324cca4bcca7632e0cbc35e52283280a652990a684e9131f4bc92d54b0c9f527d09f127ccc994efd3b84ea93964e1934d49311f3)) else (if page < 6 then (if page < 5 then 0x402c92624ac92724a892924a0fbf2290e813ea8feb396cfe21fc07f51fc87f41fcce033ee4e013ed47323e2468f1a486903c94ec13d54f213c80f673c8cf223d40f1f3da065e19886603d5859c3bd0e753cecf413948f383c9849a127049e3bc0386058ce993a50e6c01553c94e6534f else 0x30c0c2f30b909a42650d52fd908742f50ba397d0bc42ed0b42e38b8f2e4507d3828e08381d09441f8b33420107f2b88ae82b98f833dad0383db900c3dc4f3629b0a6f29c8a6b29c4a6a29b4a703bfc9ed27c09ec27b9021252494a253494b3f4cff93f3cfce4028fd13f40ff73fd8fcd) else (if page < 7 then 0x455cd324009004435d001401d0da43590064360d1b3f6cfda3f810b93f60fdd42d4fd942dcd0933e8cf133b0cef33b8ced443ccc53de0f7a3dd4f7c3dd90e33ddd0e4446ccaf3d7cf613d910d443f4f634464f303cd4f2f42ccf2d42c0f2e31b50ce42a10a742a90a9432d0ca4298c2d else 0x36c8db141c107141d113041c907544c5077457d07341d907844d116041e5135458516a36b4dac36ad12a44ad15c44b112e44bcda63694da4368cda1368912445acd99415905341550573640d8f3630d8d445d03d40fd03c40f90403584d5c357cd5e409902b456cd444069015406d0ea))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xf343cc0f2c3c93674ce52b70ad82b38ac62ae88e01ea8379196c65818685e1165057f15544ef125047f11503ed0a509d94f4107a2c4504c29650332744db836c0da83670d943598d4a34f8d2533e4cce32f8c9f322cc092f14b5625048ba20a480b16c84de0f1c2c90660150033cdb3 else 0x11d047311c046c11a0462118445e117445311484511158450113c44e113444c112c42c10ac42a109c423107441c106c41a10644181058414103440c102c40a10244081018404100440012603ec0fac3ea0fbc3e80f9c3e50f903e30f803df0f783d90f603d70f583d50f503d30f483d0) else (if page < 11 then 0x195462617885d2164c58e1664596161057e15f058115d055f157855a15505531548557154054f153854d153052d149451f14785221468516143c50e144850a1418598165455613b84ed13b04f113a84e9139c4e613944e213844e0124c48f123848b1228485121047e11f447c120447a else 0x1eac657194c652193c65a193864919206471918642190464018fc63e18e062e18b462c18a8629189062318886201874619186061718706161854614184c61218445f117c05ef17b45ec17a85e817805df17785dc176c5da17645d8175c5d0173c5ce17305cb17245c8171c5c4170c65c)) else (if page < 14 then (if page < 13 then 0x235c8952250891224088b2228889220c882220487f21c8864218085a2164858215c8562154854214883320b07e91f947e41f687d91f4c7d21f447cf1f287c21ef47af1ea47a81e9c7ac1e987a51e907a31e887a11e0477d1de47721db876a35b4000337cbe82e10add2b64acf24747e7 else 0x3094c213080c173058c153038bea2f88bdc2e18b822dbcb6e2db0b662b6cad72b58ad32b78ad22b68acd2b30acb2b14ac42b0cac02ae4ab82adcabc2ad8ab52ad0ab02abcaae2ab4aab2aa8aa62a94aa42a88aa12a80a9f246c91a2440909242090523a88df23788dd23708db23688d8) else (if page < 15 then 0x1d8cd0b3408cff3454d081abcd2d343cd0033f04da1370ca7136cca5328c3c30f143c431d8c7331c0cad3230c7d0b34c7431bc0da036c05029745a622b8a5b2000d7b2a10a030e10a81259c73600b0022008001d006472e010803200b4023005cd84367cd543544d503384cdd3370cd1 else (if page < 16 then 0x431d15142951453f28fb244dcf943e80f9f4470f4d44611094410efc42350fb42310f93b84dba413cf583fed04e3f5cfd640d8f293f550353bacefd3eccef6417cef9412902c3ea0fa63e60f963e54ef53bc4eef3b90ee2395cdff3758c7731e8d0531e4d0435e0d682f0cbc234a8d28 else 0x15b72258af32bd811c24d40b1283c9fb2bd4b0829f4af433a50633418d5b1a8cf6936e400631ed3cf2b9d1034409166459116345890c9454cff3)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x36c06d00d901b0023c03e007500e801c8036006b00d20194030806000bc016c02b805300a401440280036006a00d00198032010d00ee0224031006000bc017002d034d00b0015002700460088010000b80370074029c0088013001a000c007801d003600c80170028004c00900110020003800300029dd6 else 0xe601cb8396072a0e501c9839207220e341c6038a07080dd81b5036906d00cc018282e405a20b4016702cd05980af015202a304ca01a20e14161808700820ab004682e3046c08c801d82260066019c04a806300fe046404780cf0434086010301f803ec07c80f301e403c407780ec01d0039807180df0083) else (if page < 3 then 0x7201ec134825103320aec04e812104f20cd417f818b050204fc03a810105e205dc0ac82fd02120bec0fb801505f2057c051827b066604ac09d80a902460c14180803d006a04b4010801f0126011c075805f009600fc04b81430266041c0978149024a00bc0be814f026e00940a9878c0f141e203c30732 else (if page < 4 then 0x1cf439e07380e6c1c8c38e871c0e361b7436086b20d621abc051c104820102720c7c18b8d101a1801c46800cfe19f8006466101b9072605741ab80b702d20d3c10180e1029a00b414c824503d604d407a80a116a02d385a60b4a00d6049c0428163137426e04db09b412dc25604ab095412a425400ab8185 else 0x298452e8a5b14ac28044ff89fc13f00236064c07393b427544e989ce139a27304b6896c12d625a84b3808a819b03624a18013800b03aa05448b0115e22b84538897029f20a04138826104a203040088000ffe1ff00bdc10d8259068e03fc1b4835b01163b207630ec41d840b4c7430e841d043a0073f0e7c))) else (if page < 8 then (if page < 6 then 0x31d863a0c7318e031bc082cbc417862f085e08bc0177e2ec05d78bad17582eac5d50b9700af01625aa8b5416a62d485a88b5016802cfc59e8b3c16762ce45970b2d16582cac5948b28162a2c405870b0d16182c2c584000095ce05a20b7c0a5829b040a545014e817302b60d2ca8515042a0453f0a7d14ee else (if page < 7 then 0x37186e20dc11b7836ec6dd0db91b40031201b401182e906920a2c0b080ad01366c580659af035b86b48d681ab605e66988d2d1a5834a86940d201a2434446878d0e1a1634186828d041a0634086800cff19fa33f06758cea19d233a001bccaa194e32946518c89190c32106418c8118f631e863c8c7818ee else 0x3be477c0ef71dec3bd47788eef1ddc3ba87748ee81dce3b987728ee41dc63b8877080159d8e3af474980189ccc397872b8e561ca839387268e4b1c9039107210e3f1c7638186ff8dfe1bf837d86fa8df31be037b06f58de91bcc37886f08dda1bb237606eb8dd61baa37506e98dd21ba237406e70dcb1b8e)) else (if page < 9 then 0x3fc87eb8fd61faa3f307e58fca1f923ecc7d90fb11f603ebc7d70fad1f583ea07d30fa31f443e847d00f9f1f3c00927ce80399f383e6c7cd0f991f303e5c7cb0f951f283da47ad8f591eb03d5c7a900409e9e3d387a68f4c1e583ca87948f281e4e3c7878e8f1c1e363c0478001769dfc3bf477e0efb1df4 else (if page < 10 then 0x44dc89b111f2238446888c110c2212441c883110422064408880910021fe43f887e10fb21f243e086490c8218e431886290c4214a429085190a2214242808489090211e4238846908c20de418c82f905a209e413882510440009410881b1035206440c4818102e205800527ff0ffd1ff83fec7fa8ff41fe6 else 0x5600abf957d2af855eca5c14b7296c52d0a5914b0295a52a8a5394a3293e526ca4b9493290c51aca259444279e4f388b3116422c645888aa115322a2453c8a31145228645088a0113f227c44f489e113a2272))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x14c2ac02f82ac008c0b108940ea06381b6033c2ac01582ac01502ac02502ac0ab02ac0ab02ac0ab02ac0ab02ac024c22702582ac0ab005f024809c01640bf005009b015c1e902280da07b4247049408606d4099026000c002c0e600540a80040011003400f04902500ab00010038151 else 0x4382ac0ab02ac0ab00d50ab02ac0ab02ac02542ac04d42ac0ab00dc0ab02ac0ab02ac0ab02ac0ab006301402ac06b42ac0ab02ac0ab02ac0ab02ac0ab02ac03802ac0ab016b05b01b00ab00a000482ac02940d40ab00b906bc2ac0244055025c2ac014405d042c02201800cd0100215) else (if page < 3 then 0xab00890ab02ac02b82ac05202ac0ab02ac0ab00df0ab02ac03301b102980e2051c0ad03042ac021412202200db053408c03c82ac02402ac02c82ac02840ef021c0d6023c2ac023409a02882ac033808b027c0b80ab02ac04dc0520ab01290ab02ac0ab00240ab00ab02382ac0ab00b0 else 0xab02ac0ab02ac02a42ac0ab02ac0ab02ac035c2ac0ab02ac0ab02ac0ab02ac0ab02ac0ab01230ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab00e40ab02ac0ab01270ab02ac0ab02ac0ab02ac0ab02ac0ab02ac04a00bb0ab02ac04d82ac0ab02ac02d01b70ab00c00ab02ac)) else (if page < 6 then (if page < 5 then 0xab02ac02900b70ab02ac0ab02ac0ab02ac0ab00bd0ab02ac0ab02ac0ab02ac0ab01100ab02ac0ab00bc0ab02ac0ab02ac0ab00d80ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac04442ac0ab02ac0ab02ac0ab02ac05e80f10ab014b03740f0 else 0x2d40ac02a80a704482ac069c0af0ab02050ab01b40ab02ac01702ac05382ac0ab02ac0ab02ac041814f0ab02ac0ab02ac0ab02ac01842ac0ab02ac02e82ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac047014905300d90ab02ac0ab02ac0ab02ac06c82ac0ab02ac0ab00b3) else (if page < 7 then 0xab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab010d0ab02ac0ab02ac0ab02ac04302ac03842ac0ab02ac037801c05181b3043c2ac0ab02ac0ab02ac0ab02ac0ab00b6028c2ac0ab02ac0ab02ac0ab02ac0ab02ac03b82ac0ab02ac03b42ac0ab02ac0ab02ac0ab02ac0ab009e0ab009d else 0xab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac038c2ac0ab02ac0ab02ac0ab00620ab02ac))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac else 0xab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac) else (if page < 11 then 0xab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac else 0xab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac)) else (if page < 14 then (if page < 13 then 0xab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac else 0xab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac) else (if page < 15 then 0xab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac else (if page < 16 then 0xab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac else 0x2ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x5042774109ad0425f41096d042534108ed0010004101f00f007003001050018004101f00f00700300104101f80ec03f3b09acec25f3b096cec23b3a03d00f807803b01900a80357607b01d806eec0f603b015dd80ec05601bbb03d80f40777603d01d806eec07a03b015db81dc06e017b701b809c02f6e03f01b805edc07203700bcd425f35096cd423bc4082031016cbc25b2f08ecb815c06e01f00c005e02a0136f01780ac01f2d08ecb00d803c01800b40540240064b015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00b40540240064b015806c01e00c005a0240066d016809401bac07602f015eb01d80b4057d80bc05a02b9402a00d003801800a404c0249402a00d003801800a4048008f806c02e00f8e027007802000e806802800c8e02700b803c010007402800c8d845e3409a02d007803801b009002ad80ec03a01b8b843e2c09602b0078030017009001a8804401e009c402200f004c201100780261c08e02700b803c00f005001a780bc02200f9a02d0088036d00e803401724022009002d2011004801720110048016480a4012007,0xd670d510d3b0d250d0f0cf90ce30c7f0c1b0bed0bd70bc10bab0b950b310b020ad30aa40a750a460a1709e809b9098a095b0945092f091908eb08d508bf085b082d081707b3074f06eb0687062305bf059105630535050804a40440041403b0034c033602d202a4028e022a01fc01cf01a2013e011000e200b50087005a002e0000) else (0x1610a7d8429b610a0d842776109ad8425f61096d8423b6007001840bc05c02c01400416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041840be05d02cd7c22f0207f030817ebc0de030017c0b4056027007abc0de03f017c0b4056027007bf81840be04ffe06102f816f0817c0b604fae852eba11bae843e040fa06102ed701b807c03001740b40540265701b807c02e81680a804c00e7d02e813403bf40ba05500efd030817403b840ba04d00ee102e815403bf40c205d02ae102e816c03bf40c205d02dd6422f020790308166b00d803001640ac0540240062b00d803c01640ac0540240062a6117e206102881278814409e04da784b69e11da703380dc05e028013c094046de05f027803ef813c08e00fde04f025803ef813c09600fa685069a135a684b69a11da601b00b8050026812808800ca603300b8050026812808800ca603300d8050026812808800ca603300d805c028013408800cda04d02280368813408a00dda05d026812e9611ba5843f5813c09a04bb204902280268e117,0xc850c6f0c590c430c2d0c170c010beb0bd50b710b0d0aa90a450a170a0109d2096e090a08dc08ae0880086a0854083e080f07ab0747071906eb06bd068f06610633060505d705c10592052e04ca04b4048604580442042c03c8039a036c033e031002fa02e402ce02b8025401f0018c012800fa00cc009e00880072004400160000)) else (if page < 3 then (0x5d01e807c03c01d40e406402a5c42c3710a0dc426b71097dc425b71094dc423b7007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c03401400610207103681a7881bc0da069b78576de14bb7846ede10f8103f81c40df6e07701f80e006f035019809d6e07701f80e006f035019805d6e07701c00de06a033013805d6e07701f80e006f035013805d6e07701f80e006f033013805d6e07701f80de06a033013805dfc0de067017ff037819c09ffc0de06b017ff03781ac09ffc0e206f017ff03881bc09fc40de067017f1037819c09ffc0e206f033f103781ac05fc40de06b027ff03881bc0d76d0b1db42976d08bdb01d807c03801b40d40640165b01d807c03681a80c804c01671036813405bf40e206d016f103681ac05b690b1da42bb690a5da422f69087c081e40e2069b403a00e00690330190090028b403a00f00690330190090028e206902480a7c81c40d2065f2071034819ece11de206f034819ecc0e603b01b80d0067023009ac615db1852ec6117b1843ec6103,0xc8b0c270c110bfb0be50bcf0bb90ba30b8d0b290ac50a6109fd09ce09a0098a0974095e0948091908b5085107ed0789072506c1069306650637060905db05ad057f0551052304f504c704990483046d045703f3038f03610333030502ef02d902c302ad02970268020401a0017201440116010000d2006e00580042002c00160000) else (0xc0845f0210fc0040010207e03e01e00e0040c0040010207e03e01e00c0040c0040010207e03e01c00c0040c0040010207c03c01c00c0040810388184083020790308106040f2071030c081f40c20418103e81c40830207d0388186040fa079030c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8186040fe07d03cdfc2f37f0b8dfc2c37f0a7dfc2837f09ddfc26b7f097dfc25b7f08edf81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc07f03d01d80dc05e01f7f03d81bc0bf0207f037817efa135be03f010007d03d01d00b803cfa0750368176040fa07502ec081f40f6075bd845ef40fa03f01f00f6072035016bf81ec0b603bfa07b02d80eff81f40f603bbc8586f2141bc84d6f212fbc84b6f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e3c81d40d2059ba85b6ea169ba858eea15dba8566ea14bba846eea10f,0xbc80bb20b9c0b380ad40a700a0c09dd09ae097f0950092108f208c3089408650836080707d807a9077a074b0735071f070906f306dd06c706b1069b0685066f060b05a70543051504e604d0046c043e040f03e003ca03660338030a02dc02c602b0029a0284026e020a01a6014200de00b0009a0084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0xf107782c415f7c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177702f815e0aa053023805dde0b1057829fb01780ad055029011802ced056829411bda0ad0558297ac1760af055dd82bc15608bbb05782b4157700b005482981480880147402e01600a90530290051d00b805482981480880147402e01600a90530220051d00b805802a41480880145b82bc14e087e705b82a414f6e0a9053821edc15e0a9053f202b01500a50510210049010708304143c00a104f027013009001070030014209e04e0240041c00c00508270130090010708304142099e10508264123c20c105082778414209d04ce0828413a099e1060828413fc20a104f82670414209f04ce0828413e09da104f8274133c20df050827ef814009f04d025811c01ede05f028013e096047007b7817c09f04d025811c01ee106e828413bb80bc04e826812808c00e6e828413a095a104e825411bba0a104e826f6c17609f04ddd827c13608bbb04f8274137c20d90508266e014009904b0250110018d805c026412c0940440063601700a004c8258110018d9050826412ba809c04c025412408400a67027812008f045021801d9e0af048823ebc13e091047d6827412208dc6053025811c088043801b02175c085770214b,0xf6c0f3d0ee70e910e3b0de50d8f0d390d0a0cb40c850c560c270bf80bc90b730b1d0ac70a710a1b09ec09bd098e095f090908d90883082d07d707a80779074a071b06ec06bd068e065f0630060105d2057c052604d004a1044b041c03ed03be038f03600331030202ac0256020001d1017b012500f600c700980042002c00160000) else (0xee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013b7c19e0cb063e8833c1960c7fd076837419bd80dc06803341940c40267683341960c5ed0688334197a20cf066832f3c19a0cb045f5833c19a0cbdb0678334197f20e906c8327a01a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e9064831c18bae0cf063821f5c1920c7043e7832418e087e7067832418fa20cd0648317341920c5022f283341920c5d5066832418b820be05e02e01600a00204001820be05e02e016004080030417c0bc05c02800810106082c41437e0bb057827ffc17e0bb05bdf82ec16e09fbf05d82dc15f820bf05d827fe817c0bc05d82c815409afb05d826c077f60bb05580efec17e0bb01ddf82ec13603bfb05e82ec0777a0bb04d80eef41760ab01ddf82f417603bf605f02e016e0b2053025bdc16e0a701bfb82fc16e037bf05b829c06f7e0b905b80de020f106082c7001620ae05602a0120030f005882b81580a804800c3c01800b105702b0120030f006002c41580a804800c3c41820b1054f883041620adf105882b4153820b105682a7c41820b1057f882c415e0a9c105882bc153e20b105782b7041620af056d882bc15a0a9,0xe340dde0d880d320d030cd40ca50c4f0c200bf10bc20b930b640b350b060ab00a5a0a0409d509a609770948091908ea08bb088c085d080707b00759072906fa06cb069c066d063e05e805b9058a055b052c04fd04ce049f0470041a03eb03bc038d035e032e02d80282022c01d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x10107e83c41dbe00ed07503901980ac0367e83b419a0adfd076839415bfa0ed0728337c41da0cd056fe83c41da0adfd07883b419be20ed0728337f41da0eb056f883b41d60cdf807803a41cc0e406401a3e41d20c9054f883a41920a9f907883a4153f20f10748327a41ca0c9054fc83a41ca0a9f10748394193d20e706482a7c41d20e7064fb03b81d00e706302980cde80ec07403941880a40324001c20de06e03601a0060e106f03701b00d00500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c10107083741b3fc0e006f83681ac0ce02f7f837c19e09fff06f835c13fbe0d7067827ffc1be0db04fef836c19e09fff06f836c19fc20df067827ffc1c20df067ff83841be0dbe006e83681a80cc04e0173f41ba0cd04efe83741aa09dfd070837413bfa0e106e8337f41c20dd06afe83741b609dfd07083741b7f20d90648267e41c20d904cf08364192099f90708364193b20d50648267e41b20d5064ec835c192099f406e03601aa0c404a0153c41c20d1066f8834419a0c9e10688334193e20d10678327841a20cf064f8834419e0cde1068833c19ba20cf0668327b81a00cf065031811c04e,0xdc10d910d3b0d0c0cdd0cae0c7f0c500c210bf20bc30b940b3e0b0f0ae00ab10a820a530a2409f509c60997094108eb0894083e07e707900739070906b306840655062605f705c80599056a053b050c04b604870458042903fa03cb039c036d033e030f02e002b102820253022401ce019f01700141011200e300b4008500560000) else (0x8083f81f00f007003001010107e03e01e00e00600202020f10708306020f90708306020f90788306020f90788386020fd0708306020fd0788306020fd0788386020fd07c8306020fd07c83c6020ff0708306020ff0788306020ff07c8306020ff07c8386020ff07c83c6020ff07e8306020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fdfe0f7077837ffc1f60ef06fff83ec1ee0ef8083fc1de0df8083fc1ee0df8083fc1f60df8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83ec1da0dd8083fc1fa0fbfe07e03ec1e40ea06d01ebfc1f60eb05dfe83ec1b60bbfd07d83ac177fe0fd07d82ee000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907a03a01b00b803c4041f20f706cff83dc1ae0b7ff07b839c16ff20f706b82dfe41ee0e705bff83e41ee0b78003c41dc0ec07403400e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1e20ed07482c6020f107782c6020ff07883bff81e00ef075039819c06eff07783ac15fe20ef06782bffc1e20ef057ff83c41de0cf,0xf1c0ec50e6e0e3e0e0e0dde0dae0d7e0d4e0d1e0cee0cbe0c8e0c5e0c2e0bfe0bce0b9e0b6e0b3e0b0e0ab70a600a0909da09ab097c094c091c08ec0895083e07e70790073a06e306b40684062e05ff05d005a10572051b04c4046e041703e703b80389035a032b02fc02a5024f01f801a101720142011200bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x2b813809801700700315809c04c00b0038018a804e026005001c00c4f027013001e00e0063f81f809303f01f3f81c009303f0183f018009303e0103e018009303c0103c018009303801038018009303001033818009302701030015c09302000bb0015009302000a3e0146078009ff027812607e00f7e027812607c00f60027812604000f56027812602c00f7e027012607c00e70027012606000e60027012604000e4f027012601e00e7e026012607c00c70026012606000c60026012604000c4f026012601e00c7c028c1200780086782ec16e04f01d80df741b7e283138a044dd82eb7603adb82db6e036808207fc0fffa07dfb03dfc81e7c40e3de06fed036f481a7840c3be05fdd02eec81675c0af9a04dcb025e3811ebc05f5a02dab015d480a67403b3601b9700bc880463c01f1a00d89004c041fc0fc0780380180080,0xa0209b90970092708de08a20866082a07ee07b20776073a06fe06c206930657061b05df05a30567052b04ef04b30477043b03ff03c30387033e0328031202fc02e602d002ba02a4028e02790264024f023a0225021001fb01e601d101bc01a70192017d01680153013e0129011400ff00ea00d500c000ab00960081006c00570000) else (0x1f80ce04c01f009c018f806702600f004e00c7003381300600270063f819809803f0130031e00cc04c01c0098018fe06402600fc04800c7e032013007c0240063c01900980380120031c00c804c0180090018fe06002600fc04000c7e030013007c0200063e018009803c0100031e60c004c0100031800980398100031e00c004c01c0080018e006002600c004000c67030013004e0200063301800980260100031900c004c0120080018fe05702600fc02e00c7e02b813007c0170063e015c09803c00b8031c00ae04c018005c018c0057026008002e00c7f02b013007e0160063f015809803e00b0031f00ac04c01e0058018ac04c01cc058018f005602600e002c00c7002b013006001600633015809802600b0031800ac04c0100058018fe05402600fc02800c7e02a013007c0140063e015009803c00a00315009803980a0031e00a804c01c0050018e005402600c002800c6602a013004c01400630015009802000a00315c0a804c00b8050018ac054026005802800c7f028c13007e00c7f027813007e00f0063f013c09803e0078031f009e04c01e003c018f304f026003c018f004f02600e001e00c70027813006000f00633013c09802600780319009e04c012003c018c004f026008001e00c57027813002e00f0062b013c09801600780315009e04c00a003c018fe04e02600fc01c00c7e027013007c00e0063e013809803c0070031380980398070031e009c04c01c0038018e004e02600c001c00c67027013004e00e00633013809802600700318009c04c0100038018,0x11e5119c1153110a10c11078102f0fe60f9d0f540f0b0ec20e790e3d0e010db80d6f0d260cdd0c940c4b0c020bb90b700b270ade0a950a4c0a1009c7097e093508ec08a3085a081107d5078c074306fa06b10668061f05e3059a0551050804cc0483043a03f103a8035f031602cd0284023b01f201a9016d012400db009200490000)) else (if page < 11 then (0x7c028c13c07800f64028c13c04800f56028c13c02c00f54028c13c02800f7f03f013807e03e0073f01f009c03e01e0039fc0f304e01f8039f80f304e01f0039f80f004e01f00e001cfe07002700fc06000e7c03801380780300073cc1c009c0300073f019c09c03e0138039fc0c804e01f809001cfc06402700f804800e7003201380600240073f818009c03f0100039f80c004e01f008001cf806002700f004000e79830013804000e78030013807002000738018009c03001000399c0c004e013808001ccc060027009804000e6403001380480200073f015c09c03e00b8039800ae04e010005c01cfe05602700fc02c00e7e02b013807c0160073cc15809c01600738015809c03000b0039800ac04e010005801cfe05402700fc02800e7e02a013807c0140073cc15009c01400738015009c03000a0039800a804e010005001cfe05182700fc01cfc05182700f801cc0051827008001cfe04f02700fc01e00e7e027813807c00f0073e013c09c03c0078039e609e04e0078039e009e04e01c003c01ce004f02700c001e00e66027813804c00f00732013c09c02400780398009e04e010003c01cae04f027005c01e00e56027813802c00f0072a013c09c0140078039fc0fc04c01f80f8018fe07c02600fc07800c7e03e013007c03c0063f813007e0398063f013007c0398063f81e009803f01c0031f80f004c01f00e0018fe07002600fc06000c7e038013007c0300063e01c009803c0180031e60e004c0180031e00e004c01c00c0018,0x1163112710eb10af1073102a0fe10fa50f690f200ed70e8e0e520e090dc00d770d2e0ce50c9c0c530c170bce0b850b3c0af30aaa0a610a1809cf0986094a090108b8086f082607ea07a10758071c06e006a4065b061205c9058d054404fb04b20469042003d7038e034502fc02b3026a022e01f201a90160011700ce008500490000) else (0x6002a01460400147f03f013c07e03e007bf81f009e03f01e003df80f804f01f00f001efe04f01f80e601efc07982780f801efc04f01f00e601efe07802780fc07000f7e03c013c07c038007be01e009e03c01c003de009e03981c003dfc0e004f01f80c001efc07002780f806000f7c038013c078030007b8013c073030007bc01c009e038018003df80ce04f01f009c01efe06602780fc04c00f7e033013c07c026007be019809e03c013003de00cc04f01c009801ee006602780c004c00f7f032013c07e024007bf019009e03e012003df00c804f01e009001ef006402780e004800f66032013c04c024007bf818009e03f010003df80c004f01f008001ef806002780f004000f79830013c04000f6002780e604000f78030013c070020007b8018009e030010003d9c0c004f013808001ecc060027809804000f64030013c048020007bf815c09e03f00b803df80ae04f01f005c01ef805702780f002e00f7802b813c070017007b8015c09e03000b803d980ae04f013005c01ec0057027808002e00f7f02b013c07e016007bf015809e03e00b003df00ac04f01e005801ef005602780e002c00f7002b013c060016007b3815809e02700b003d980ac04f013005801ec8056027809002c00f6002b013c040016007bf815009e03f00a003df80a804f01f005001ef805402780f002800f7802a013c070014007b8015009e03000a003d980a804f013005001ec8054027809002800f6002a013c040014007ab815009e01700a003d580a804f00b005001efe05182780fc01e,0x11cb118f114610fd10b41078103c10000fb70f6e0f250ee90ea00e570e0e0dd20d890d400cf70cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098b094f091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085003c0000))) else (if page < 14 then (if page < 13 then (0xc806002b80900400177f03e015807e03c00b3f01f00ac03e01e0059fc0ac03f01cc059f80ac03e01cc059fc0f005601f80e002cfc07802b00f80700167c03c015807803800b3f81c00ac03f0180059f80e005601f00c002cf807002b00f006001678038015807003000b3f81980ac03f0130059f80c805601f009002ce006402b00c00480167f030015807e02000b3f01800ac03e0100059f00c005601e008002cc005601cc08002cf006002b00e004001670030015806002000b3381800ac0270100059900c0056012008002cf805702b00f002e0166002b815804001700b3f81f80a803f01f0051fc0f805401f80f0028fc07c02a00f80780147e03c015007c03800a3e01e00a803c01c0051fc0e005401f80c0028fc07002a00f80600147c038015007803000a3c01c00a80380180051f80ce05401f009c028fe06602a00fc04c01470033015006002600a3801900a80300120051fc0c005401f8080028fc06002a00f80400147c030015007802000a3cc1800a802000a30015007302000a3c01800a80380100051c00c00540180080028ce06002a009c04001466030015004c02000a3201800a80240100051f80ae05401f005c028e005702a00c002e0146002b815004001700a3f01580a803e00b0051c00ac0540180058028c005602a008002c0147c028c0f0073f8078028c0f0070f8070028c0f0060f8066028c0f004cf8064028c0f0048fc060028c0f8040f8060028c0f0040f0060028c0e0040f8057028c0f002ef8054028c0f0028,0x1170112710de10951059101d0fd40f8b0f420ef90eb00e670e1e0dd50d8c0d430cfa0cb10c680c2c0be30b9a0b510b080abf0a760a2d09e4099b0952090908c00877082e07e5079c0753070a06c10678062f05e605aa056e052504dc0493044a040103b8036f032602dd0294024b021c01e001a40168012c00f000b40078003c0000) else (0x7f03f019c07e03e013bf81f00ce03f01e009df80f806701f00f004efe07803380fc0700277e03c019c07c038013be01e00ce03c01c009df80e006701f00c004efe07e03300fc07c0267f03300fc0730267f03c019807e0380133f81f80c803f01f0091fc0f806401f80f0048fc07003200f80600247c03801900780300123c01c00c80380180091f80ce06401f009c048fe07e03000fc07c0207f03e018007e03c0103f01f00c003e01e0081fc0c003f01cc081f80f306001f0081f80c003e01cc081f00f306001e0081fc0f006001f80e0040fc07803000f80700207c03c01800780380103f81c00c003f0180081f80e006001f00c0040f807003000f00600207803801800700300103f819c0c003f0138081f80ce06001f009c040f806703000f004e02079833818004e0206703000e604e02078033818007002701038019c0c00300138081fc0cc06001f8098040fc06603000f804c0207c03301800780260103301800730260103801980c003001300819c0cc0600138098040fe06403000fc0480207e032018007c0240103e01900c003c0120081e00c806001c0090040e006403000c004802067032018004e0240103301900c00260120081fc0f805701f80f002efc07c02b80f80780177e03c015c07c03800bbf81c00ae03f018005df80e005701f00c002ef007002b80e00600177f032015c07e02400bbf81800ae03f010005df80c005701f008002ef806002b80f00400176002b80e604001778030015c07002000bb801800ae030010005d980c0057013008002e,0x11cb1182113910f010a7105e10150fcc0f830f470efe0eb50e6c0e230dda0d910d480cff0cb60c6d0c310bf50bb90b7d0b340aeb0aa20a590a1009c7097e093508ec08a30867082b07e207990750070706be0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700db009200490000)) else (if page < 15 then (0x37819c04fbc0d2067ea06d032f503481979c0cfca065b101c80d4066032008b981af5819f5819738196d812c0377c0b601bf605f02ddd02d806fd81740b77c0ba05bae04700bdf02b805ec815c02fd40ba055ea05902add02c81576c0b7ae057d502ad480e405a02b01500256c0ab5c0ab4a06501a80b404c025802a940ca035016809c04b00551818c056027012008e006fa03d01dfa03b00efa03b016c101e80ee080e4053ea075bd01edc80e66807401e00e006402400a7501ef6037019da029012c500680162802400b2802400b500480174012005a3011c280163002cc00b6005e005fe07e03e00fc07c03c7f03f01e607e03e7f03f01e007e03e01c3f81f00f003f01e00e1f80f807801f00f0070fe07e03800fc07c0307f03e01c007e03c0183f01f00e003e01e00c1f00f007001e00e0060,0x9aa0989096809470926091108fc08b2089e088a087608620841082007ff07de07bd079c077b075a0739071806f706d606c106ac0697064d0639062505ce0577052004ff04df04bf049e047d04680453043e03e703d303b30393037203510331031202f402df02ca02b702a502940284023b01ff01b6016d012400db009200490000) else (if page < 16 then (0x3b41d60cbfb07683afdc1ce0c7f7077839fa41ce0a7ed0728297b41d20e5f207503981c80a2e7051f2828fec1be0dbdd06d826f7c1ba0dbf706f835f7c1b20d7dd06a8257741aa0c5f506c8357641aa0c5dd06c8357c81b40d606a024b901a80cc0640314109fa0bd05dde82ec13b7a0bb056e082f4177f20b9054e082e4153f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f504afa82969412bea0bdbd04afa82e6ec16e0b3e50548296b41520a5ab051d3828e94147aa09d04aea826412b3a09904acd824e541274608ba3043d18217a81940abf40ea055fa075032f903a8157c81d40cbf40f2075ea073de06b025ed035812fd81b40d7bc0da06b,0x81a07f807d607b407920770074e072c06f006db06c606a406820660063e061c05fa05d805b605940572053604ed04cb04a9048704650443042103ff03dd03bb03990350033b0326031102fc02e702d202b0028e026c02570242022d020b01e901c701b2019d01880173015e013d011c00fb00da00b9009800840063004200210000) else (0x1f00f0070030417a0b005181e00c204101800b401bf00c1058028c1180780167c03041620a303c0107e01e20c105181e0083f00c105181e008200cf8060828c0f004101f80bfe01e00c8060828c0f00450088027e01820bc058028c0f004101d7c02e01600a304881e0082039f80708304146078020eec182041f805181e008203df806082fc146078020c001c20de06803341460a004c81836e0c105ff141f00a303c0196000fd07883b819e0cd05801c3e01780a303c0104043c20df06a028c13f4409204502181090201100480140060027141f00a303c0157881b6e106082f81780b80580103f81f00f707903981adfa0f506afe83e41ebf60f3f7079fa83cfec1d60cbfb07783afb41d60ab,0x86d07c90773072a06e10698064205d2056f050c04c304a00464041b03aa0387034a02e6029d0261022501db019e0188013200e900c700a50090007b0066004400220000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1057 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5559 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank) i else 0x101000100000002200100080000000001000002000000020001200000002000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5560 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5560 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5560 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5560 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5560 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5560 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5560 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5560 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5560 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5560 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5560 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5560 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5560 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5560 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5560 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5560 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 33, refAt (1024+i.val)<5560 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1057) : refAt i<5560 ∧ rawSeed i=rootMask (refAt i) := by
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
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5560, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1057) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5560, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1057
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f7817980bde05ba03968177c0dbc05df03710177c1b5c0fe102ed816f80bb605ce02ed83e980bb606e203ba8173c182405cf0473040d40b7e0c0a02df82378206a0417020b016f40b86088e02e1822080b86087a02e182db80b860d4202e1826d80b86057e02e1811d808c205bf0303016fc0bfc05bf0245016fc083c05bf07c7016fc094405bf036101d24082e05ee020b817c8082e041602df817580b7e05ae02df816880b7e0f8e02df812880b7e06a202df81d280b7e06ce06268169c107405a707570169c1cd405a704230169c111c05a704410169c10f405a707750169c1e3405a707910169c033c05a704270169c03ac05a704390169c0af405a702cf0169c09ec05a702d70169c05cc05a702eb0169c1f0c05a702d10169c0d9c054502d1830380b4608e2081a8167c10f4059f06250167c1afc059f07c30167c0d9c054502bd835380af60fa602bd81e080af6077602bd81d680af606e202bd835480af6028a06a2813dc10b404f70447013dc110404f702d5013dc0c0c04f702ff013dc09ec057b062d015ec17fc057b0631015ec1fc4057b07d3015ec0f04057b07fd01dd409ee088e027b8220809ee087a027b821d809ee0f86027b813d80af6053e02bd81b380a8e087a02a3821d80a8e074a02a381d580a8e064202a3815180af6049202bd811881262053f06db014fc1b34053f07d3014fc0dc40775027b83e1809ee082e027b8217809ee028a027b814b809ee04f2027b81b3809ee0756027b81528097204f305c5013cc0d0c0db902618130809e60c4a02798360809e60d72027981b2809e606e20279818780e5a04c302ed0130c0bf404c3020f0130c098404f3035b013cc0d9404f30357013cc18b404f305ff03f840986072e0261817880b8a041f05bf0107c0d0c0da101018216804060202020f8107809860c4a02618360809860d72026181b880986061e026181b280e5a04a3031b0128c0c8409c1024582e280916066e06c68107c10b4041f00b10080408360d6e020d835f8083607ea06b88104c10b4041304170104c000c041300050104c001c041304090104c02cc0413020b0104c0824041b06270106c18bc041b06250106c0a6c041b06290106c0c14041b036101c84082e0d3e020b82db8082e0d42020b83528082e09b6020b819b8082e05da020b811d8082e063e034e8104c001c041304030104c04540413035f0104c0b3c041307af0104c0d4c041302ef0171405ce0f6201738316805ce08ce017382ff805ce0c6201738317805ce0c4a01738258805ce04a2017383e9805ce0f8e01738173805ce0f7e017383d181f5a022b0003008ac1c94022b0443008ac2054022b043d008ac1f0c022b011500b9c1afc02e704df00b9c0d9c02e7032101d2404560e4a0115822180456102a0115821e804560f860115800180456000e01158201804560606011581748045605d60115817380456022a017381b3805ce05be017381d5805ce062e01738190805ce10120173822781f5a022b0725008ac110c022b0815008ac10f4022b0403008ac1c6c022b0713008ac181c022b06d3008ac11c4022b07f1008ac206c022b02570103402ce085a00b38080802ce016200b38312802ce0d7e00b3826f802ce0f9600b28080c10b40203069f0080c16dc020303010080c0bec020303430080c0c1c020306a90080c05140d4500b38058802ce0d7e00b381b3802ce064203a48058c0c0c060100af816f802be05a602e08047c1a74011f06b10047c188c011f04dd0047c0c84011f03670047c1f1c0749008d820e8024a0107041b0041c1e1c0e8500778205801de0e2e00778389801de0e96007780598005a00e3082d0038401ce0fda007383cb801ce060a0073818481f5200df006f0039c1f7c00e707db01a4401be0fda006f83cb801be103a006f8413801be0696006f818e81f52009307ef0024c1fb40093042901b4400e6048a0039818e80852006304070018c1e6c006307990018c08240063021d0107400a6087a00298223800a6057a04408013c10bc004f00af00b64002e0f56000b83d48002e041a000b81c2809e20013043b0004c0a7c08790001841c80006080a0001841d800060c220001841e80006107e0001802480006105a0001822380006102a0001822180006088a00018417800060c1e0001841c800061076000183088000600120001820280006107a0001841f8000603e600018414800060fde000183f6800060f56000183d480006005200018225800060016000183068000605a20001830580006106a0001808a8000606d2000181308000608220001839b800060e5200018013800060002003180b9800c6106e003180b5800c60c0600318216809ea0053083d0014c2104005308330014c00a4006300010018c1cc410610001841e8000610820001841980006103e0001841680006088e0001840a8000608860001822280006105e000183078000610720001841d800060c22000180048000603e60001841180006102e0001841480006105600018000801ca0053083d0014c20a4005307ab0014c1ea4005308370014c01bc005306030014c15fc0053020b013e40026011a00098058800260c1a000981688182a0003017b0000c03ec000300770000c10140003083f0000c1844000307270000c183c000306130000c1194000307ef0000c1fb40003071d0000c00e4000301290000c023c000301270000c00c40003060d0000c0b440003060b0000c0454000303690000c05ac000302610000c1044000300270000c00a4000300830000c00040013077f0004c03a4001300eb0004c1dcc001304230004c1d7c001301010004c0424001308190004c002401990115821480456022a0260801cc05ec00730079001cc105400730611001cc1eac007307a9001cc05a40073016d001cc10a40073042d001cc098400730729001cc00e40c03002b0300c09ec0c05026183d4809860f4e02618300809860f9202608420c20e4108304050420c20f41083083f0420c20bc1083060f0420c20ec1081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2fb816980bee040602fb80fc80bee084e02fb816780bee05ae02fb813d80bee02e602fb817580bee0f8602fb816880bee06ce02a28179c1d5c05e707890179c1cd405e7017f0179c032c011d02dd820e80b76060602dd817480b7605fe02dd810780b7606d602dd817980b7605ba0396817cc1d5c05f30735017cc108c05f30443017cc205405f3043d017cc1e3405f30791017cc1dec05f3008d017cc023c05f300cf017cc10e405f3042700754064e08620192817bc10a4023102ef816880bbe05be02ef81f080bbe07ea06ca8176c0bb405df06c10177c1b0c05df07d30177c0eb4078102ed820e80bb605aa02ed816b80bb6060602ed817680bbe0f3602ef817580bbe05fe02ef810780bbe05de) (ReplayFast.packedGroup 2 0x11583bd804560ef20115821780456028a0115817d805a2016700030059c0014016700070059c1c94016704430059c2054016704470059c11040167043d0059c1c8c0167071b0059c02cc022b011500b940bee088e02fb822080bee084602fb839a80bee0f2202fb815e80bee0f1a02fb83ba80bee087a))))
def a0 : List (Nat × Nat) := [(0,0xf8060828c0f0041), (4,0x6dc17e0b9), (5,0x3c419e0b0057828c12202e), (19,0xb802000e206e036013c09a030), (20,0x6dc17e0af), (24,0x6702ec15a0a304e826c11e08d), (28,0x70832417009904b0244110018), (36,0xf807803a41900a3), (55,0x100070834018a0a3050027c132060), (56,0xdd850008203e01e00e0060020), (57,0x1c20d4068833c18a0a3), (59,0x3901680ac05400f006002e005), (65,0x29406f02d013809600a), (70,0x5300d8050026812808800c), (71,0x4001e80cc06002dc0f004c0240100050018), (87,0x3a01b00cd0648318110048), (88,0x77033c19a0ca064831811c04e), (89,0x10007a03901ac0cd06483181800ac04b02380f8078037813808002f00f0044012005), (128,0x40019a0ca063030011c07c03801bc09c04802000bc05001e), (138,0x6dc2e0160080035819a0c706002b013809a04b024011c08804201d40e206f03281780ba05a02c014009c04802000c005e028012008003c018), (185,0x1e80e406b03341960c005d82dc1580a804201f00f004e02000a0048018), (201,0x5e010007903b01a00b0038), (260,0x4001e80dc06b033418c0c0056025811c07803801bc0c8060027010006002f00f0044012005), (261,0x2000f4077037019e0cd064831c1800b704702100fc078038018009c04802000a003c018), (262,0x808338180078038018009c040), (263,0x78037c19e0c003f01c008001e), (290,0x7c037c19e0c003c018008001e), (296,0x3e41b20c90600180080018), (304,0x2000ee07503341960c9063030011c08803f01f00e004e024010005001e), (316,0x7c037c19e0c003f01e008001e), (317,0x36e10007a03901c00dc06783341940c9063830015809c04d025812008e04401f00f006f027010006002f014008003c018), (335,0x4001f00f406e03341800bb03e01e00e0040), (337,0x6dc2000f907a03a01c00c906002e013809a04b024011c078020008003c018), (350,0x8003d01b80cd064030017607c037812008002f), (359,0x6dc2000f407003381920c004e026812c09004701e009c040014008003c018), (360,0x3e018008a04302100f0040), (361,0x1b70b005701ac0cd063830015809c04d025812008e04402100ea06f03281780ba05a02c014009c04802000c005e028012008003c018), (366,0x4001dc0eb06e033c19a0c9063830011c07e038013808001e), (367,0x3c018008a04302100e0040), (368,0x6dc1900c004d025811c060024010003c018), (371,0x3f018008a04302100f8040), (374,0x2000f407703a81b80cd064831c1800bb04702100fc07c038013808001e), (375,0x2020c0045021810807e03c01c00c0040), (377,0x2e8100066030016e07803a81900ba04802000a003a018), (379,0x5a00e00690330190090028), (380,0xb005702980cc06001d40ca05e02e81680b00500250120088040014008003000c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb383c4802ce0eae00b3803b802ce0eb200b383ad802ce082a00b38205802ce000a00b38003802ce081200b38392802ce088600b3840a802ce088e00b38220802ce087a00b3838f802ce0e2a00b38059804060202012181008048604360121821c80486041201218090808ee0196023b82dc808ee09ba023b8356808ee057e023b811d808c2024304390090c01dc024307590090c108c024307250090c110c024308150090c10f40243043b0090c0144024300570090c102c0243071f0090c1c64024307150090c0bac024301930090c10a40243077d0090c0464024301210176c048c05db01250176c020c05db00cf0176c1dcc05db0781004640bae053602eb816e80bae07ea02eb81f781b6a053706c7014dc1b24053703eb03624086e085a021b820b8086e0f12021b83ab8086e00ee021b83ad8086e0e6a021b82118086e0e4a021b82218086e102a021b821d8086e087a021b802b8086e00a6021b82058086e088e021b82208086e0e3e021b838c8086e0e2a021b810d80a6e0f16029b814d80bae029a02eb80a480bae02e602eb83b980bae03ba02eb808380bae021202eb804180bae019e02eb804680bae085602eb817480bae0b8e02eb827580bae0d9202eb815f80bae047602308174c1f4c0775029b821180a6e0886029b840a80a6e088e029b822080a6e048a029b806280a6e05c2029b810680a6e04c2029b818480a6e05ba029b814d80ba6085602e9804980ba6083602e9817f80ba6066e02e9819a8172205370397014dc0e4c05370365014d40b76088e02dd822080b76087a02dd82df80b7609c602dd815f80b76047602308122c1ad4048b06b30122c1f4c048b03ad01e04086e085a021b839a8086e0846021b82218086e102a021b821d8086e087a021b802b8086e00a6021b82058086e088e021b82208086e05e6021b80478086e030a021b81028086e0196021b80628086e0106021b80fa8086e05c2021b80468086e02e6021b82158086e041a021b81308086e0612021b810d80916048a02dd810780b7606c203968130c111c04c304410130c10f404c305bb0130c137c04c302bf0130c08ec0461021b81a68086e06a2021b818d8086e043604e88106c1b24041b06cb0106c1f4c041b03ad01e0408060f120201838f808060e4a0201838c808060e2a020180a080806027602018169808060ee602018095808060126020180838020a0203042d0080c1cd4020304430080c20540203043b0080c10f4020300570080c014c0203076b0080c1db40203078d0080c1e44020307790080c1dec020301010100c10e4040301730100c0454040301590100c0584040301630100c020c05f1010182168040608860101840a8040608760101821e8040600ae0101802980406011e01018062804060126010180418040602c201018100804060202020d80ac8083603ea01728080c0514020301f9008a402ce085a00b38001802ce0f1200b383ab802ce00ee00b383ac802ce0eb600b38211802ce081e00b38392802ce088600b3840a802ce087a00b3821d802ce00a200b3802b802ce00a600b38205802ce000a00b38003802ce0e3600b3838c802ce083a00b380598040605a601018080808360872020d80b9808360412020d817080836041a026183c580986032602618067809860efa0261809180bda041b020d0130c0c0c04c30261016ec0bfc05bb02fd016ec0bac05bb02d7017740986048a026181078098607ea026181f081b2a041707570105c1e24041707350105c108c0417017f0105c0624019d02098213803aa0203041d0080c000c020307890080c1d5c020300770080c1d6c020307350080c108c020307250080c110c020308150080c10ec0203043d0080c015c020300530080c0014020300070080c111c020304410080c100c0203071b0080c1c64020302090080c1e2c020301010105c0534041701490105c05cc041707730105c077404170109006740406057a01018216804060202020b81768082e05ba020b83608082e0d86020b83e98082e075a03c08080c10b4020301010105c0984041707ff0105c2014041702e90105c0f140d8102098216808260006020983c4808260eae0209803b808260eb6020983a7808260e6a0209821180826081e020983928082608860209840a8082608760209821e8082600ae020980298082608160209800280826000e0209820480826088e02098220808260e360209817d80826018e020980d8808260412020b81708082e02e6020b810580c060b760301835b80c0609be0301815f80c0604760230817dc107405f70757017dc1e2405f70735017dc108c05f70447017dc110405f7043d017dc05fc05f702bd017dc0a7c05f70189017dc1f1c05f700cf017dc109c05f702a3017dc0d9c05f70361031440b4e0eae02d383c480b4e084602d380a080b4e027602d383b980b4e021202d3809280b4e031602d3813d80b4e0f1602d3806780b4e084e02d380f7803aa04f7042f013dc1d5c04f70789013dc1cd404f7017f013dc06c404f701b3013dc05a404f70429008b402ce083a00b38216802ce000600b383c4802ce0eae00b3803b802ce0eb200b383ad802ce084600b38392802ce088600b3840a802ce087600b3821e802ce00ae00b38029802ce0ed600b383b6802ce0f2200b383bc802ce0ef600b38059809ee0872027b808a809ee02e6027b80ac809ee02c6027b8067809ee084e00ea80b9c10dc037d01158217805a2016707910059c1e34016707750059c1db40167076b0059c10b4016700030059c1e24016707570059c01dc016707590059c1d6c0167074f0059c1cd4016704230059c1c94016704430059c20540167043b0059c10f4016700570059c014c0167040b0059c0014016700070059c1024016704470059c1104016707230059c100c0167071b0059c0af4016700b3008ac0b4c022b0163008ac080c022b011500b9c056402e7029f00b9c10dc02e701bf00b9c1f1c02e701f500b9c109c02e702cf00b9c0a8c02e7027b00b9c0d9c02e5) (ReplayFast.packedGroup 3 0x2f383e680bce087a02f383e080bce104a02f383d880bce078202f3808080bce075a02f3812b80bce0dd202f381cd80a9a047707cd011dc1f04047707b1011dc08ec05e702ef0179c0f0405e701010179c0eb405e702570179c1bf405e7039b015340bbe0df602ef837f80bbe06ce02ef81cc80eaa05db043d0176c1f0405db08250176c111c05db04410176c1ec405db02570176c1fec054d023b83e6808ee0606023b810d808ee0776023b8080808ee06b2023b816a808ee0162023b817880b8a04370121010dc129c043705f9010dc0c840437036701d240486045a0121811c80486068605168080c1f34020303c10080c202c020303af0080c0eb4020307f10080c12ac0203023902c0402ce0006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2990171c0be405c707f10171c0d6405c702570171c0a9c05c7039b0171c1bd4016303030058c0b54016300b10171c0bc405c502f983d380be60f5202f9830880be606ce025e8179c209405e7042d0179c105c05e704470179c110405e7043d0179c10bc05e701450179c0a6405e7023b0179c0bcc05f306e1017cc04840ba102f3822380bce0882) (ReplayFast.packedGroup 0 0x5c707b10171c0f0405c703bb0171c202c05c703af0171c0dc405c7))))
def a1 : List (Nat × Nat) := [(88,0x3b81da0e8073833c19a0c9047022009c048), (89,0x2fc1780b805802980c004d02380f407503781740b4050027010006002f016808003c01d00b8044012005), (128,0x10007e83d01cc0e406e03041760a103f01f003c018), (138,0x5c010007103601a00a0030), (144,0xfc067830417c0a104f826812c08e03f01f003c018), (185,0x5f810007f03d01d80bc03e), (256,0x2e01600a603300ea07103781900bc05d02d01600a004e02400c005e02d0140080012005), (260,0x58010006102f01600a0020), (261,0x3e01e00ea06403001740b404c), (262,0x2000f407003701800bb03f01f00c0040), (269,0x2000fc07a033c1920c105f02e01520a104d025811c07e03e01e003c018), (285,0x8003d01dc0e406e03341920c105f02ec16e0a9050826812c08e04401f80f8078027012003c018), (290,0x2000f406e03301800bb03f01f0098040), (304,0x6dc1c20ce060026812c08e027010003c018), (317,0x1740b805a00f007503881980c805d0280120060028), (333,0x80838018007c03c01c00c0040), (361,0x2e016003a81c40de06402f01740b4058028013009003001780a0044020), (366,0x6dc1e00e1060026812c08e038010003c018), (369,0x4001fa0f407703901b80cd06482f81780bb05c02dc1620ae056025812008e04401f00f00700270120060028), (372,0x4001fa0f4076037017607c), (373,0x1b7080830013409604701f00f0070030010003c018), (374,0x36e0e70638304152096), (375,0x8003f01e80ce06482e016e0a903f01f00f004e), (377,0x1b708003d01c80dc06683041620ac050826812c09004702200f807803881bc09c04801800bc03c018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29580a180a56027e0295817180a5602720295814a80a660ee60299808480a66024a029980c580d22052b042f014ac1d5c052b0735014ac108c052b0447014ac1104052b043d014ac1dd4052b078d014ac1e44052b0779014ac1dec052b0169014ac10e4052b0295014cc109c05330267014cc2094053307c1014cc1f34053302c7014cc0b24053302990155c0a1c055702ab0181c164c06070239025e40aae088e02ab822080aae0f9a02ab841280aae087e02ab81e080aae020202ab818180aae056a02ab83fb809ca053302990155c0aac069f04d701a7c08e40b6502ab822380aae088202ab83e680aae087a02ab83e080aae104a02ab83d880aae078202ab808080aae075a02ab812b80aae0d3602ab81cd80a9a052b0439014ac108c052b01f9014ac080c019d0267821e8099e04d2026781a68099e005202668134c1f1c04d307c502744099e087a026782238099e0882026783d88099e087e026781a68099e04b20267814a8099e04a6026781538099e04e6026784048099e0f56026781348099e056a026783f88099e07360267836d8099e055603c0812cc111c04b30441012cc10f404b30275012cc09dc04b307a9012cc094c04b302590133c099c069f0467040d40d360c36034d833f80d360d12034d81b380a8a0697042d01a5c000c0697002501a5c1c8c0697072501a5c110c0697081501a5c10ec0697044701a5c10fc0697072b01a5c1c840697044101a5c016c0697043d01a5c01440697001301a5c1c7c0697005f01a5c10540697003b01a5c01340697072f01a5c1e240697075701a5c01dc0697075901a5c1d6c0697001101a5c014c0697007901a5c01c40697073501a5c108c069701c501a5c05d4069700f301a5c026c0697006301a5c10340697005701a5c102c0697001501a5c00140697000701a5c101c0697071501a5c1c4c0697000f01a5c021c069700d301a5c04740697015d01a5c06040697008301a5c05540697034901a5c05440697017301a5c10e4069701b101a5c05fc069701dd01a5c033c0697041d01a5c024c0697042b01a5c0ba40697015301a5c2094069707c101a5c1f34069702c701a5c0be40591015382e38054e0d16015383648054e0586015381188054e0466022c80a8c054402a7076f00a940d26085e0349817180d26063e034983c580d260362034980d980d2604f603498086805a2063f0757018fc1e24063f0735018fc108c063f017f018fc0804019d02e3820e80b8e025600928100c07bc041101558216805560ed6015583b6805560ef2015583bd8055602aa020180a78080602b601148059c000c016700250059c1c94016704430059c2054016704470059c10fc0167001b0059c1c8c0167043b0059c1cac016707210059c11040167005b0059c10f4016700510059c004c0167071f0059c017c016704150059c00ec0167004d0059c1cbc016707890059c00440167040f0059c00fc016700210059c1d5c016700770059c1d640167075b0059c014c016700790059c01c4016701c50059c066c016701750059c03cc0167009b0059c011c016700630059c1034016700550059c015c0167040b0059c0054016700050059c001c016704090059c101c016704030059c1c54016704170059c0034016700430059c02cc040308250100c1f04040302e30100c10e4040301730100c0824040301610100c0804063f0317018fc0fdc063f03fb018fc0f9c063f0705018fc0fc4063f078b038340c5e05fa0317811880c5e0b9a0317825080c5e0bc20317818e80852024707570091c108c0247020b0091c033c024701930091c048c062f077d017b408060e320201816980806083a020080b0c10b402c3075700b0c108c02c3076b00b0c1db402c3079100b0c1de402c3077b00b0c045402c3015900b0c0584062f0163018bc020c062f008d006740b8e0e4a02e3822180b8e102a02e3822380b8e088202e383e680b8e087a02e383e080b8e104a02e383c480b8e0eae02e3803b80b8e0eb202e383ad80b8e082a02e3820580b8e080602e3838c80b8e059202e3816380b8e05c60317810d80c5e04020317818080c5e05260317818280c5e0b160317824980c5e018a0317812381632060302fd0180c0314060304f70180c08e40bad021b82238086e0882021b83e68086e087a021b83e08086e0e6a021b82118086e0eea021b83c68086e0f22021b83bd8086e04360301817c80c060782030181dd80c0606020317840580c5e075e031781c780c5e05260317818280c5e0af2031782c880c5e0fe2031781cd80eaa060b02390182c0bfc060b00c5025940c0e088e0303822080c0e0f9a030381e080c0e075a0303821e80c0e0f820303808080c0e0c96030381cd80eaa04370447010dc1104043707cd010dc209404370417010dc10f40437042f010dc051404370299010dc0c040437021b0181c1b840607012102e84086e0f82021b810d80bba060303c10180c0eec060303af01be40b8e104a02e383ab80b8e0f1202e3839a80b8e084602e3821d80b8e087a02e3802b80b8e00a602e3820580b8e088e02e3822080b8e083a02e3817980b8e05a602e3817180c06018e0301817e80c0605260301817f80c060b1a030181238124a05ff0239017fc08f4096902fd817e80bfe094202ff81238178205fb0239017ec08f40a0102e3820e80b8e0f9a02e383e080b8e085a02e3820b80b8e084602e3817c80b8e077602e381bb80b8e06e202e3814c80b8e05f602e3817180bf605fa02ff80a680bfe029202ff80b980bfe0ee602ff80ee80bfe021200ce817ec1f3405fb03bb017ec0dc405fb02fb017ec0f0405fb03ad017ec0ddc05fb0101017ec1be405fb0359005840bee09e202fb811c8173205e704470179c110405e707cd0179c10f405e707c10179c209405e7042d0179c105c05e707350179c1dd405e7078d0179c1e4405e702f3017dc0be405f703bb017dc0b8c05f70371017dc13c405f7023902e640be605e202f9814980be60b2602f9811c812f205e3050b0178c08e40bdd) (ReplayFast.packedGroup 3 0x7910133c1dec04cf008d0133c099c060708250181c1f04060702ab0181c10e4060701730181c0824060701570181c058c019d02ab83e680aae058e02ab816480aae05f202ab81e080aae076202ab81d680aae053202ab811680aae047a0344814cc0a640557028b0155c0a4c0b09029982d780a66050e058e8133c099c05330439014cc082405d5026782238099e08820267821e8099e011e0267813380a66084e0299816e80a6602a6029983e980a6606e203ba8133c10f404cf02690133c111c04cf04410133c099c0533034d014cc00a405330259014cc0a2405330631014cc1f4c0533037101dd40a56085a029583c480a56082a0295839280a5608860295840a80a560e3e0295838d80a560e32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1890049c062c012702050049c051c012701fb0049c0824012700cf0049c054c0127041d0049c024c029707d300a5c10ac0775014780a58051e028e07728133c10b404cf07570133c1cd404cf04230133c110c04cf08150133c10ec04cf043d0133c015c04cf00530133c102c04cf04470133c110404cf076b0133c1db404cf07750133c1e3404cf) (ReplayFast.packedGroup 1 0x49c1d5c012707890049c1cd4012704230049c110c012708150049c111c012704410049c05fc0127))))
def a2 : List (Nat × Nat) := [(73,0x580298100060026812c08e03e01e00ea07003781900bc05d02d01600a004f025011008002e011008003c00c), (89,0x2f0168074036017008803c012005), (145,0xbc02000f807603a81c00de06403001740b40580260120070028), (163,0x5880fe072037819009e022), (168,0x5b81dc07e03801bc09c02e), (169,0x3f01800bb04d025811c07c030010005c01e), (170,0x1700b701d40de065028013806002e), (176,0xb8053010007e03a81bc0ca06002e81680a004e02200c001800a), (256,0xb001e40e206102f01600a0020), (269,0x6dc2000cc06082c41580a104d025812008e03a81bc0ca05d027012006002f014007803a018), (300,0x6dc1dc0c005f02c015e08e042010005c028), (307,0x17e0b005301ac0ce056027013409004702100f407503801bc0ca05e02e81680b0050025012008804001800b805002000f006002e00c), (308,0x1800b905b81e0080018), (330,0x1700b0053013809a04b024011c07503881bc0bc05d02d01600a004f025012008003001700b405002000f0060012005), (332,0x30416209e03800b805001e), (341,0x8003d01b80d6067030417c0bb05c026812c08e03e01c00bc04001700a003c018), (369,0xa601c40a004d025011005a00c), (376,0x7e03c01820a103e01c003c018), (377,0x6dc2000dc06683041620ac050826812c09004702200ea06f032813809003001780a003c018), (380,0xfc06082c414207c03800a003c018), (381,0x7803201820a1038012003c018), (382,0x3c01820a1038018003c018), (383,0x3041500a104f8180050018), (384,0xf0066030414207002e807803a018), (386,0xcc06082a014209f02e80a003a018), (395,0xf006082f817009a04b0238110070030012003c018), (399,0x2e81600ae01f00ea07103201780ba05a02c0140098020), (421,0x3781740b404e01700b4036017008803c012005), (422,0xdb84001e80e006002e015c09c04d025812008e03c012008002e014008003c018)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc70095c07dc0257018d0095c2094025707c10095c1f340257012b00fec0fdc03fb03fb00fec0f9c0e09012b8163804ae0592012b814c804ae052602fe8093c1c94024f04430093c2054024f00070093c0014024f00110093c0054024f00130093c0094024f04470093c10fc024f001b0093c1104024f005b0093c1c8c024f071f0093c017c024f04150093c00ec024f00ad0093c03cc024f01750093c1c84024f040f0093c00fc024f00210093c10ec024f072b0093c10f4024f00510093c0134024f072f0093c014c024f00790093c01c4024f00030093c1e24024f07570093c01dc024f075b0093c1d64024f00b30093c1d74024f00930093c015c024f00630093c0714024f034b0093c035c024f074f0093c1cd4024f04230093c1034024f040b0093c101c024f04030093c1c6c024f012b0093c1124024f012700fec07dc03fb018d00fec209403fb07c100fec0aac03fb03fb00fec0f9c03fb03f10383406360876018d821e8063600ae018d8029806360816018d81a78063605ba018d810180636070602948093c108c024f04470093c1104024f043d0093c0314024f02090093c10e4024f012700c6c063403fb082500fec1f040555018d8223806360882018d81a780636048a018d81a4806360d16018d818180636070606de8095c1c94025704430095c2054025700070095c0014025700110095c0054025700130095c0094025704470095c10fc0257001b0095c11040257005b0095c1c8c0257071f0095c017c025704150095c00ec025700ad0095c03cc025701750095c1c840257040f0095c00fc025700210095c10ec0257072b0095c10f4025700510095c01340257072f0095c014c025700790095c01c4025700030095c1e24025707570095c01dc0257075b0095c1d64025700b30095c1d74025700930095c015c025700630095c07140257034b0095c035c025707350095c108c0257040d0095c102c025704070095c100c0257071b0095c1c54025707130095c003c025701fd0095c04ac031b018d0133c07dc04cf02670145c0fec051703e70145c0fc40e0d0267821d8099e087a0267802b8099e00a6026782058099e069e0267816e8099e0716029480fbc10f403ef01f70133c209404cf07c1018b40636088e018d822080636087a018d809380636031a026784128099e0f82026783e68099e058e026781648099e05320267814980bfa031b012700c6c111c031b044100c6c0d3c031b02dd00c6c0834031b020300c6c0e1404c1012b8211804ae088e012b8220804ae087a012b8104804ae0872012b80fd804ae024e012b809580636104a018d83e0806360f9a018d8163806360592018d814c806360526018d814580636047204ae8095c0824025704390095c0314025704230095c111c025704410095c0914025702c30095c0d240257068b0095c0e140d81012782238049e08820127821e8049e0296012784128049e0f82012783e68049e058e012781648049e05e20127814c8049e07820127811c8049e075a050c806bc1d5c01af0407006bc111c01af0441006bc10fc01af043d006bc10ec01af0715006bc1c4c01af042f006bc066c01af01b1006bc099c01af000f006bc112401af00a9006bc063401af00d70093c05b4024f016f0093c046c024f043901024035e083600d782118035e025600d780938035e019e00d7806b81d12040b07890102c1cd4040b017f0102c081403f1034b821b806f2052b01bd014ac1724052b06cb014ac08c4052b02330116406360836018d80d8806360336018d8217806360eae018d83c4806360e6a018d8062806360402018d80bf80636030a018d80c680a560e8a029583b780a560f0a029580b780a560852011680d8c10bc036301b1014ac06cc02d9026780c08099e01a6026780cd8099e085e026783ab8099e0f120267839a8099e063e026780bf8099e0256026780b68099e0236016e80cdc10bc0337077900cdc1dec02dd009380598024e0006009380128024e0e4a009382218024e102a009382238024e087e0093800d8024e0e460093821d8024e0e56009383908024e08820093802d8024e087a009380288024e00260093838f8024e00be0093820a8024e0076009380268024e0e5e009383c48024e0022009382078024e007e009380108024e0eae0093803b8024e0eb2009383ad8024e0e9e009380298024e00f2009380388024e0e6a009380e28024e0336009380ba8024e01e60093804d8024e00c6009382068024e00ae009382058024e002a009380028024e000e009382048024e080e009382018024e0e36009381a58024e0892009380518024e052a009381338024e01260353841280d4e0f82035383e680d4e06a60357821c80d5e02e60357810480d5e062e0357814e80d5e07f6035781f380d5e0596035782f480d5e0472050881a9c1f3406a7042301a9c0aac06a702c701a9c0b2406a700c701a9c0bf406a7029901a9c0a4c05fd009382168024e0f12009383ab8024e00ee009383ac8024e0eb6009382058024e0e4a009382218024e102a0093838d8024e05ba009380638024e04120093821c8024a05bb034f016ec0b7403ed034f822380d3e0882034f821e80d3e0052034f815f816a205bb0203016ec096405bb0289016ec161c05bb0627016ec08c405bb023301164080e0b52020383418080e046202038119808b203ef02dd03624024e085a009383ab8024e0f120093839a8024e0846009383928024e08860093840a8024e087a0093821d8024e00a20093802b8024e0816009382238024e08820093838f8024e0e360093838c8024e012601f78161807de02a601f783e9807de077601f78215807de011a01f78067807de024601f78084807de040601f780a3807da058704230161c111c058704410161c0314058702090161c0774058702450161c052c058703490161c171c0587068b0161c0b0c0605034983e980d2606e203ba8181c1a2c060706310181c0a2404b1018981b880eea029706d100a5c1b3c029703ad00a5c1f4c0781) (ReplayFast.packedGroup 3 0x127811c8049e024204fe8059c176c016705930059c08ec0ba100ad81bd80eea012707250049c110c012708150049c111c0127043f0049c006c0127040f0049c0094012704410049c018c0127005f0049c016c0127040d0049c10f40127043b0049c0144012700570049c014c0127040b0049c004c012700150049c0044012700030049c0014012700070049c101c0127072b0049c1c8c012707210049c1c7c012704030049c1c6c012704150049c00ec0127003f0049c0134012700790049c02b4012700f30049c05d4012701c50049c00840127072f0049c1e24012707570049c01c4012700770049c1d6c012707590049c02cc0127075d0049c024c024f034b0093c035c024f01270095c1e2c0257))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb38216802ce087a00b383ba802ce0166018d81e080636075a018d80c6807f6043601fd8146818e2031b044700c6c1104031b07cd00c6c1cd4031b00ad0179404ae088e012b8220804ae087a012b8047804ae057a012b8167804ae024e012b82e3804ae0dbe012b81a1804ae057e022c8093c1f4c024f03c10093c02b4024f03ad0330402ce0166) (ReplayFast.packedGroup 0 0xb38223802ce088200b383e6802ce104a00b3839a802ce0846))))
def a3 : List (Nat × Nat) := [(73,0x168074036017008803c012005), (86,0x8003f41e80dc06682f015a07c), (89,0x36e10006082c414209a04b024011c08803f01f00f007503781940ba04e026012006002f014007803a018), (107,0x1b70b8058029c07e03a81c40dc05e02e81680b0050024011808003001700b405002000f007401e005), (147,0x4001fa0f406e03341800bb03f01f008002c), (149,0x1b708003d01c00dc060027013409604802380fc07c03c01bc09c04c024010005e02c014008003c018), (165,0x2000f407803701800bb03f01f00e0040), (196,0x8003f41e80f106e033417807c), (205,0x5c00ea07103701940a0030), (216,0xb801f40ea07103701740a0030), (251,0xdb83c013409604702200e0060024010003c018), (257,0x1800be057026812c08e030010005c01e), (258,0x20008103f01f00f007503201800a8040), (330,0x5f81fc0c005f026812c08e03d01d80dc06002f010007c01e), (366,0x36e0ee060026812c08e04201c00c004001700a003c018), (385,0xdb83f01e20ee06002f811c08403e010005c028), (420,0x8003f41e80f106e033417607c), (421,0x5f80fe07a03b01b80bc03e), (423,0x36e0c005f810005c01e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x630059c016c0167040d0059c10f40167043b0059c0144016700570059c014c0167040b0059c004c016700150059c0044016700030059c0014016700070059c1e24016707570059c01dc0167074f0059c02cc01a701030069c01c401a701cd0069c034c021301e300b94034e0e4a00d382218034e102a00d382238034e002200d380098034e087a00d3821d8034e00a600d380288034e088200d3821f8034e00b600d380038034e000a00d380018034e002a00d380498034e084600d380128034e003600d383c48034e0eae00d3803b8034e0e9e00d382058034e081a00d380598034e020600d380388034e034200d380bd8034e013e00d3839a8034e00ae00d382038034e0e3e00d382018034e0e3200d3809d8034e026e00d3821c8034e01a60109805180426027e0109809c804260212014f83bd8053e02ca014f83b98053e0326014f80c5805fa021307570084c1e24021304230084c10bc021301690084c0234021307790084c033c0213010903b94034e0eae00d382118034e0e4a00d382218034e102a00d3821e8034e087600d380288034e00ae00d382038034e0e3e00d3838a8034e0e2600d380078034e029e00d380438034e01a6033580c980cd601060335806780cd602ca008c809bc111c026f0441009bc10f4026f0137019ac0c24066b02bf019ac08c4066b0233011640c26087a0309818b80c260b66030982c980c260b4a030983d680c2604a60309814080c260f860262809bc10f4026f01370184c19b4061306410184c1a4c061307ad0184c094c061302810184c1f0c04c5013b8392804ee0886013b840a804ee088e013b8008804ee0026013b821e804ee0876013b8029804ee00a2013b8220804ee087e013b802d804ee000e013b8002804ee0006013b800a804ee0126013b8211804ee004a013b800d804ee0f12013b83ab804ee00ee013b83a7804ee0816013b8206804ee0166013b8081804ee00e2013b80d0804ee02f6013b804f804ee0e6a013b802b804ee080e013b838f804ee0e32013b838a804ee001a013b80a0804ee0276030980aa80c260872030980b080c260ee60309816980c26020e030980c580c260106030980bf80c26011a030980b28064a02ab044700aac110402ab043d00aac0554061302bf0184c0b040613031702fe4055602aa030980ae80c26062e0309825380c260ba2030982ef80c260bfa0309818e80c2606120335819a80d42062f043d018bc111c062f0441018bc1ec4062f07d3018bc0f04062f028b018bc202c062f03b1018bc1654062f0463018bc12a4062f05a7018bc1eb4062f07c3018bc1f5c062f07a303df405760462015d8119808b202ab013700aac179c02ab070700aac1bcc02ab03430116404de087a01378223804de0882013783d8804de0fa6013781e0804de051601378405804de076201378337804de0c860137823a804de0a12013783eb804de0f5a013783e1804de0f4607be8081c1e24020707350081c10b4020700250081c111c020704410081c10fc020700630081c10340207043b0081c10f4020700570081c014c0207040b0081c101c0207071b0081c1c64020707150081c1c4c020702c30081c07f4020701430081c04f4020701370081c056c0207000f0081c05cc0207010300aac057402ab01d300aac05540ee501fd8223807f6088201fd821f807f6087a01fd821d807f6041a01fd8224807f603fa0317817980c5e104a02bc8179c111c05e704410179c0d3c05e702030179c054c05e702590179c08f405e703dd0179c198405e702810319408f60cae023d81408189a03fb044700fec110403fb043d00fec0b3c03fb082500fec1f0403fb07cd00fec0b1c03fb02c900fec07f4047b0247011ec08f405e704a70179c0a2c095101fd80fe80bce0436066c8167c111c059f04410167c0d3c059f02030167c054c059f02590167c1f4c059f028b0167c1984059f0281031940b0e080e02c3800680b0e028a020d8106808ee047602c3841280af6057a02c381f480b0e049e02c381f980b0e046205fc815ec0aac057b03df015ec179c057b0507015ec08e4046102ab82f480aae0a1202ab811c808c204770447011dc11040477043d011dc08ec055702bf0155c0b040b91023b8133808ee04c2023b811d80aae045a02ab82e480aae07ba05c68133c1adc04cf05bd0133c1b2c04cf0343011640836088e020d822080836087a020d81068099e104a026783e08099e0f9a026781648099e058e0267813380aae047a02ab812380aae092a02ab81468124a04cf07cd0133c099c0557028b0155c179c05570121037940a2e075a03c08133c19bc04cf028d032140836088e020d822080836087a020d81068099e05c2026781308099e06120267811d8099e06a20267818e8099e09320267815f808b204770337011dc0cd40b9100b383ab802ce0e6a00b38211802ce085a00b38207802ce002600b3800a802ce002200b38001802ce000a00b38003802ce081200b38203802ce0e4a00b38221802ce102a00b38223802ce088200b3821f802ce087a00b3821d802ce080600b3838d802ce0e3200b38213802ce018a00b38104802ce040200b3821c802ce03e600b380ad802ce0166023b80c6808ee104a023b83e0808ee0f9a023b8164808ee058e023b80a7808ee0892023b80fe808ee0436023b82d2808ee047204cc810dc0a0c0437028d030f407f60f9a01fd81e0807f6076201fd81d6807f6068a01fd8116807f60b2a01fd81468169a029f078900a7c1cd4029f042d00a7c101c029f071500a7c1c4c029f000f00a7c0574029f018100a7c05fc029f076b00a7c1db4029d018d8223806360882018d821e80636069e018d813480636011e018d81a680636024e018d812c806360cbe018d8140818c2016707570059c1e24016707350059c108c0167040f0059c1024016704070059c111c016704410059c10f40167000d0059c05040167013b0059c04ac016708250059c1f04016707cd0059c0b24016702c70059c02cc031b017f00c6c062c0ee5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x231009dc08b40277013b009fc08e4027f0515009fc0d0c09f9013b813c81afa0243042d0090c1024024304070090c111c024304410090c10f402430121009dc0c240277018d009dc0aec02770231009dc08e4027707c1009dc1f34027700d3009dc12f4027704cd009dc0a3405910121820480486080e012182238048608820121821e80486001a0121809580486104a012183e0804860f9a0121816380486059201218069804860212012182c980486051a05a48084c08e402130121027f4034e088e00d382208034e0f9a00d381458034e062e00d3811c8034e099e00d38056813e2016704230059c024c016707250059c110c016708150059c111c0167043f0059c006c016700250059c11040167) (ReplayFast.packedGroup 2 0x14f83db8053e0f66014f809f8053e101a014f80a7805960b8e016582c9805960b4a0165814680b22029f080d00a7c1ef4029f07b300a7c08c4029f010900a7c0924029f06a700a7c0c84042d013f83db804fe0f66013f809d804fe0b8a013f82d1804fe0b22013f814680b220277))))
def a4 : List (Nat × Nat) := [(89,0x5800f807503881bc0bc05d02c0074036017008803c012005), (105,0x6dc2000fd07a03701ac0c105081f80f804c01600a003c018), (129,0x1b706e03580f807503881bc0c005e028012008003001600a003601800b804401e005), (132,0xfc06082f814209f04d025811c07e03e013803c018), (144,0x1b708003d01c00dc06b027013409604402100fc07c03c01bc09804802000b005002000f006002200f), (155,0x1b708003d01b80d604d025811c08803f01f00c002e01600a003c018), (157,0x7c02f813e09a04b02380fc078027010003c018), (159,0x4001f00f505f026812c08e03f01e009c04001600a003c018), (167,0x10007a838017c09c04d025812008e04401f80f8078027012008002c014008003c018), (170,0x1b708003d01b80d604d025811c07e03e018009c04801600a003c018), (174,0x38417c09f04d025811c01e), (198,0x1b708003d01dc0e006e030013809a04b024011c08403f01f00f004c024010005c02c014008003c018), (254,0xdb83d01dc0dc06b026812c08e04201f80f806002f012008002e01600a003c018), (262,0xdb83d01b809a04b02380fc07c030013809004001600a003c018), (269,0x3f01820b105681f005c028), (285,0xdb840413409604701f80f8060027010003c018), (286,0x7003001620af0300100058028), (307,0x3801800be04d025811c07e030013808001e), (325,0x8003fc1fa0f406e02f017607c), (341,0x3f81c00c105f026812c08e03f018003c018), (350,0x4041820be04d025811c07e03e018003c018), (353,0x36e0f406e026812c07c03881bc0c004802000bc05802800f006002200f), (359,0x36e10007a03b81b80c004d025811c08403f01f00c004001700b005001e), (377,0xdb84041dc0c004d025811c08403f01f00c004001700b005001e), (388,0x36e10007a03701ac09e04401f80f802e01600a003c018), (395,0x1b708003f41e80dc06b02780fc07c01600a003c018)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23901bdc0f2406f704bd01bdc135c06f702530153409d6088e02758220809d6087a027581b7809d604ea037b82da80dee0b2a037b814380dee04ca0276813ac08c404eb0239013ac0b1404eb04d9013ac12fc04eb0253013a40dc60872037181b880dee06ee037b808480dee0b26037b82e880dee048a037b83d680dee04b6037b821480dee06ce037b80c9817e202130109011840dde0b4a0377826680dde0472023081b8c10e406e303df01b8c0fb406e3036f01b8c0dc406ef05fb01bbc165406ef019301bbc1eb406ef028d01bbc10a404b50371821c80dc604620371811c80dc602760371816280dc6097e037180c980dc60f5a037182148096a06df05a701b7c133c06df0239011840dae02ca036b820480dae080e036b822380dae0882036b821e80dae0876036b81a980dae001a036b81ad80dae06de036b81b580dc60c620371834580dc60502025881b5c111c06d7044101b5c1f3c06d7043d01b5c1ec406d703b701b5c0ae406d7036b01de40dbe087a036f822380dbe0882036f83d880dbe0b2e036f826080dbe06d2036f811680dbe0f8a036f81e480a9a06d7037b01b5c09940d010369830a80da604a6064e81adc1a3406b7066101adc18cc06b70281012c40d4e0872035381a980d6e0b8e035b820080d6e0d82035b81a1808b206a7043901a9c1f4c06a7012701a9c10c406a703ff01a9c0edc06a703bd01a9c0d4c06b7035701adc165c06b7037b02dc40d5e0686022c81a9c195406a7037b03554049e024e035382e280d4e07b205c88093c09a4024f02310093c04ec024f02490093c0f64024f06610093c1aa4024f06330093c0c84024f07ad0093c0d9c024f025f0093c0a94074d00d380b28034e088e00d382208034e087a00d380938034e0f8200d383e68034e058e00d381648034e01a60353812280d4e04720353825e80d4e051a04cc8122c164c048b028d02d24049e02ca0127821e8049e088e012782208049e0f62012781228049e024e0353836b80d4e0b8e0353832f80d4e08e60353827580d4e0c620353836f80d4e045a035383e780d4e0f8a035383d680d4e067a035383df80d4e0f4607d681a6c102c069b040701a6c1c5c069b071501a6c1c4c069b042501a6c029c069b075b01a6c005c069b001901a6c0394069b000f01a6c051401bd00b38211802ce085e00b38049802ce0e4a00b38221802ce102a00b38223802ce087e00b3800d802ce004a00b38220802ce00c600b3802d802ce081a00b3821e802ce087600b38028802ce00ae00b38029802ce081600b38009802ce002200b38001802ce000a00b38003802ce080e00b38395802ce0e4600b38390802ce080600b3838b802ce0e2600b3805980d360842034d83ac80d360ea6034d800b80d3600ee034d805d80d360f12034d805a80d36016e034d839780d360862034d80f780d36084e034d806280d3600fa034d80cf80d360392034d80b980d360332034d803880d360852034d81a680d4e0f66035383dd80d4e0f7a0353810b80d4e09ca0353826480d4e0972035381468096a069b016501a6c111c069b044101a6c10f4069b02f301a6c0cdc069b03fd01a6c1b64069b065b01a6c1abc069b07d301a6c0eb4069b037b01de40cde0f820337819b80d3607be034d82f980d360a1e034d811c808c2066f0511019bc17dc066f0239010a40cd60d76033582e080cd60db2033581a1808b205e701650179c111c05e704410179c10f405e701210179c1f0405e707cd0179c0b1c05e703370179c17cc05e70239028740486048a0121809381b52016704230059c024c0167040f0059c0094016707250059c110c016708150059c111c016704410059c10fc016700630059c016c0167040d0059c10f40167043b0059c0144016700570059c014c0167040b0059c004c016700110059c000c016700050059c001c0167072b0059c1c8c016707210059c100c0167071b0059c02cc0243072f0090c01f40243019f0090c0724024300710090c048405e7011b0179c0bcc066b015b00b940bce085a02f3820380bce02ca02f380c680bce027e02f3811d80bce057a02f3800680bca027f07b7009fc1ecc027f0165009fc101c027f0335009fc0574027f02cf009fc04fc069b000d014140b3e0f7a02cf83db80b3e0f6602cf840680b3e057602cf82c980b3e0b4a02cf814680b2202370431008dc06540237011b00cb4063602ca018d821680636080e018d8161806360256018d815e80bca025701650095c111c025704410095c10f4025702cf0095c1f04025707cd0095c0b1c025702c90095c04ac031b015d00c6c091c031b04a700c6c0a2c0951012b83e6804ae0556012b8145804ae0436066c8090c1c94024304430090c2054024304470090c0044024300130090c10f40243043b0090c014c024300510090c11040243043f0090c016c024307230090c1cac024307210090c02cc0243072f0090c01f4024300710090c108c0243042d0090c024c0243001b0090c103c024300250090c10340243040b0090c0054024300030090c0014024300070090c1024024304070090c100c0243071b0090c109c024300c30090c0314024302090090c0804024304390090c056c024301650090c0cd4024301210095c1d3c025700770095c04ac031b018d01a6c1f04069b07cd01a6c0b24069b033701a6c086c0ced012b80b2804ae0812012b8203804ae088e012b8220804ae087a012b8006804ae0256034d83e080d360f9a034d816380d36066e034d8084817ca066f028b019bc1bbc066f00ad033c40cd602ca0335820480cd6080e033583d980cd60f6e033583de80cd6029e0335800680cd605060335840680cd605760335816380cd605920335810d80cd60b4a0335811c81332057706a7015dc13ac05770321010b40a0e03c60283816480a0e04f20283816380a0e0472028382d880a0e050e0590813cc132c04f30283026a4078e0d1201e3832e8078e0c5e01e381408096202cb044700b2c110402cb043d00b2c209402cb02bf00b2c0b040b91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x510059c015c016700530059c004c016700150059c0044016700050059c001c0167072b0059c1c8c016707210059c100c0167071b0059c02cc020700f70081c03ec020701a30081c07440207072f0081c01c4020707350081c1e24020707570081c01dc0207074f0081c1d640207010301c2c109c070b00c501c2c0df4070b01e100b940df6004a037d820680df6087a037d821d80df600a2037d802b80df60816037d820380df6088e037d822080df602ca037d806980df606d6037d83e080df60f9a037d81b880df6001a037d813a80df607be037d81bb80df60436037d816580df606f6037d82d980df604ca027681bdc0f7c06f7043d01bdc1f0406f7044701bdc110406f707b101bdc08b406f7) (ReplayFast.packedGroup 2 0x10380b28040e080e010381338040e001a010381018040e047a02588059c108c016700030059c0094016707250059c110c016708150059c111c0167043f0059c006c0167034d0059c10bc0167042d0059c024c0167040f0059c1104016700630059c016c0167043d0059c10ec0167))))
def a5 : List (Nat × Nat) := [(89,0x1f00e206f02e8074036017008803c012005), (105,0xdb84001e80dc06b026812c08e03f01f009804001600a003c018), (129,0x6dc1dc0e0060026812c08403f018008002c014007802200f), (132,0x7e030417c09f04d025811c07e03e013803c018), (141,0x5e00f207603a01c40b0038), (144,0x4001e80dc06002ec0fc07c039813008002c), (147,0x8083f41e80e006002f816e09c04d025812008e04401f80f004e024010006e02c014008003c018), (149,0x36e10007a03b81b809a04b023810807e03e018008002e01600a003c018), (159,0x1b708003d41dc09c04d025811008403f01f00f004802000b005002000f006002200f), (178,0x1b705f81f808001e), (198,0x6dc1e80dc04d025810807e03e01c40de060024010005802800f006002200f), (241,0xdb83e01dc0c005f023810807802000b8058028), (290,0x7e030416209e03e00b005001e), (314,0x6dc2020fe077030417c09a04b02380fc02e01600a003c018), (316,0x7c030416209803c00b8058018), (321,0xdb84001f00ee05f02f017008e04201e008002e01600a003c018), (349,0x3f01f20c005c025812808803e0120080018), (359,0x2000f907a82f813c09604401f009004001600a003c018), (377,0xdb84001e80dc03f01f00e604c02000b003c018), (410,0x1800be04d025811c07e039813808001e), (411,0x2020d806082f816e09a04b023811007e03e01cc03c018), (422,0x71037817c0b401e00c005c01e005), (425,0x4041e80f007003701800be05d82dc13809a04b024011c08803f01f009c04c024010006e02c014008003c018), (427,0x7f833c17c09f04d025811c01e), (429,0xdb83f81dc0c005f023810807e02000b8058028), (436,0x6002dc1580a702000b8058028), (437,0x1b708083d01e00ee070037018009c04d025811008403f01f009804802000b005002000f006002200f), (439,0x3f81820be056026812c08e03f00b003c018), (440,0x178080830417c0b804d025811c08803f01f00ec058027012008003801600a003c018), (443,0x3f01820be056026812c08e03e00b003c018), (445,0x6dc2020ff06082f814209f04d025811c07c01700a003c018), (446,0x1b70bc03d01e00ee07003701ac09c04402100fc07c02c013009004001600a004001b00c005c02200f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x141800180506000a0141800380506080e01418201805060e360141839a805060f12014180868050600ee014183a7805060eb60141806980506087201418104805060346014181be80506020e014183e08050607ce014181b880506001a02748083c0094020f01650083c1034020f04090083c101c020f043d0083c10ec020f01270083c0034020f010700a0c171c028303db02e44041e081601078083805060276014181ed8050606ae06c0809dc19840277028f03194049e06b6012781ed80c0a020f040b0083c08c4020f02490083c1f14020f04390083c0144020f00570083c041c024f01930093c10a4024f0127009dc197c02770631009dc1eb404b5012781ed8049e06fe012783618049e0d6a0127818380e52020f01270083c04ec020f03e1036f402ce085a00b38049802ce0e4a00b38221802ce102a00b38223802ce087e00b3800d802ce081e00b38012802ce088200b38031802ce00b600b38206802ce087a00b3821d802ce00a200b3802b802ce00a600b38205802ce002600b3800a802ce002200b38001802ce000a00b38003802ce080e00b38395802ce0e4600b38390802ce0e3e00b38201802ce0e3600b381a6802ce0166010780108041e00960107803a8041e0132010780788041e0386010783978041e00e20107839a8041e021a0107809c8041e020e014180ad8050602ca014180a0806360f26018d83c5806360722018d80c6807ae02ba01eb80f580b4e0f8202d383e680b4e102602d3813d80b4e048e02d3816380b4e068e0214813dc124c04f7028d024a407ae080e01eb8205807ae081a01eb8012807ae0e4a01eb8221807ae102a01eb80b2807ae031a01eb80ae807ae000601eb8002807ae000e01eb821e807ae05c201eb824c807ae0b0e01eb82e2807ae04d201eb81a8807ae063a01eb81b380e92031b072500c6c110c031b081500c6c0094031b016500c6c024c031b044700c6c10fc031b001b00c6c1034031b040b00c6c000c031b000500c6c1104031b043d00c6c1c6c031b010300c6c1f04031b07cd00c6c0e3c031b02c700c6c0ccc0591015b80ad805ca0283042d00a0c101c0283013d00a0c06cc0319010783c48041e080e0107838f8041e0e4a0107838c8041e0e2a010783898041e083a0107804a8041e0122010780518041e0f0e010780418041e0ef6010780438041e020e01418007805060282077280d9c05940367015d00d9c111c0367044100d9c10f40367016900d9c1f04036707cd00d9c0af4036702c700d9c0b240367024700d9c091403670329024e405a60b8e01698194816e2027b0165009ec101c027b0447009ec1104027b043d009ec040c027b07c1009ec1f34027b02bd009ec0b1c027b03330164404e6084e00ee8086c1e24021b07590086c1d5400ed00b38001802ce004a00b38392802ce088600b3840a802ce088e00b3821f802ce003600b381a6802ce085a00b38220802ce00c600b3802d802ce087a00b3821d802ce00a200b3802b802ce00a600b38009802ce002a00b38002802ce000e00b38203802ce0e5600b38391802ce0e4200b3838a802ce0e2600b38211802ce0166010d8063804360196010d806480436021a013981c8804e6028a013980a1804e6027a013980ad804e6001e013980b9804e6023a013980c0804e60392013980e9804e60e5e013983c5804e60f22027a8086c000c021b00250086c0d34021b042f0086c1c94021b04430086c2054021b04470086c1104021b043f0086c016c021b043d0086c10ec021b00510086c014c021b00130086c0054021b00110086c0014021b00070086c101c021b072b0086c1c8c021b07210086c1c64021b07150086c1c4c021b00710086c07ac021b007d0086c03ec021b017b0086c1cbc021b07890086c1e2c021b07910086c06cc021b00770086c05a4021b07590086c10a4021b010d009cc045c027302d3009cc047402730125009cc003c0273013903b940e4601260391839280e4608860391840a80e46088e0391821f80e4600360391801280e46081a0391820580e4600060391800280e46080e0391822080e46087a039180b280e46061a039181a880e460f82039183e680e46071e039181f480e4602ba0391840980e4606de0391814681652071f002501c7c1c94071f044301c7c2054071f044701c7c1104071f043f01c7c016c071f040d01c7c10f4071f043b01c7c0144071f005701c7c102c071f000301c7c0014071f040701c7c1cac071f072301c7c1c84071f02ab01c7c0f94071f038501c7c178c071f05e501c7c01dc071f078b01c7c1d64071f072f01c7c067c02350385821e80e160f820385820380e16088e0385822080e160f620385811880e16045a0385817f80e160472038581ab80e1607920385827d80e16054e0385800680e1604a604d281a8c1c9406a3044301a8c205406a3002501a8c059406a3009301a8c111c06a3043f01a8c006c06a3044101a8c016c06a3040d01a8c10f406a3043b01a8c014406a3005701a8c102c06a3000301a8c001406a3040701a8c1cac06a3072301a8c1c8406a3071b01a8c040c06a3015d01a8c170406a305c901a8c01dc06a303e301a8c1d6406a305c501a8c1e2c06a3072f01a8c067c0235030d839280c360886030d840a80c36004a030d80b280c360126030d820680c360816030d800180c36000a030d820380c36088e030d822080c36087a030d818680d460f82035183e680d46058e0351816480d460666035180ae80d46048e0351824980d46051a04948199c0ccc06a3058d01a8c0a340b3d0333817f80cce04720333814681312061b07250186c110c061b08150186c0094061b01650186c024c061b04470186c10fc061b001b0186c1034061b040b0186c000c061b00050186c001c061b04070186c10f4061b04030186c1c6c061b02e10186c040c061b015d0186c170c061b05c10186c117c061b04990186c1724061b05b90186c01dc061b07c50186c0c74061b030d0199c1d3c066702170199c0d44066707a30199c0ccc0fad) (ReplayFast.packedGroup 3 0x7bb009dc1ecc02770165009dc102402770407009dc08c40277022d009dc092402770217009dc1f74027707e3009dc04ec031b000d00c6c0d6c031b033d00c6c1f5c031b046700c6c11a4031b046f00c6c0a2404b5013b8116804ee031a013b80f5804ee0dbe013b8361804ee0d6a013b809d8208203d7022d00f5c0d5c03d7033d00f5c11ac0fad018d810781ae20243040b0090c111c024304410090c0484031b00d300c6c107c00ed0141806280506018601418211805060e4a0141822180506102a014180128050602ca01418213805060166014182168050601260141822380506087e0141800d80506081e0141820680506087a0141821d8050600a20141802b8050608160141800a805060022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b0090c103c0243040d0090c015c0243040b0090c0044024300030090c0014024300070090c1024024304070090c100c0243071b0090c0484027f07b3009fc1ef4027f013f00f5c10c403d7018d00f5c08c403d7013b00f5c092403d7042900f5c085c03d7042100ca406360f7a018d83d9806360496018d810c8126202770807009dc1ef40277) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43b0090c111c0243043f0090c1cac024307210090c11040243005b0090c10f4024300510090c1cbc0243019f0090c0094024301650090c02cc0243042d0090c024c0243) (ReplayFast.packedGroup 0 0x24307230090c1c94024304430090c20540243))))))
def a6 : List (Nat × Nat) := [(89,0x710378074036017008803c012005), (131,0x36e17808083d01e20ee070030013808804201f80f807002c013009004001600a004001b00c005c02200f), (134,0x1d40b405900f006002e005), (144,0x2000e006e03000fc07c03a01bc0a804c0200074036017008803c012005), (147,0x36e10107883b81800be04702100fc07c02000b8058028), (156,0x5800c205e02e01600a0020), (157,0x1b708003d41dc0e8070030013e09c04d025811008403f01f00e004c02000b005002000f006002200f), (158,0xdb83b81c009a04b02100fc07c030010005802800f006002200f), (160,0xfc07c03a81bc0c205d0200074036017008803c012005), (173,0xbf01fc0f407603881bc0bc03e), (180,0x70837418009e03e013008001e), (198,0x7a838018009e04e0258120088020008003c018), (217,0x6dc1c20dd04d025811c07e03e018009804001600a003c018), (317,0x6082c413c09801600a003c018), (390,0x4001dc0dc03f01800a804c0200074036017008803c012005), (409,0xe006082c414206001600a003c018), (450,0x6dc2020ff070030417c09f04d02580c002800f006002200f), (455,0x8083801820be03f01f40e206002d0150036017008803c012005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x510090c0054024300110090c000c0243072b0090c1c8c024307210090c1c7c024304270090c0484037300c700dcc00840373029100dcc012c037300f100dcc0504037301b9014fc1cbc053f010d007440486084e0121805980486085a01218049804860e4a0121822180486102a0121822380486087e0121800d80486081e01218012804860882012180318048600b60121820680486087a0121821d8048600a20121800980486002a012180088048600060121800280486000e0121820480486080e01218395804860e4601218390804860e3e0121809080a7e053e0391801080e4605220391802580e4601e20391807180e460e5e03918086803a2053f040f014fc1c94053f0443014fc2054053f043d014fc10ec053f0051014fc015c053f0053014fc102c053f0447014fc10fc053f072b014fc1c8c053f0721014fc030c053f00c5014fc0a7c0723043901c8c0dac0723072f01c8c01f4072301c901c8c05cc0723042501c8c1d6c0723007701c8c0e4c0723007101c840e4e088e0393822080e4e087a0393815f808b2072305c101c8c17cc072303f102f540dae0f12036b808680dae00ee036b83ad80c5a053f0423014fc109c053f0725014fc110c053f0815014fc10f4053f043b014fc0144053f0057014fc014c053f040b014fc111c053f043f014fc1cac053f0723014fc1c84053f0403014fc0d44053f072f014fc01f4053f019f014fc0724053f0071014fc039c053f0335014fc0a7c06d707b701b5c0dac07230825010740dae0f7a036b81b580e46057606da81b5c203406d7065d01b5c1a9406d7062f01b5c1b3406d706b101b5c0dcc06d7028f01b5c0c3c072500e782188039e03ba00e780b98039e01ce019681a8c109c06a3043b01a8c10f406a3005701a8c014c06a3040b01a8c1cd406a3078901a8c043406a3007701a8c1d6c06a3031701a8c079406a301dd014fc0a7c06a30825014240c5e02e6031780e880822053f0447014fc1104053f043d014fc0cd4053f0285014fc1f34041d0285821e80a16066a0285822380a1608820285804780a16053e0285814280c5e0d9e0317831880c5e0d4e031781b180a8a050b07d30142c0d24050b00ad032c40486084e0121805980486085a01218049804860e4a0121822180486102a0121822380486087e0121800d80486081e012180128048608820121802d80486081a0121821e804860876012180288048600a6012182058048600260121800a8048600220121800180486000a01218003804860e5601218391804860e4201218201804860282012181488048608460121806180486018a0121809080a16105a0285803880a1600fa0285807d80a160e5e0285839a80a160f120285808680a1600ee0285807580a160e9e0285821c80a1603e20285819a80a16050a0317815f80c5e05820317818b817f2066b07c7019ac1f0c066b07c5025d40a1608120285813b80a1604960285818b80a160bf20285825380a160ba2028581908085204ef0409013bc101c04ef0447013bc110404ef043d013bc08c404ef0249013bc0bbc04ef000d013bc0cd404ef02770142c1f4c060d027781a3809de06a20277830f809de04ca02778142809da06a307ad01a8c0a3c06a3026301a8c096c06a3025301a8c0d8c0d310347830c80d1e0cca0347833d80d1e06ca0347819080e92066b033501a3c1f3c068f07d3033940cd605a60335818180cd60c8e0335834b80cd604ca03358140809da0607028b0181c02b40dd902ef822380bbe088202ef821e80bbe060602ef817780cd60fa603068177c08b405df02ef019ac0d5c066b033b019ac1c44066b070f019ac1bac066b0477019ac1bc4066b07d7019ac0c84066b07a3019ac0b34062502ef837080bbe05de063a8183c0eec060f028b0183c0d24060f0373033340c0e0606030783e780c1e0fa606728181c0b4c060703030183c1c34060f00ad037640c0e0516030381ab81bda05e707090179c0a2c0e1502d3833a80b4e051606728148c103c052307250148c110c052308150148c10f40523043b0148c0144052304470148c10fc0523072b0148c1c8c052307210148c1c7c052300210148c012c052300f10148c1cbc0523010d009c4050608160141838b805060e260141821280506014e014183ad8050601be014180728005a024307250090c110c024308150090c0094024301650090c109c024300b30090c024c024304470090c10fc0243001b0090c11040243005b0090c10340243043d0090c10ec024300510090c015c0243040b0090c0054024300110090c000c024300050090c001c024304070090c1cac024307230090c1c84024304030090c030c024301410090c1cbc024300f70090c067c024301210148c1f04052307cd0148c083c052304390148c09d4052300eb0148c029c06e102758205809d60e4a02758221809d6102a0275821e809d6080602758210809d60eb20275819b801da041f02c70107c0b24041f013f0107c08e403d701eb0107c0a44041f029302c1407ae0b1e01eb814681682027f013f00f5c0a4403d702930256404fe098e013f8146812da01a7040b0069c0bcc01a700d3009fc107c00ed01218391804860e4a0121822180486102a0121821d80486088e0121821f804860e56012183908048608820121802d80486087a012180288048602820121839780486033e0121807b80486018a01218061804860846012180128048602ca0121821380486081e012182068048608160121800a804860022012180018048608120121820380486080601218090804fe0872013f809f807ae0f6601eb83de807ae031a01eb8118807ae045a01eb8124807ae084a01eb810b807ae08420208809fc1c94027f0443009fc2054027f0025009fc0594027f00b3009fc10b4027f0093009fc111c027f043f009fc006c027f040f009fc1034027f040b009fc0044027f0003009fc0014027f0007009fc101c027f0403009fc1c6c027f036b009fc041c027f0127009fc1d64027f000d009fc0cd400ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b98001806e6000a01b98003806e6080e01b98395806e60e4601b98390806e6080601b9838d806e602aa01b98397806e600fa01b98038806e602ca01b9809e806e602ba01b98095806e60f6601b983db806e60f7a01b98107806e605c201b9824c806e6063a02168095c101c0257012b00dcc0034041901558211805560126015583928055608860155840a80556088e0155821f8055600360155801280556081a015582058055600060155800280556000e015582038055608060155839a805560f12015583ab8055600ee015583a78055602aa01b98006804da024307250090c110c024308150090c111c0243043f0090c006c0243040f0090c0094024304410090c016c0243043d0090c10ec0243) (ReplayFast.packedGroup 2 0x3fb040700fec08ec03fb000d00fe406e6084601b98090806e6016601b98216806e6012601b98012806e60e4a01b98221806e6102a01b98223806e6088201b9821f806e600b601b98206806e6087a01b9821d806e600a201b98029806e6081601b98009806e60022))))
def a7 : List (Nat × Nat) := [(105,0x36e10007a037013408e03f01f00b4054026010005802800f006002e005), (115,0x5f82f007f03d01e40ec074030817407c038), (144,0x6f0308074036017008803c012005), (149,0x6dc2000f4077037013409604201f80f8060024010005802800f006002200f), (159,0x30416209803800b0050018), (160,0x7e037817c0b401e00c005c01e005), (170,0x10003f01f00ea06002e8074036017008803c012005), (220,0x8001f80f806f02e8074036017008803c012005), (245,0x30416209e03800b005001e), (254,0x1b708083d01dc0dc06b026812c08403f01f00c005e024010005802800f006002200f), (263,0x4001820be05e02e00e004001600a003c018), (314,0x4041820be04d02380fc07c02d01640a801e00c005c012005), (315,0xdb84001e80ee07003701ac0c005f02e013e09c04d025811007e03e01e00e00540260120058028010007802200f), (322,0x36e10007a03801b80c004e026812c09004701f00f0070026012008002c014008003c018), (328,0x6102f01700b405001e008003c01d00c005c012005), (361,0x4001e80f006e02f01760ac03f01f00e002c), (375,0x6dc2000f406e035817c0b804f826813209604701f80f8078038015009c04c02400b005001e), (377,0x4001f00f407803701780bb03f01f00f0070), (385,0x8003f41e80f006e02f01760ad03f01f00e004c), (387,0x4001fa0f407883701780bb03f01f009802c), (395,0x10007f03d01d80c205e02c014007c020), (410,0xb905b81e0050018), (419,0x8003f01e80f105c02b013207c03c0120058028), (424,0x1b7080037013809a04802380fe07c03d01d40e006102d01500a004c02400b005002000f006002e005), (437,0x2000fe07a03b01d40c205a02a014007c02000f006002e005), (457,0x6dc1bc09f04d025811c01e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12500a4c06e402d101258356804960d920125832b804960c4e0125835b80496051e08208070c102c01c307170070c1c4c01c304250070c029c01c3075b0070c0384024b00e5000b404760872011d8012804760e4a011d822180476102a011d8223804760882011d821f8047600c6011d802d80476081a011d821e804760876011d80288047600ae011d8029804760816011d8009804760022011d800180476000a011d800380476080e011d8201804760f12011d83ab80476021a011d803b804760eb6011d80b980476039a011d80ea8047600e2011d80fb80476023a012581758049607f6014c808ec1e24023b0407008ec1c64023b0715008ec1c4c023b078d008ec064c023b077d008ec0bdc023b011d0092c04940293014700a4c1dcc0293014900074053605d6014d81fb8053607e207028043c108c010f01210043c02cc010f042d0043c024c010f00250043c1c94010f04430043c2054010f04470043c1104010f043f0043c016c010f040d0043c10f4010f043b0043c0144010f00530043c102c010f00130043c0044010f00030043c0014010f00070043c101c010f072b0043c1c8c010f07210043c100c010f071b0043c021c029b072f00a6c01f4029b007100a6c04ac029b012700a6c0b74029b02e100a6c1ecc029b07bd00a6c0034029b014d00c2c06e4030b049900c2c0c74042d014d840380536088e014d822080536087a014d83648053608da014d82de805360d6e014d840780536057e014d811680536067e014d819d81f5a010f04230043c033c010f01210043c02cc010f00930043c1c94010f04430043c2054010f04470043c10fc010f001b0043c0094010f04410043c018c010f005b0043c1034010f043d0043c10ec010f00510043c015c010f00530043c102c010f00130043c0044010f00030043c0014010f00070043c101c010f04030043c1cd4010f07890043c1d5c010f00770043c1d6c010f01270043c01c4010f009f0043c0734010f01730043c077c010f03350043c058c010f01b90043c0834010f07d30043c001c010f00050043c1cd4010f07250043c110c010f08150043c10f4010f00030043c0cd4010f04070043c06e4010f01fd0043c0834010f07890043c10b4010f00150043c111c010f04410043c1c7c010f07150043c1c4c010f03c10043c0eec010f080b0043c0ebc010f042b0043c0684010f008d0043c106c010f00a30043c1e1c010f07430043c021c029b018500a6c003c029b017f00a6c0534046707750119c05840467057b0119c160c046705a30119c16640467059d0119c1fc4046703650119c0b540467039b0119c095c06a901fd82f6807f60b9a01fd82c7807f6063601fd81b380e920343044100d0c07f40341020d82fc808360b26020d82e8808360636020d81b380e9203fb034900fec05840b3501a180d0817ba0373044700dcc11040373043d00dcc0afc0373023100dcc08cc045901a1822080686087e01a181e080686056601a180ae806860bae01a180568168202c7012f00b1c04cc02c7013d00b1c058402c7064100b1c1b9c02c707ad00b1c0a3c02c70365012d4058606e603ba809ec1314027b0617009ec198c027b066b009ec0d94027b032101d2404ce0e0201338371804ce0a020133831e804ce0642013381b380e92025f07cf0097c1f4c0cd9012782238049e08820127821e8049e03ee012780958049e024e012f8097804ce057e01338118804ce0466022c8097c171c025f05970097c1f4c025f037301dd404ae088e012b8220804ae087a012b83e0804ae0f9a012b84128083a024f06c90093c195c024f07d30093c0dcc07750123821e8048e066a012381708048e0d8e012383138048e06ce02a28067c0484019f00b30067c10b4019f00930067c1c94019f04430067c2054019f04470067c10fc019f001b0067c103c019f00250067c1104019f005b0067c1034019f043d0067c10ec019f00510067c014c019f040b0067c004c019f00150067c0044019f00030067c0014019f00070067c101c019f072b0067c1c8c019f07210067c1c7c019f071b0067c1c54019f00cf0091c00840247004b0091c01d4024700990091c1cbc024700710091c1cd4024701650091c04f4024701190091c06cc0247020d0091c04ac0247000d0091c0af405b90119820e80466012a0119804880466083601198051804660f0e01198215804660ef6011983a1804660266012e8067c0484019f00b30067c10b4019f00930067c0094019f07250067c110c019f08150067c111c019f04410067c10fc019f005b0067c1034019f043d0067c10ec019f00510067c014c019f040b0067c004c019f00110067c000c019f00050067c001c019f04070067c1cac019f07230067c1c84019f04030067c1c6c019f01b90067c033c0233072f008cc01f402330071008cc0594023301f7008cc08ec023302bd008cc0034024d00cf80dc8033e087200cf82118033e000600cf80128033e0e4a00cf82218033e102a00cf82238033e087e00cf800d8033e028200cf80908033e016600cf82168033e012600cf82208033e00b600cf82068033e087a00cf821d8033e00a200cf802b8033e00a600cf82058033e002600cf800a8033e002200cf80028033e000e00cf838f8033e0e3600cf838c8033e0e2a00cf839a8033e0f1200cf83ab8033e021a00cf803b8033e0e9e00cf80fe8033e00e200cf804f8033e02f600cf80d08033e019e01198091804660f1a011980c9804660852011983be80466023201618092805860ee6016183c0805860f0e008c8091c1d5c024707890091c1cd40247012300b0c028c02c3008d00b0c10ac02c3078100b0c1dec02c3012f00b0c063c02fd012383ab8048e0f120123839a8048e02c2012380bf8048e030a012380c78048e0106012380468048e0856012383c0804ba019f07570067c108c019f042d0067c110c019f08150067c10f4019f043b0067c0144019f00570067c033c0247012300b1c058c053f076b014fc1db4053f0161014fc003402ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x87802b8021e00a6008780088021e0e56008783918021e0e420087838f8021e019e00878043804760872011d80b9804760386011d80e4804760042011d808e81cba010f01210043c02cc010f042d0043c024c010f07250043c110c010f08150043c111c010f043f0043c006c010f040f0043c0094010f04410043c016c010f040d0043c10f4010f043b0043c0144010f00530043c102c010f00130043c0054010f00110043c000c010f00050043c001c010f04070043c1cac010f07230043c1c84010f071f0043c100c010f071b0043c1c54010f00870092c0084024b004b0092c01d4024b00990092c1cbc024b00710092c0464024b07350092c07dc024b012b0092c049c024b02dd0092c0034024b) (ReplayFast.packedGroup 2 0x4760f5a011d81478047604b6011d81b28047606c606e48067c04ac0245008780018021e004a008783928021e08860087840a8021e088e0087821f8021e0036008780908021e01c2008780598021e081e008782208021e00c60087802d8021e087a0087821d8021e00a2))))
def a8 : List (Nat × Nat) := [(67,0x7c0378074036017008803c012005), (103,0x6dc2000f4070027013409604802380f0070030012008002c014008003c018), (112,0x6f030017c0b401e00c005c01e005), (140,0x29807c03a81c00de05c02d014009a044016003c01800a), (142,0x1e20e005c02b415208803c0180090028), (145,0x36e10007a038018009c04d025812008e03c0180090040014008003c018), (147,0x1b708003d01b809a04b023811007c038018009004001600a003c018), (149,0x1b708003040e004001600a003c018), (151,0x1c00bd05d81f00c002c), (153,0x4001e80f007002e00f00700300120050018), (158,0x8003d01e20e005c02b00f006002400b0050018), (176,0x8003f41e80f106e02f015a07c), (177,0x4001e80e006e02ec17008803e01e00e006002400b0050018), (220,0x6dc1c209f04d025811c01e), (254,0x4001e80f007082e013c078038012005001e), (262,0x4001f80f407082e013c07c03c012005001e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb38031802ce00b600b38206802ce087a00b3821d802ce00a200b3802b802ce00a600b38205802ce002600b3800a802ce002200b38001802ce000a00b38003802ce081200b38203802ce0e5600b38391802ce0e4200b3838f802ce0e2e00b38389802ce085e00b380598044e0e5e011380258044e00fa011380bc8044e033e011380e48044e0042011380388044e0846011380618044e018a0113814e8044e029e011382188044e03de0113808d8044e0332011380b68044e0eb201138089804c608560131800b804c600ee0131809880a7e0ee2012c814ec10dc053b01e100e04053e0e4a014f82218053e102a014f821e8053e000a014f80018053e066a014f80498053e088e014f821f8053e0036014f82078053e004a014f82068053e0816014f80088053e000e014f82048053e080e014f82208053e0806014f80698053e02ca014f80a780a76001a029d811980a76059e029d807081642046707bd0119c10f4046703350119c08c404670233014ec0a04053b080d014ec0aec053b0239025e40a0609760281811c818ba046702310119c1ef4046707b70119c08cc0503080d0140c0aec050302c90140c0a3406ed02338090808ce03aa02338344808ce051a02c880eac111c03ab044100eac10f403ab025300eac099403ab0281013e404860cba0121811c8132a016704270059c103c016707250059c110c016708150059c1c840167071f0059c0434016701d50059c02cc024301210119c0084046701ef0119c03c401d101d58086807560f1201d58207807560e4a01d5822180756102a01d5821e80756087601d580288075600a601d58223807560e4201d5838f8075600e201d580f98075600ea01d5807d80756041201d58010807560eb601d58061801da024307250090c110c024308150090c10f4024303350090c0434024307350090c109c0243040f0090c102c024304470090c1104024307210090c1c7c024300b30090c0084024302910090c03c4024304250090c03a4024303930090c0784024301650090c040c024305950090c1644024305930090c0eb40243039901ea4040e02ca010381c98040e088e010382208040e01c201038081804860f9e0121809080756051a02c88090c16dc0243036701514040e088e010382208040e087a010382d28040e0b4e010381d68040e073203d48070c168c01c305c50070c1f3c01c3028d0164402ce0e6a00b3821d802ce087a00b3802b802ce00a600b38211802ce018600b38062802ce01a600b380f080daa010f00930043c1c94010f04430043c2054010f04470043c10fc010f001b0043c103c010f00250043c1104010f00630043c016c010f040d0043c10f4010f043b0043c0144010f00570043c102c010f00130043c0044010f00030043c0014010f00070043c101c010f072b0043c1c8c010f07210043c1c7c010f04030043c1c6c010f07170043c1c4c010f042d0043c02cc010f01210043c0384010f00870081c0754020704390081c040c046701d70119c10c40467078b0119c1cbc0467004b0119c067c046700210119c065c046700c90119c1084046707590119c02dc046700bb000b4075e081601d780dc8075e087a01d7819a8075e03ae023381fa808ce0b46023380a68164203af040b00ebc06e403af043900ebc10f403af043b00ebc014403af005700ebc014c03af044700ebc07dc03af05ed00ebc01c403af03e300ebc073403af017302f84040e0872010380128040e088e010382208040e087e010380318040e00b6010382068040e087a0103821d8040e00a20103802b8040e00a6010382058040e080e010383958040e0342010383978040e00fa010380e48040e00e2010380b98040e03ee010380818075e02ca01d781f380aaa0343043900d0c10d40343043d00d0c10ec0343005100d0c015c0343005300d0c102c0343044700d0c1cd40343078b00d0c0cd4034301d700d0c0684046700710119c0734046701730119c08cc053b011d014ec190c053b03e1031f408ce0cd6023381f0819ba0343043d00d0c0cd40343044700d0c1104034301a10119c2094046707cd0119c0fdc0467029d0119c1414046705e50119c08e4059501d7821e8075e066a01d7821c8075e088e01d782208075e03ee01d783808075e0bc201d783718075e0a0201d7831e8075e105a01d781908075e06ce01d7815f8075e045a01d782008075e079203a680eac021c03ab012100eac02cc03ab009300eac103c03ab002500eac1c9403ab044300eac205403ab044700eac110403ab043f00eac016c03ab040d00eac10f403ab043b00eac014403ab005300eac102c03ab001300eac004403ab000300eac001403ab000700eac102403ab040700eac1cac03ab072300eac1c8403ab071f00eac100c03ab01d500ebc008403af004b00ebc01d403af072f00ebc01c403af073500ebc1e2c03af01f700ebc04ac03af012300ebc0cd403af01b900ebc052403af014d02c340756010e01d5800180756004a01d5839280756088601d5840a80756088e01d5821f80756003601d580908075601c201d5805980756085a01d5804980756088201d580318075600b601d5820680756087a01d5821d8075600a201d5802b8075600a601d5820580756002601d5800880756000a01d5800380756080e01d58395807560e4601d5839080756080601d5821180756019601d5806480756030a01d583978075600fa01d580e48075600e201d580fb80756061a01d580958075602e601d580eb80756066a01d580d080756037201d582c380756029a059680d0c195c0343011d031340616087a0185839a806160f160185819a80616024a018580dc8061603fa018580a480616029a018582c5806160b22018582c4806160622018581ba8061606c2039680a6c1eb4029b028f00a6c096c029b036500a6c0d8c0b9d0149824a805260b06014982d1805260b320149818e8052606ce03a48092c04cc024b013d0092c0474024b06370092c18fc024b06350092c0c3c024b03750092c0d84072d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x44300a7c2054029f043d00a7c0cd4029f040f00a7c10ec029f005700a7c014c029f040b00a7c1c84029f071f00a7c100c029f012b00a7c044c029f019900a7c04c4029f014f0142c0084050b02910142c10dc050b00e30142c070c0381019983de80666101a02ba80a7c1c94029f044300a7c2054029f012b00a7c10f4029f033500a7c109c029f040f00a7c102c029f013100a7c0a44029f042500a7c0e4c029f010302c3404c6025601318213804c6081e01318211804c6018a02848089c1b340227065d0089c1a940227062f0089c1eb40227028f0089c0d9404b500b38213802ce010e00b38049802ce0e4a00b38221802ce102a00b38223802ce087e00b3800d802ce081e00b38012802ce0882) (ReplayFast.packedGroup 2 0xa16050a029f82f680a7e029a05a28142c1024050b04070142c111c050b04410142c10f4050b02bf0142c08c4050b02770142c0924050b02ef0142c0034050b0285014fc1f3c053f01d5014fc0bcc053f0161034c40a160ce20285833e80a160706065080a7c1c94029f))))
def a9 : List (Nat × Nat) := [(67,0x378074036017008803c012005), (89,0x4000f80710308074036017008803c012005), (112,0x4001f00be05d82e015209e03c010005801e), (129,0x1b708003d01c00de05c02a413809a04b024011c07e03e01e0090040016008003c018), (137,0x1f00c005c02200f00700240100058028), (144,0x7c02b014209f03c0100058018), (146,0x2000f4077038017008803c01c00c004c02400b0050018), (152,0xdb84001e809a04b024011c07c03c01c00c205d0240100058028010007803a018), (164,0x8003d01c20b805602780f004801600a003c018), (166,0x1e20b805682a413c08803c012005001e), (167,0x80026812008e03e01e80f007003701840b4050024010007802c014008003c01d00c005c012005), (194,0x1b708003b813409604702200fa075038018009804801600a003c018), (204,0x1f20f506002e012c08803e0120080018), (208,0x1b7080838013408e04401f40f407503801800bc04801e00c00580280100078030017), (234,0x6dc17c0af05682a411c02e), (235,0xdb84041c209a04702200f407803801800bc04801e00c00580280100078030017), (281,0x36e10007a82f813e09a04b023811007c03c012008002e01600a003c018), (320,0x7c02a014209f03c0100050018), (322,0x6dc2000f807a03801b80d606002e015209c04d025811007e03e01e00e00540260120058028010007802200f), (334,0xbf01fc0f407603881b80c203e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f82078053e0e4a014f82218053e102a014f82238053e0882014f821f8053e00b6014f821e8053e0876014f80288053e00a6014f80098053e0022014f83958053e0e46014f83908053e0e3e014f80a78063600e2018d803a8063600fa018d80108063602aa072e80a7c1c94029f044300a7c2054029f043d00a7c0014029f000300a7c0cd4029f00b300a7c021c029f009300a7c103c029f002500a7c111c029f043f00a7c1104029f005f00a7c016c029f040d00a7c10ec029f005100a7c0154029f005300a7c102c029f001300a7c0054029f001100a7c001c029f040900a7c101c029f072b00a7c1c8c029f072100a7c1c7c029f040300a7c0594029f014f00c6c1cbc031b004b00c6c013c031b017900c6c0084031b02d300c6c108c031b018d00cac08cc032b02cf00cac03840b21018d8392806360886018d840a8063602ca018d821e80636066a018d820580636088e018d8220806360806018d838b806360e26018d809d80636024e018d809b806360372018d80a480636085e018d83a780636041a018d83e780636002e018d81dd8063603fe018d82158063603f2016c80a7c1c94029f044300a7c2054029f002500a7c0594029f043d00a7c0014029f000300a7c0cd4029f00b300a7c021c029f009300a7c111c029f043f00a7c006c029f040f00a7c1104029f005f00a7c016c029f040d00a7c10ec029f005500a7c014c029f040b00a7c004c029f001500a7c0044029f000700a7c1024029f040700a7c1c84029f071f00a7c100c029f073500a7c0554029f002100a7c0114029f017100a7c0b4c029f013b00a7c06e4029f014900a7c1f3c029f014f00c6c07f4031b020f00c6c05340b0d014f83928053e0886014f840a8053e088e014f82208053e0816014f80dc8053e087a014f819a8053e0e6a014f80a48053e0f9e014f81068053e0e2e014f83898053e085e014f80a7806360e8e018d800b8063603fe018d80fc8063602d6018d80b6806360852018d8215806360786018d81d6806360bf6018d82e980636063603a480a7c066c029f042f00a7c1c94029f044300a7c2054029f040b00a7c06e4029f078900a7c1cd4029f044700a7c1104029f040300a7c01dc029f020500a7c1d3c029f016d00a7c04dc029f042b00a7c0c8c029f032700a7c0f0c029f080b00a7c0eb4029f046303eb404ee087a013b819a804ee088e013b8220804ee025e013b8091804ee058e013b819980b22016707250059c110c016708150059c111c0167043f0059c006c0167040f0059c0094016704410059c016c0167043d0059c10ec016700510059c0054016700110059c000c0167072b0059c1c8c016707210059c1c7c016700b3009dc031c02770021009dc0a440277004b009dc1d6c0277072f009dc1e2402770793003b402ce010e00b38392802ce088600b3840a802ce088e00b3821f802ce003600b38207802ce004a00b38220802ce00c600b3802d802ce087a00b3821d802ce00a200b3802b802ce00a600b38009802ce002a00b38008802ce000600b38395802ce0e4600b38390802ce0e3e00b380a7802ce027600b3805980636086e018d80ee806360382018d80e1806360392018d8010806360e5e018d806180daa02770427009dc103c02770725009dc110c02770815009dc10f40277043b009dc014402770053009dc111c0277043f009dc1cac02770723009dc1c840277071f009dc01c4027701f1009dc01d40277007d009dc03ec02770021009dc1cbc027700c3009dc1e240277010d009dc01dc0277075b0075402ce029e00b38218802ce0166013b8213804ee010e013b8049804ee0e4a013b8221804ee102a013b8223804ee087e013b800d804ee081e013b8012804ee0882013b802f804ee00b6013b8206804ee087a013b821d804ee00a2013b802a804ee00ae013b8029804ee0816013b8009804ee002a013b8008804ee0006013b8002804ee0812013b8203804ee0e56013b8391804ee0e42013b838f804ee0806013b838d804ee0256013b80b2804ee04ee013b839a804ee0f66013b83dd804ee0f7a013b80c6804ee0e5e013b8118804ee0096013b8027804ee033e013b8124804ee0042013b8169804ee042e013b8062804ee0842013b80ca804ee0852013b809d809c604e20285831480a160c66028581c18186a04e3025b0138c097c04e302710142c0da4050b028f0342409de081e02778392809de08860277840a809de087a0277821d809de00a202778223809de087e02778395809de0e4602778390809de0e3e0277813b80a160e5e0285802580a1600420285821180a160186028580628034a04ef0725013bc110c04ef0815013bc1e2404ef078f013bc01dc04ef075b013bc0a4404ef0423013bc031401a5014f80598053e084e014f80438053e0126014f83928053e0886014f840a8053e088e014f821f8053e0036014f82078053e004a014f82208053e00c6014f802f8053e00b6014f82068053e087a014f821d8053e00a2014f802a8053e00a6014f82058053e0026014f800a8053e0022014f80018053e000a014f80038053e0812014f82038053e0e56014f83918053e0e42014f838f8053e0806014f819a8053e029e02778416809de00e20277803a809de00f60277803e809de004202778397809de084602778061809de018a0277839a809de0f120277803b809de06a2027783a7809de05a602778184809de057e0277813b80a16050a02d5816a80b7605ba02e1832680b860706061e816ec1f4c060d02d5814f80b560c8e02d583e780c0a05a70417002140a16050a02d3820480b4e080e02d3822380b4e088202d3821e80b4e087602d3815f80b4e046202d3811680b4e04ee02d3812480b4e05de02d3800680b4e05a602d581b180b56074a02d581d580b56064202d5815280b5607a202d5834780b5604fe025c8169c111c05a704410169c0a7c05a707cf0169c075405a70303034b40a7e0ce6029f83e980b4a050b04470142c1104050b0285014fc1914053f0649014fc1f4c060d) (ReplayFast.packedGroup 3 0x85819a802160292008583e780216041a008583c480216029e0085821b80216010e0085821f802160036008580318021600be0085821d8021600aa0085802b8021600a60085800980216002a00858201802160e360085838c802160e2a00858389802160846008583ab80216024e0085803b80216085e008583ad802160eba008581a580216038e008580e78021603a600858169802160336008581058021602fe008580c08021603160085800780216089200858054802160116008580428063602de018d83b9806360852018d83bb806360782018d81dd806361016018d81d7806360566018d81bc806360712018d83f8806360506018d82be80636063603a4809dc048c02770825009d4053e0166))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43f0045c10f4011703c10045c02b4011702b50045c0254011705ab0045c023c0117058b0045c0a1c01170253013e402160e4a0085822180216102a008582238021608820085800380216000a0085800180216004a0085804980216080e0085820580216081a00858204802160022008582078021601660085839a802160276008580dc80216087a) (ReplayFast.packedGroup 0 0x45c110c011708150045c111c011704410045c1f3c0117))))
def a10 : List (Nat × Nat) := [(66,0x10003e01e00ea05d0200074036017008803c012005), (69,0x29810007e83d01b80be056827811c07c03c01700a004a024011008002e014007803000c), (89,0x1000308074036017008803c012005), (157,0x6dc2000f4070027013409604802380f8078030012008002c014008003c018), (167,0x4000fc07c03c0074036017008803c012005), (335,0x2000f407803701760ac03f01f00e002c), (361,0x4b80dc03e01800bc054026)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f0050c016c0143040d0050c10ec0143043d0050c0154014300570050c014c0143040b0050c1024014304070050c0034014302d30050c0114014301770050c071c014300210050c06c4014300cb0050c04ac014300cf0050c07dc014301850050c0a5401430381013040216016600858043802160e4a0085822180216102a0085822380216087e0085800d80216081e00858012802160882008580318021600b60085821e802160876008580288021600ae008580298021600260085800880216000600858395802160e4600858390802160e3e008580428028600e200a1803a8028600fa00a180e680286004200a18397802860eae00a183c48028602aa00a1803b802860eb6034a8042c0214014300b30050c021c014300930050c1c94014304430050c2054014304470050c10fc0143001b0050c0094014304410050c018c0143005f0050c016c0143040d0050c10f40143043b0050c0144014300550050c015c014300530050c102c014300130050c0054014300110050c000c014300050050c001c014304070050c1cac014307230050c1c84014300b70050c10dc014300a1009bc1cbc026f004f009bc0724026f02d3009bc0d2c026f01c1009bc1094026f01db009bc0e4c026f012b0093c0d3c026d00a1839280286088600a1840a80286087a00a180c580286081e00a1821d8028600aa00a1802b8028600a600a1820580286088e00a18220802860e4200a1838f80286080600a1839a802860f1200a183c78028600ee00a183ad80286069600a180e180286038e00a180e980286004200a1816980286084600a1809380286085e00a180ed8028602da00a182158028605d200a180a980286104a00a183e680286059200a1805080912016f0725005bc110c016f0815005bc10f4016f0005005bc000c016f018b005bc0214016f00b3005bc021c016f0093005bc103c016f0025005bc111c016f043f005bc1104016f005f005bc016c016f040d005bc10ec016f0051005bc0154016f0053005bc102c016f0013005bc0044016f0407005bc1cac016f0723005bc1c84016f071f005bc0594016f0179005bc1cbc016f004b005bc013c016f019f005bc0084016f02d3005bc0284016f014f005bc02dc031b07b700c6c04dc031b081300c6c0b1c031b0247013d404de0406013782c3804de03aa0596805bc108c016f0725005bc110c016f0815005bc10f4016f043b005bc0144016f0057005bc102c016f0003005bc0014016f0007005bc100c016f0717005bc1c4c016f0137005bc049c016f074f005bc046c016f0017005bc1084016f0753005bc02ec016d01798392805e608860179840a805e6087a01798002805e60006017980c5805e6010a01798059805e6010e01798049805e6088e0179821f805e6003601798207805e6004a01798220805e600be0179802d805e6081a0179821d805e600aa01798029805e6081601798009805e6002a01798008805e6080e01798390805e60e3e01798201805e60e6a017983c4805e602aa017983c7805e600420179803b805e6008a0179804c805e60e9e01798169805e602f2013680c5c1f04031707c300c5c1f14096101798221805e6102a017980b2805e6088e01798220805e60142017980a7805e603660179820e805e6012201798215805e602f2018b83e68062e1026018b81638062e048e027a80bcc054c02f305c900bcc1f4c02f303ad01e14053e088e014f82208053e025e013a8050c111c014304410050c08c40143015d0050c04bc0143008b0050c0ccc0591008b82238022e0882008b821e8022e0cae008b83418022e0c4e008b811e8022e04a6008b8132809f2010b00870042c1c94010b04430042c2054010b04470042c10fc010b001b0042c103c010b00250042c1104010b00630042c016c010b043d0042c10ec010b00510042c015c010b00530042c004c010b00110042c000c010b072b0042c1c8c010b07210042c1c7c010b014f0042c0214011700710045c01d40117007d0045c0734011700210045c1cbc0117034b0045c1d5c011707890045c1d6c00ed008580a780216086e008583928021608860085840a80216087a008580028021600060085819a802160166008580438021601260085820780216004a008582238021608820085821f8021600c60085802f8021600b600858206802160876008580288021600aa0085802b8021600a6008582058021600260085800a8021600220085800380216081200858203802160e5600858391802160e420085838f8021608060085838b802160e2a0085838980216010a008b83978022e0096008b80278022e013a008b80bc8022e0392008b80108022e05a6008b81a58022e0382008b82118022e084a008b83ad8022e0726008b800b8022e0032008b80ff8022e001e008b80fa8022e0142008b80458062e0302018b841280d3a030302cf00c0c03840b21013b82de804ee104a013b8163804ee066602c88045c10bc011704430045c20540117043d0045c0cd4011704470045c11040117013b0045c05240117020d0045c1f3c011703bb0045c02b40117042b0045c05bc0117008d0045c10a4011705d90045c172c0117031b01d240216029e008583928021608860085840a80216087a008580028021600060085819a802160166008580438021601260085820780216004a008582238021608820085821f8021600c60085802f8021600b6008582068021608760085802a8021600ae008580298021608160085800980216002a0085800880216000e0085820480216080e00858390802160e3e0085838b802160e2a00858389802160e6a0085809d802160372008580a480216010a008b80108022e008a008b804c8022e0386008b81698022e0696008b83ad8022e002e008b800c8022e001e008b80508022e01160181841280d3a011704430045c20540117043d0045c0cd40117020d0045c111c011704410045c022c0303032900c0c0254030305ab00c0c05a40303058b00c0c0a1c0303025300c0c099404f9) (ReplayFast.packedGroup 3 0xb78164802de027600b78123809ea014307250050c110c014308150050c10f4014300050050c000c0143018b0050c0214014300b30050c021c014300930050c111c0143043f0050c006c0143040f0050c00940143040d0050c102c014300130050c0054014300110050c001c014304090050c101c014304410050c1c840143071f0050c100c014307350050c1e24014307930050c1e2c014300770050c1d6c014300a1005bc02dc019f01270067c1f34019f02c70067c0b24019f013b0067c091c04f500b7821e802de031600b78223802de088200b78118802de02ba00b78091802de066600b783e680b220143078b0050c1cd40143040f0050c0094014304470050c11040143043f0050c018c0143))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43f0050c11040143005f0050c016c0143040d0050c10ec014300510050c0154014300530050c102c014300130050c101c0143072b0050c1c8c014307210050c0284016f072f005bc013c016f02d3005bc02dc019f02310067c0574019f008b0067c0ccc019f07cd0164402de087a00b780c5802de088e00b78220802de024e00b783e6802de058e) (ReplayFast.packedGroup 1 0x14307250050c110c014308150050c10f4014300050050c000c0143018b0050c02cc014300870050c024c014300250050c111c0143))))
def a11 : List (Nat × Nat) := [(66,0x10003e0074036017008803c012005), (69,0x36e0e006002f811c06002000b8058028), (80,0x2000be0200074036017008803c012005), (147,0xdb830013c09a04b02380c004001700b005001e), (157,0xdb84001c00bc05c02780c004001600a003c018), (192,0x8003d417c0bb05c027812c08803e01e009004001600a003c018), (197,0xb905b8100050018)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4430022c2054008b04470022c10fc008b001b0022c0094008b04410022c018c008b005b0022c10f4008b043b0022c0144008b00530022c004c008b00150022c0044008b00030022c1cac008b07230022c1c84008b04270022c02a4008b00b30022c031c008b00c30022c011401eb0071007ac01f401eb00fb007ac1cbc01eb0789007ac043401eb0077007ac1d6c01d500b38207802ce0e4a00b38221802ce102a00b3821e802ce087600b38028802ce088e00b3821f802ce0e5600b38391802ce0e4200b3838f802ce004200b38067802ce009600b3808681cba0153040f0054c1c94015304430054c20540153043d0054c10ec015300510054c015c015300530054c111c0153043f0054c1cac015307230054c1c840153071f0054c10dc015301c10054c070c015301c90054c00840153072f0054c030c06d5004582138011600860045821c80116010e00458049801160e4a0045822180116102a0045822380116087e0045800d80116081e004580128011608820045802f8011600b60045820680116087a0045821d8011600a20045802a8011600a6004582058011600260045800a8011600220045800180116000a00458203801160e5600458391801160e420045838f8011602ca00458022802a60e5e00a98025802a6009e00a9807b802a6004200a98169802a6018600a98042802a604ea00a98075802a6084a00a983ad802a6072600a9803b802a60be600a981ef817da010b040b0042c0284010b022d0042c1094010b02090042c1d64010b00770042c196c010b062b0042c07540d0d004583928011608860045840a80116004a004580b280116087a00458002801160006004580c58011600860045821c80116010e0045804980116088e0045821f801160036004582208011600be0045802d80116081a0045821d8011600a20045802a8011600ae004580298011608160045800980116002a0045800880116000e00458203801160e420045838f8011608060045838c801160f120045808680116008a0085816980216010a00a98050802a6019e00a98061802a6018a00a9803b802a60eb600a983ae802a6041200a9807f802a602fa00a980d1802a606e200a98224802a6015200b38059803d6032600f583c6803d601ea00b7805b8041e07e2010781f3817f201eb042f007ac044401eb016d007ac10ac01eb0785007ac04b401eb013503b9402ce019600b38059802da019f04270067c103c019f00210067c03c401d100b38086802ce0f1200b38392802ce088600b3840a802ce02ca00b3821e802ce031600b3821c802ce087600b38028802ce00ae00b38205802ce088e00b38220802ce087e00b38201802ce018600b38062802ce00ee00b383ad802ce0eba00b38104802ce01fe00b380be802ce034600b380598033e06e200cf8224802a2019703f10065c0f9c019703f70388402de0bde00b781ef817c2016707890059c1cd40167042f0059c066c0167016d0059c05fc0167042b0059c1e140167018f0096402860b0e00a182cb8028603aa05a88042c004c010b07250042c110c010b08150042c10f4010b043b0042c014c010b00550042c111c010b043f0042c1104010b005f0042c021c010b00030042c0044010b00150042c016c010b00250042c006c010b00430042c10e4010b00450042c0b4c010b010d0042c1e24010b07350042c0594010b04270042c024c010b040f0042c1034010b040b0042c0014010b00070042c1024010b04070042c100c010b071b0042c08c4010b022d0042c1094010b02910042c0824010b04230042c030c010b00c50042c03fc010b017d0042c068c010b00770042c1d3c010b075d0042c0214014304310050c02840167037b0059c0b14016702390059c0dbc016704d90059c12fc016702530059c099404f900a180128028602ca00a1820380286014200b38217802ce020e00b381c5802ce0cc200b38319802ce03aa068c8050c10e40143037d0050c0f2c07fd008580b280216045a00858212802160462008582238021608820085821f80216087a0085821d80216010a00a181bd80286047200a1828a8028607da05168042c062c010b00850050c044c014300a10059c0f84016703eb036f402860d9e00a181ec81b42010b07890042c1cd4010b04390042c10bc010b019b0042c05b4010b03530042c05fc010b042b0042c1124010b00a90042c063c010b0785009640116021a004583c480116084e00458207801160e420045838f80116008a0085807a80216004200858075802160186008583ad801da008700870021c024c008707250021c110c008708150021c111c0087043f0021c006c0087040f0021c0094008704410021c018c0087005f0021c016c0087040d0021c10f40087043b0021c0144008700550021c015c008700530021c102c008700130021c0054008700110021c000c008700050021c001c008704070021c1cac008707230021c1c840087071f0021c100c008700b30021c0214008700430050c01c4014300750050c01ec0143007d0050c05ec014301cd0050c0084014302d30050c1cbc014301b10050c032c014300c90050c1cd4014307890050c1e2c014301850050c01dc014303350050c1d6c0143034b0050c0284016f01b9005bc0524016f01fd005bc0534016f0591005bc1624016f031b005bc0d84074900a1809980286027a00a1808e802860c8600a181c181872008700850021c02cc008700870021c024c0087040f0021c0094008707250021c110c008708150021c111c0087043f0021c11040087005f0021c016c0087040d0021c10f40087043b0021c0144008700550021c014c0087040b0021c004c008700150021c0044008700030021c0014008700070021c101c0087072b0021c1c8c008707210021c1c7c008704030021c062c008700a10021c0a84008708250021c00a4008702bf0021c0d3c008705870021c165c00870043005bc1eb4016f0263005bc0114016f004f005bc05dc016f028f005bc0084016f072f005bc06c403ed) (ReplayFast.packedGroup 3 0xff8220803fe0f1600ff807f8041e0f9a01078083804460372011184098044607d2011182ca80446051a05a68083c1c94020f04430083c2054020f00050083c102c020f040d0083c0094020f00930083c010c020f00450083c000c020f00a90083c1e2c020f00ff0083c111c020f043f0083c006c020f07930083c1e24020f00770083c1d6c020f01650083c1104020f00630083c016c020f00130083c0044020f00070083c101c020f04030083c0e3c034100ff8203803fe01ea00ff80dc803fe0b9200ff81f18171201eb0165007ac101c01eb008b007ac003404cd00a980b2802a6080e00a9811d802a6057a00a98006802a6024e00a980ae8022a008b00430022c10e4008b00870022c1c94008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xff8221803fe102a00ff8002803fe000600ff8205803fe081a00ff8012803fe012600ff8021803fe008a00ff8054803fe02ca00ff821e803fe031600ff8203803fe088e) (ReplayFast.packedGroup 0 0x10782038041e02ba010781c280aaa01eb0407007ac03d4020f01b90093403fe0e4a))))
def a12 : List (Nat × Nat) := [(33,0x800074036017008803c012005), (34,0x308074036017008803c012005), (66,0xdb85801800be04d023810006102d01500a004001700b005002000f006002e005), (80,0x36e0c005f027811c04001700b005001e), (84,0x36e10104d02580fc07c030010005802800f006002200f), (89,0x8003081700b405001e008003c01d00c005c012005), (91,0x40418209e03f01f00e001e), (101,0x2020f106081f80f8078), (103,0x10006102e01600a003c010007402800c), (122,0x1b7060026812c07e030010005c02c014007802200f), (127,0xfc0750200074036017008803c012005), (131,0x36e10106082f813e09a04b01f80c002800f006002200f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45802d801160876004580288011600a60045800980116002a004580088011600060045800280116000e00458395801160e460045839080116009a0045803c8011601360045807980116038a004583978011600e2004580c580116008a009782248025e001a009780518025e012e011183e68044604720111811b8044605920111823d80446050e047e804bc1094012f00c9004bc1cd4012f0427004bc1c94012f0443004bc2054012f0447004bc1104012f043f004bc018c012f043b004bc10f4012f0057004bc014c012f040b004bc1c7c012f0717004bc1c4c012f0021004bc025c022304370088c05cc022301dd0088c041c022300ef0088c1084022307590088c1d54022300b50088c02ec002d010783e98041e0f120107839a8041e084a010782118041e0ec6010783ab8041e07820107803b8041e0762010783a780d12019304270064c102c019307170064c1c4c0193078b0064c1e4c019300c90083c03bc020f04210083c1d64020f00b50083c02ec002d00c9821380326017a00c9806880326021a00ea804bc010c012f0443004bc2054012f0447004bc1104012f043d004bc0afc012f0427004bc0084012f07d3004bc0eb4012f028b004bc0f0c012f03d7004bc108c012f042b004bc0bd4012f0399004bc03bc012f00ed004bc025c019300b90358401160e4a0045822180116102a0045821e80116031600458206801160816004582238011608820045815f80116045a004582128011604620045821f8011600c60045821d8011600ae0045802980116008a00c983e680326047200c9811b80326059200c9823d80326090a00c981498032606ae00c982448032602b604908022c1034008b040b0022c1c94008b04430022c2054008b04470022c1104008b043d0022c0afc008b022d0022c1094008b02310022c10fc008b00630022c10ec008b00570022c014c008b00450064c024c019303570064c010c019301d900b94024e0aa60093811a8137a008b07350022c1034008b040b0022c1c94008b04430022c2054008b04470022c1104008b043d0022c0afc008b022d0022c1094008b02310022c109c008b043f0022c018c008b043b0022c015c008b00530022c1c5c008b07130022c0084008b00450049c010c012701730049c0774012700870049c03bc012704210049c1d64012707550049c005c012700bb005a4021e0e4a008782218021e102a008782238021e0882008783e98021e0e6a008782068021e0e3e0087838b8021e0e2a008782118021e0ec6008783ab8021e07760087800e8021e0856008780448021e01aa008780418021e011a00cc8022c1f4c008b022d0022c0d5c008b03410022c0a2c008b033d0022c154c008b06bd0022c11ac008b032d03eb4010e0abe0043811a813b20043055d0010c08d409d5001b80128006e0e4a001b82218006e102a001b82238006e0882001b821f8006e00c6001b802f8006e00b6001b82068006e087a001b821d8006e00a2001b802a8006e00ae001b80298006e0816001b80098006e002a001b80088006e0006001b80028006e080e001b83958006e0e46001b83908006e0e3e001b82078006e0126001b80438006e0086001b821c8006e008a001b800d80086086e002180e0800860386002180e3800860392002180e68008603a6002180108032605a600c983978032600e200c980c580326015200c9809380326104a00c983e68032601ea00c981f980326102600c9808380326036201ea8054c111c015304410054c10f4015302bf0054c08c40153015d0054c022c015302390054c0bfc015304c50054c075409a5001b80228006e0086001b80438006e0126001b83928006e0886001b840a8006e088e001b821f8006e003600a98207802a6004a00a98220802a600c600a9802f802a600b600a98206802a6087a00a9821d802a600a200a9802a802a600a600a98009802a6002a00a98008802a6000600a98002802a6000e00a98203802a60e5600a98391802a60e4200a9838f802a6080600a9805480326105a00c980388032600ea00c9803d8032600fa00c980bd80326004200c98169803260e5e00c983ab803260f1200c9803b803260eb600c9806480446023a0111807a804460222012d80d8804b60f1601d6808ec111c023b0441008ec10f4023b0029008ec0b040b690111807a80446020e011181ee804460b2a011182d38044603aa05b48083c164c020f05a50083c07540b6500f582c6803d60b3e00f580ea816b2019307350064c108c0193040b0064c111c019304410064c10f4019302bf0064c08b40193015d0064c03d4019300c90083c06c4034100c98064803fa01eb066f007ac1a5401eb01d5032140326088e00c9822080326025e00c9821e803260f6200c981e38032607b600c981ec80326057200c98064803d201ff0641007fc19b401ff01d50349403d60d2200f58132819a2019304390064c10bc0193016d0064c0ff40193042b01de402a6008a00a98021802a6010e00a98049802a6004a00a98392802a6088600a9840a802a6088e00a9821f802a6088200a9802f802a600b600a98206802a6087a00a9821d802a600a200a9802a802a600a600a98205802a6002600a98001802a6000a00a98003802a60e5600a98391802a60e4200a98201802a6031600a980b2802a601fe00a98397802a6009e00a98169802a601ea00a983e6802a6020e00a9805480326102600c981278032607d200c9813d80326042a00c9818e8174a015307250054c110c015308150054c00140153040b0054c1034015300250054c024c015300450054c004c0153043d0054c10ec015300530054c0154015304470054c10fc015304410054c017c015300870054c1c8c0153072b0054c1c840153005b0054c0144015300ff0054c1cbc0153004f0054c0b4c015300f50054c000c015300430054c02a4019300110064c1c7c0193040f0064c012c019300210064c0324022301650088c006c022300070088c101c022304030088c0e3c022302ab0088c0f9c03ed) (ReplayFast.packedGroup 3 0x2bf004bc101c012f0231004bc1ec4012f043b004bc010c012f003d004bc0d5c012f078b004bc024c012f000d004bc078c012f0399004bc0a9c012f03ab004bc0f5c012f03a9004bc1ea4012f07f7004bc202c012f03b3004bc0b94012f07f1004bc0d740c41003b820a800ea007b0043001ec062c007b02bf001ec1ec4007b0021001ec1f4c007b03ad001ec0f0c007b03d7001ec0ae4007b042b001ec2004007b0809001ec0a94007b039f001ec1eac007b003d004bc1fc4012f0379004bc1fcc012f07f5004bc097c0c290045821680116081a0045820380116004a00458205801160e4a0045822180116102a004582238011608820045821e80116057e004581168011604620045800d80116087e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12780a28049e01260127819d8049e067e0127808e8049e046a012782738049e09c6012782608049e089e012780b08049e065a07d6808ec153c023b0537008ec1504023b0557008ec0c2c023b0373008ec0d94072d0111821e804460316011182a7804460a6e011181b380a8a012f0735004bc10f4012f018b004bc00ec012f0447004bc1104012f) (ReplayFast.packedGroup 0 0x49e0042012782168049e001a))))
def a13 : List (Nat × Nat) := [(13,0x74036017008803c012005), (16,0x7e030014209f03e0100038018), (29,0x4b007803001680a804800c), (30,0x4b02000f407703001760b7050827c13408803f01f008003c01b80c0054028012007003000c), (33,0x7f030014209f03f0100038018), (34,0x4b420009f0378184036017008803c012005), (67,0x29810007e81f00ea06f02e814009c01e00e006c012005), (73,0x67030014209f0270100038018), (75,0x1b709604001dc0c004f826812c08804201f80ea04802000f006002a014009003c01c00c004401e00c), (84,0xdb827c134096047018008002e01600a003c018), (100,0xb001f40ea06102f014009002000f006002e005), (122,0x36e0e005f027811c06001700b005001e), (127,0x36e0fc07002f811c07c03000b8058028), (131,0x4001fc0fd070037c19c0bb03e01d40ba01e00d806002e005), (136,0x6dc2000f907a038018009c04d025812008e03c01200800280100078038018), (142,0x8003f41dc0cf06002700e004802000b005001c), (147,0x4001e80df06002f014209f03f81f00de04802000bc05802800e006002200f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4470051c10fc014704410051c017c0147005b0051c10ec014700510051c102c014700130051c1cac014707230051c1c840147071f0051c100c014701650051c028c019b072f0066c0134019b003b0066c0114019b07cd0066c0b1c019b013701644011602ca0045821e8011603160045820380116088e00458220801160a3e004582e48011601420045824c801160b860045822f801160b8e00458022803360f4200cd81d680336001a00cd840780336042e00cd81e9803360b7600cd83f180336067207d68051c000c014701070051c1c94014704430051c2054014700250051c05940147042d0051c10f4014700050051c062c0147003d0051c006c014704470051c10fc014704410051c017c0147005b0051c10340147040b0051c004c014700150051c0044014700070051c1c8c0147071f0051c100c014707170051c1c54014707350051c0114014707cd0051c0b1c014702c90051c04cc014701370051c00ec0147009b0051c03cc014701350051c02240147000d0051c028c019b04230066c1d8c019b07570066c0a64019b02e30066c0074019b00d50066404de04f60137811f804de0a32013781468146a026b009b009ac03cc026b00870044404ce0a5a0133811f8129a020f00250083c1d9c0281008982138022608160089838b802260e26008980768022601de00898210802260eb20089805c802260eaa0089800b80226017600b48022c147c008b05c90022c1264008b05c30022c117c008b05c70022c1f44008b07a10022c0eb4008b028b0022c085c008b03d30022c1f9c008b032d0022c1f8c0fad003d8213800f60036003d8012800f60e4a003d8221800f6102a003d8223800f6087e003d8220800f600be003d802d800f6081a003d821e800f60876003d8028800f600aa003d8029800f60816003d8009800f6002a003d8008800f60006003d8002800f6000e003d8203800f60e56003d8391800f60e42003d838f800f60e2e003d838a800f6057e003d8118800f6045a003d8212800f6007a004580388011600f20045803d8011600fa0045804f8011601f60045801d801160e5e0045839a801160f120045806480116008a00898211802260ec6008983ab80226003a008980868022601120107806a8041e02be010780c18041e0412010780668041e03e6010780f28041e03e2010780bf8041e0ed6010783b68041e0ef6010780468041e01a20107820d8041e05a6010783a18041e089201078083804ce024e0133811a804ce099a0133826b804ce03aa04bc8093c14f4024f054d0093c07540a8d010782118041e0e6a010783e98041e051601068068c10b401a301590068c003402ad004582138011608160045838b801160e26004580768011601de004580f8801160842004583ac801160eaa0045800b80116017600b4801ec1c94007b0443001ec2054007b0447001ec1104007b043d001ec0afc007b040d001ec101c007b040b001ec0094007b0231001ec006c007b043f001ec017c007b005b001ec10ec007b0055001ec014c007b0013001ec000c007b0005001ec1c8c007b071f001ec062c007b003d0022c1f34008b02390022c08dc008b02c90022c11ec008b028d0022c0a1c008b047d0022c11fc008b003b0022c011c008b00450169400f6081a003d8203800f6004a003d8205800f60e4a003d8221800f6102a003d8223800f60882003d821e800f6057e003d8116800f6084a003d8118800f60036003d821f800f600c6003d802f800f600b6003d821d800f600aa003d802b800f600a6003d8009800f60006003d8002800f60e46003d838f800f6007a00d180688049e0086012781a58049e038a012780e38049e0076012781698025a01a3040d0068c101c01a300250068c102c01a307250068c110c01a308150068c111c01a304410068c10f401a302bf0068c08b401a304250068c08c401a304270068c006c01a3043f0068c017c01a3005b0068c10ec01a300510068c004c01a300150068c004401a300030068c001401a300070068c1cac01a307230068c1c8401a3071f0068c0d5c01a300930068c003401a300970068c00ec01a3004d0068c026c01a300f30068c1cbc01a307350068c032401a300210068c1f4c01a303ad0068c0a2c01a303c30068c108c01a3042b0068c0bd401a300ed0068c03bc01a300910068c02e4011d003d8206800f6080e003d8012800f60816003d8392800f60886003d840a800f6088e003d8220800f6087a003d815f800f6045a003d8212800f60462003d800d800f6087e003d8031800f600be003d802d800f60876003d8028800f600ae003d8029800f60026003d800a800f60022003d8001800f6000a003d8003800f60e56003d8391800f60e42003d838f800f6008a003d801d800f6007a00d1804b80346018200d180ec8034602e600d180e48034603a200d1806481cba0183000d0060c024c0183033f0060c0cec0183012d0060c0084018307d30060c049c018308070060c203c0fad009782238025e08820097821e8025e057e009780428025e046a009782608025e0962009780ea81342010b054b0042c14dc010b01d502a0400f60e3e003d8391800f60026003d8392800f60886003d840a800f6088e003d8220800f6087e003d802d800f600be003d8022800f60076003d8216800f6081a003d8203800f6004a003d8205800f6087a003d815f800f6045a003d8212800f60462003d8213800f60036003d8031800f60876003d8028800f6002a003d8008800f60006003d8002800f6000e003d8395800f60e42003d8201800f60e36003d838b800f60e2a003d8389800f60086003d804b800f606ae003d81a0800f6067a003d8397800f60126003d807b800f6036e003d8006800f6007a0085821a80216010a00c180da8030601de00c180f380306084200c183ac80306002e00c1800f80306017600c1800e803060e9200b48042c02f4010b00d10042c03040109003d8096800f60042003d801e804ce100e0133840781f5a025b044f0096c08d408ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70043c000c010f040b0043c0094010f001b0043c00f4010f043d0043c0014010f018b0043c1cd4010f00cd0043c1f34010f00a30043c10fc010f005f0043c016c010f00130043c0054010f00110043c1c8c010f071f0043c0b1c010f02c90043c04cc010f01370043c0354010f0087001d40356001a00d580a180a62010f00f30043c026c010f04270043c04d4010f0087006ac1d9c01ab00e3006ac043401d100cd828f803360b6e00cd824c803360b8600cd822f803360b8e00cd83e8803360f4200cd810b80336062a00cd818c803360fae00cd819280336076203c08051c10b4014707250051c110c014708150051c10f4014700050051c000c0147018b0051c00f40147001b0051c00940147) (ReplayFast.packedGroup 2 0x10f07250043c110c010f08150043c10f4010f00050043c000c010f018b0043c00f4010f001b0043c0094010f040b0043c001c010f04470043c1104010f04030043c1cd4010f00cd0043c2094010f07250043c110c010f08150043c111c010f04410043c100c010f))))
def a14 : List (Nat × Nat) := [(30,0x10004f8184036017008803c012005), (34,0x1b708003b818009e04b02200fc07c02000b005001e00e006002200f), (66,0x36e0c005f027011c04001700b005001c), (67,0x8001f00ea06f0308100036017008803c012005), (68,0xb001d40c205e02e014009002000f006002e005), (75,0x6dc1800a104f823808002e01600a0038018), (81,0x8001f80f806f0308100036017008803c012005), (96,0x2000df06002ec14209f03f81f00de04802000bc05802800e006002200f), (102,0x2000f406002ec17009e04b02200f80480200078038018), (104,0xb701f80e006f035019802200f), (131,0x3f01bc0be01b00c005c01e005), (147,0x36e0fc05f027011c07c01700b005001c), (150,0x30014209f0498100038018), (153,0x7e030414209e03e0078038018), (155,0xc1058828413c02c0140078038018)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15583ad80556003a0155800f8005a02a7015300aac0b2c02ab024500aac09ec02ab03df00aac086402ab07a102974054e0266015381ef8050a026b040d009ac102c026b0717009ac1c54026b0713009ac04d402a7007b00a9c007402a7075b00a9c007c002d014f83c48053e0e6a014f83928053e0886014f840a8053e087a014f80c58053e0816014f82238053e0882014f83d88053e0e46014f838f8053e0806014f828f8053e0b6e014f824c8053e0b86014f822f8053e0b0e014f83e88053e0f42014f83df8053e042e014f83d68053e0842014f818a8053e0632014f81908053e0b2e014f83eb8053e0b8a014f801d8053e0ea2014f83c78053e01e6014f803b8053e0eb602088083c00f4020f04390083c006c020f00250083c1c94020f04430083c2054020f04470083c1104020f043f0083c018c020f005f0083c016c020f040d0083c10ec020f043d0083c015c020f00530083c102c020f00130083c0054020f00110083c000c020f00050083c001c020f04070083c1c8c020f071f0083c0afc020f02310083c08b4020f04250083c01ec020f00f30083c0744020f003b0083c05cc020f00870083c08e4020f02370083c123c020f03df02484021e088e008782208021e087a0087815f8021e080e008781188021e012e008780218021e001a008781ab8024a00f70135003dc04340411003d800d800f6004a003d8392800f60886003d840a800f6088e003d8220800f6087e003d802d800f6081a003d821e800f60876003d8028800f600a6003d8205800f60026003d800a800f60022003d8001800f6000e003d8395800f60e46003d8390800f60e2e003d838a800f60e26003d8043800f600e2003d803e800f601f6003d8397800f6026a003d800e800f6003e003d800b800f60eb6003d8064800f6000e003d8001800f60022003d800a800f6004a003d8391800f60e4a003d8221800f6102a003d821d800f6088e003d821f800f60e56003d8390800f60882003d802d800f6087a003d8028800f60026003d8029800f6010e003d8038800f600fa003d8397800f601f6003d8389800f60816003d838b800f60e2a003d8206800f60036003d809a800f6003a003d800f800f6002e003d83ad800f60112003d8211800f60e9e003d8086800f60e6a003d838f800f600be003d803c800f60076003d80e6800f600f6003d801e8041e00c60107802a8041e00ae010780028041e0806010780838053e05a6014f81a580c22026b0767009ac1d8c0111010783918041e0e4a010782218041e102a0107821d8041e088e0107821f8041e0e56010783908041e08820107802d8041e087a010780288041e0022010780098041e00a6010780438041e00e20107803e8041e0e5e010783c48041e039a0107807d8041e084e010780128041e00c60107802b8041e002a010780018041e020e013580f2804d602e601358074804d60ece013583ad804d60eae00768083c10b4020f07230083c1c94020f04430083c2054020f043b0083c111c020f043f0083c1cac020f07210083c1104020f005b0083c10f4020f00510083c0044020f00130083c014c020f00870083c01c4020f007d0083c1cbc020f07890083c1cd4020f071f0083c017c020f00790083c00ec020f00fb0083c00f4020f001b0083c0094020f040d0083c0054020f00030083c0014020f00070083c100c020f07170083c1c54020f0107009ac0224026b0209009ac108c026b0763009ac1d5c026b01f3009ac07c4026b001d009ac01dc026b015f009ac060c026b074f009ac05fc026b0309009ac1dac026b076d009ac003402b10087801e8021e0036008780128021e0e4a008782218021e102a008782238021e08820087821f8021e00c60087802f8021e00b60087821e8021e0876008780288021e00aa008780298021e00260087800a8021e0022008780018021e000a008780038021e080e008783958021e0e46008783908021e0e3e008782018021e03160087809a8021e010e014f80a78054e0e6a015383db8054e0e5e015380268054e009e0153801d8054e05a6015380508054e104a015381638054e026e02c88050c0d3c0141014f82218053e102a014f821e8053e0316014f821d8053e00aa014f802b8053e00a6014f82058053e088e014f82208053e019a014f84128053e0f9a014f81638053e0592014f80998053e026e014f801d8053e008e014f804d8053e038a014f81698053e0532014f814e8053e0286014f81d68053e0516014f81e18053e0846014f82158053e05ea014f80488053e093a014f811f8148a0287052f00a1c08fc095101358392804d608860135840a804d6087a013580c5804d6088e0135821f804d608820135802f804d600b60135821d804d600a20135802b804d6081601358395804d60e4601358390804d60e3e01358201804d6026a014383978050e009a014380cf8050e00760143809e8050e104a014383e68050e058e0143809b80b22027b051f009ec16dc027b0499009ec1e84027b0217009ec1084027b0321009ec1714027b01e700cb404d60e4a01358221804d6102a0135821e804d6031601358223804d6087e01358220804d600be0135802d804d60e460135838f804d60e6a013583c4804d60f16013583c9804d6014601358412804d60f9a01358163804d605920135809b804d6007601358079804d60192013583b3804d60eb600768051c16dc014704990051c161c014705c50051c0c840147036701d24021e0e4a008782218021e102a0087821e8021e000a008780018021e03160087801e8021e0036008780128021e088e0087821f8021e08820087802f8021e00b60087821d8021e00a20087802b8021e0816008780098021e000e008783958021e0e46008783908021e0e3e008782018021e014600878043804d60e5e01358026804d6033e0135801d804d601aa01358412804d60f9a01358163804d6026e02c8806ac147c01ab0499006ac033401ab07a1006ac066401ab0217006ac171401ab0421006ac0774032d) (ReplayFast.packedGroup 3 0x7b821d801ee00a2007b8395801ee0e46007b8390801ee00fa007b807d801ee00f6072e8083c1c94020f04430083c2054020f04470083c1104020f043d0083c0afc020f003d0083c10e4020f04270083c000c020f00250083c006c020f01550083c10fc020f00630083c017c020f005b0083c1034020f043b0083c0144020f00570083c014c020f040b0083c004c020f00150083c0044020f00050083c101c020f072b0083c1c8c020f07210083c1c7c020f04030083c041c02af072f00abc013402af00f700abc072402af003b00abc03ac02af00ed00abc05cc02af042100abc1d6402af076300abc1d4c02af008700abc0cdc00ed015582068055608160155838b805560e2a01558389805560ece))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51009ac1104026b043f009ac016c026b0155009ac10e4026b007b009ac01c4026b018b009ac018c026b005f009ac015c026b040b009ac1c8c026b071f009ac100c026b013500abc053c02af00f300abc074402af082500abc1f3402af003b00abc05cc02a5007b8392801ee0886007b840a801ee088e007b8220801ee087e007b802d801ee087a) (ReplayFast.packedGroup 0 0x9ac1c94026b0443009ac2054026b043d009ac111c026b043b009ac014c026b))))
def a15 : List (Nat × Nat) := [(30,0x800184036017008803c012005), (61,0x14104001840bc050024008003c01b00c005c012005), (67,0x36e0c004f826812c07e02000b005001e00e006002200f), (80,0x1b7060027811c04001700b005001e), (81,0x4001e80c005c02780f004802000a003c018), (106,0x5e02000c005d82e013c09604401fc0f807603a018409004001c0078038018), (131,0x13e07c0308100036017008803c012005), (154,0x10104f01f00ea0610280120060028010007803801b00c005c012005), (158,0xbc030017009e04b02200fa07603a018409004001c0078038018), (161,0x7f030414209e03f0078038018), (167,0x30013c08003a81840a004802000f006002a014008003c01c00c005c012005), (169,0x80830417c0bc05c027812c08803f01f008002c0140078038018), (170,0x17c03c01c00d806002e005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b8223801ee087e007b8395801ee0882007b815f801ee0462007b8116801ee02ba007b8092801ee00e2007b803c801ee00fa007b80e6801ee0076007b8397801ee02e6007b839a801ee00f6016383e78058e0fa20542803dc00f400f7043d003dc111c00f70441003dc1ec400f7007b00b1c092402c704c500b1c12d402c7050300b1c114402c7050900b1c1f0c02c707ad00b1c0d0402c7033d00b1c1efc02c707a503eb40256004a0095822180256102a0095822380256087e009582208025600be0095802d80256081a0095821e802560876009580288025600a60095820580256080e0095839580256012a016383978058e009a0163803e8058e0076016380388058e0316016380928058e0292016380b1805de0fa2017780ab805de09320177841280b1a02c7044700b1c110402c7051b00b1c147c02c707cf00b1c2094058d01498097805260b7a01498097805260a3e0149812081262024b04470092c1104024b043d0092c0afc024b02310092c0574024b003d000f40256004a0095822180256102a0095822380256087e009582208025600be0095802d80256081a0095821e802560876009580288025600a60095820580256080e009583d8802560e6a0095804a804960f160125819a80496024a014980a48058e00e20163803c8058e0076016380a78058e0fa2016380af8058e026a015680afc127c02bf049300afc126c02bf04a500afc0c6c02bf036701d24053e0a4a014f828c8053e0a42014f823c8053e0a56014f818e8053e06ce03a480a4c10f40293033500a4c111c0293044100a4c028c0293082500a4c1f34029302c70097c04bc0293023f00a4c090c093d012f8292804be048e04788092c0cd4024b00510092c014c024b040b0092c1104024b02bf0092c08c4024b015d0092c00f4024b001f0092c01c4024b00790092c00ec024b00eb0092c08d4024b04c50092c1414024b04b50092c13bc024b03670092c1eb4024b03ab0092c0a9404bd00eb8243803ae0ad600eb82b0803ae0a7200eb8190803ae06ce03a4804ac1cd4012b0025004ac110c012b0815004ac111c012b0441004ac10fc012b0063004ac017c012b005b004ac1034012b043d004ac10ec012b0051004ac015c012b0053004ac102c012b0407004ac03ac012b0125004ac01c4012b0079004ac027c012b01cd004ac00ec012b012f004ac0d2c012b0173004ac056c012b01df004ac0cd4012b009500a4c0524029f020d00a7c07f4029f07cf00a7c0534029f016100a7c0cac0a31012f8221804be102a012f8223804be0882012f821e804be025e014f80a78057e02b2015f83e28057e0f42021880acc1f4402b3049f00acc12a402b304a700acc0cac0515015783d080862029f044700a7c1104029f07d100a7c10f4029f07b100a7c053c02af07c5009a4053e0fa2014f824f8053e0952014f82538053e0456028a809ac1e84026b0241009ac1efc026b058d009ac1eb40b3d012f8221804be102a012f8223804be0882012f8292804be0a36012f8296804be0a5e012f83e7804be075a012f8145804be0786012f8211804be0652012f8215804be012205228092c110c024b08150092c10ec024b043d0092c015c024b00530092c102c024b04470092c1104024b018b0092c0334024b08250092c1f34024b02c70092c0b24024b01330092c04dc024b003b0092c026c024b01c50092c0464024b01430092c0d2c024b015b0092c07dc024b02930092c1464024b023f02494046608860119840a80466088e01198220804660f9a011981d6804660516011981e1804660846011982158046605ea0119804880466093a011981238175201d707350075c009401d704430075c205401d704470075c110401d7043f0075c018c01d7005f0075c016c01d7040d0075c10f401d7043b0075c014401d700570075c014c01d7040b0075c101c01d702bf0075c08c401d7022d0075c057401d7003d0075c007c01d700710075c01e401d7009f0075c073401d7003b0075c03ac0233034b008cc056c02330095008cc077c02e500958216802560e6a0095822180256102a009582238025608820095821e80256066a009580b180256024a0095821180256083a0095808c802560ed200948075c111c01d704410075c04bc01d7003d0075c10f401d707b10075c01ec01d704b50075c092401d705070075c131401d705090075c1f0c01d707ad0075c0a2c01d7022703df401ee087a007b8223801ee0882007b83d8801ee0f8a007b811a801ee08b2007b82a1801ee0a72007b82b6801ee0ad2007b83d6801ee0682007b819e801ee0f7e007b83d181f5a007b0239001ec08dc090d001f82708007e046a0554800ec000c003b0025000ec006c003b0155000ec1c94003b0443000ec2054003b0447000ec1104003b043f000ec018c003b005f000ec016c003b040d000ec10f4003b043b000ec0144003b0057000ec014c003b040b000ec004c003b0015000ec0044003b0005000ec001c003b072b000ec1c8c003b0721000ec1c7c003b0403000ec00f4003b0439000ec01ec003b0071000ec062c003b001d000fc03cc003f00f7000fc0744003f003b000fc1cbc003f0173000fc0594003f001f0075c1e2c01d700eb009ac053c026b07cd009ac041c026b02cb009ac09ec026b0219009ac1e84026b0519009ac0a340a35010780a18041e07ca010782958041e047e04a48075c059401d704070075c08c401d700870075c08e401d702370075c124401d703e502464007e0e46001f83928007e0886001f840a8007e0876001f82238007e087e001f83958007e0e42001f82208007e00b6001f821e8007e00a2001f80018007e0022001f800a8007e004a001f800d8007e007a001f821c8007e003a001f807b8007e0e5e001f80098007e00a6001f80038007e02aa001f803d8007e00e2001f80028007e020e0134800ec109c003b0155000ec1034003b040b000ec1c5c003b0715000ec1c4c003b00eb000ec03b4003b0759000ec1d8c003b0017000ec007c0039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b80298006e0816001b80098006e002a001b80088006e0006001b80028006e000e001b82048006e080e001b82238006e087e001b83958006e0882001b83918006e0e42001b838f8006e0806001b838a8006e081a001b802d8006e00be001b80318006e004a001b800d8007602aa001d800e801ee012a007b821c801ee00f6017980bc8060e02fa018383e88060e030a0183824f8060e0926018383e18060e0306018d80c68063e094a018f83c58063e0e5e018f80268063e00fa018f80e48063e0076018f80388063e02e6018f824a8063e0932018f80b28063e051a081280c6c10e4031b03f900c6c0f8c031b049900c6c12a4031b007100c6c073402e5018380c28060e0872018380c18063602ee018d803880636039a017280c2c1f1402ad018380c58060e02ae0183824f8060e0932018381f98129a02fb052500bec146402fb052100bec11e402fb07c300bec0c7404290179821c805e6087a0179821d805e600a20179802b805e600a601798223805e6087e01798395805e6029201798038805e600f20179803e805e6039a0179801d805e60e5e017980b9805e60e6a017980b1805e602f2017d824f805f60952017d80bb805f607c6017d83c58129202f3044700bcc110402f307d100bcc10f402f307b100bcc1f1402690177824f805de094e017781ee812a202c7052500b1c14bc02c703e300b1c0f7402c7052b00b1c1e2c0a59007b821e801ee0876007b8028801ee00ae007b8029801ee0816) (ReplayFast.packedGroup 0 0x6e0e4a001b82218006e102a001b821e8006e0876001b80288006e00ae))))
def a16 : List (Nat × Nat) := [(13,0x36017008803c012005), (15,0x70030014209f0300100038018), (30,0x3801820a104f8180038018), (117,0x4001e80e005c02700f006002400a0038018), (131,0x101060828413c07e03c0078038018), (140,0x5302000ff07e83d01820a104f01f00c0050022007803000c), (146,0x36e09f04d025811c0600200078038018), (151,0x30414209e0300078038018), (154,0x7a02f01700b2050827813a09903000b005001e), (164,0x28413c0600200078038018), (167,0x8003d017009e04e01e00c00480140078038018), (171,0x2e014009d04c8258110018), (172,0x4001e80bb04f027413007e03e018003c018), (175,0x4001e80b804f02600f006002400a003c018), (177,0x80827813807e03a818003c01c), (187,0x80827813007e03e018003c018), (190,0x5b828013c09c04b02200c00480140078038018), (194,0x2dc14009d04c8258110018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab804c802ae049200ab8095802ae03d200ab8067802ae084200b4804cc062c01330239004cc0264015700ab006bc1efc01af0217006bc1eb401af0281006bc0c840c4100ab80c5802ae084e00ab83d1802ae042600ab805a802ae01d200ab80f4802ae022600ab81d4802ae101200ab81ce81f5a01330239004cc194c01330121004cc198401330321004cc0e6407510025820580096080e002583928009608860025840a80096088e0025822080096087a0025815f8009600b60025821280096045e0025821f80096003a0025815b80096055a0025802f80096000a0025800180096002200258009800960876002580298009600a20025839e8009600360025838f800960e42002582078009600460025803a8009600e2002580c5800960e460025839580096009600258397800960e6a0025804c80096007e0025821380096002a0025820480096004a00ab8124802ae059200ab803180256012a00ab8266802ae051a04bc804ac0f0c012b03c1004ac10ac012b02f5004ac108c012b0091004ac12cc012b028d02614018e082a006380158018e0066006382158018e07860063825e8018e050e04d68012c102c004b04070012c1c94004b04430012c2054004b04470012c1104004b043d0012c0afc004b005b0012c1094004b022f0012c0074004b02210012c10fc004b02b70012c0ab4004b021f0012c1e7c004b005f0012c0014004b00030012c0044004b00130012c10ec004b00530012c0144004b073d0012c006c004b071f0012c1c84004b040f0012c008c004b00750012c01c4004b018b0012c1c8c004b072b0012c012c004b072f0012c1cd4004b04270012c001c004b04090012c1ec4004b04030012c1c6c004b07130012c08e4004b00630012c01ec004b0025004ac1a9c012b0631004ac0b9c012b02d9004ac0954040d007b81e1801ee0782007b817a801ee0846007b8198801ee0f46007b83ec8085a00c707130031c102c00c700030031c1c5c00c7075b0031c005c00c700190031c109400c707230031c1c9400c704430031c205400c7043b0031c111c00c7043f0031c1cac00c707210031c1cf400c7043d0031c014400c7001b0031c004400c7071f0031c103c00c700230031c012c00c7072f0031c1e2400c707350031c004c00c700530031c01d400c700710031c00fc00c704070031c1c5400c704150031c00ac00c700330031c003c00c7042b0031c037400c700d90031c0f0c00c706df0031c01dc00c706d70031c0f5400c7074d0031c0e840fad005b83928016e0886005b840a8016e088e005b82208016e003a005b81108016e087e005b815b8016e055a005b83cf8016e00be005b821e8016e057e005b80028016e0006005b80088016e0026005b821d8016e00a6005b80288016e0e7a005b800d8016e0e3e005b83908016e081e005b80118016e00ea005b80388016e0316005b83918016e0e56005b80258016e0e5e005b83c48016e0e6a005b80e18016e02e2005b80788016e0156005b82138016e0816005b800a8016e000e005b82048016e080e005b80648016e0112005b802d8018e08460063805f8018e0186006380628018e0056006381e08018e021a0063803b8018e0e9e006383ae8018e00f6006381178018e058e0062803dc01ec012b0249004ac12f4012b04d7004ac0a1c0591007b811c801ee0d4e007b836b801ee0d66007b83eb801ee0f46007b8166801ee06320312800ec017c003b0725000ec110c003b0815000ec111c003b0441000ec10f4003b02bf000ec0014003b0003000ec0044003b0013000ec10ec003b0053000ec0144003b043f000ec1cf4003b001b000ec1c7c003b0721000ec103c003b0023000ec01d4003b0071000ec062c003b0723000ec1cac003b004b000ec1cbc003b0789000ec1cd4003b01c3000ec05c4003b00f1000ec02ac003b003f000ec102c003b0015000ec001c003b0409000ec101c003b0231000ec08b4003b001d003dc109400f70415003dc00ac00f700c9003dc022400f70033003dc108c00f700bf003dc030c00f7042b003dc043400f70077003dc0ba400f7075d003dc018c00f707cd003dc08e400f702c9003dc12f400f70287026b4018e088e0063821f8018e0056006382128018e0882006380308018e08260063821d8018e087a0063802b8018e00a6006382058018e080e006383d88018e0c62006383458018e04a6006381538018e04e60063813e8018e085a006381e88018e04fe006381a58018e01ae070c802fc1c8c00bf0725002fc110c00bf0815002fc10ec00bf0447002fc10fc00bf072b002fc1c8400bf073d002fc10f400bf0051002fc006c00bf0011002fc1c7c00bf040f002fc008c00bf004b002fc1cbc00bf0789002fc004c00bf0053002fc01d400bf0071002fc05c400bf00f1002fc019c00bf003f002fc102c00bf0015002fc000c00bf0005002fc001c00bf0409002fc101c00bf0441002fc1c5c00bf0713002fc019400bf003b002fc10cc00bf001d002fc1e7c00bf02ad002fc088400bf005b002fc1d9400bf075b002fc005c00bf0077002fc047c00bf01ad002fc07fc00bf00c3002fc1e4c00bf078f002fc1e5400bf00b3002fc038c00bf01fb002fc050400bf01ab002fc10bc00bf076f002fc1e0c00bf016f002fc10a4022d005b83928016e0886005b840a8016e088e005b82208016e087a005b815f8016e0316005b83c48016e0e6a005b82078016e084e005b82058016e0f62005b82018016e0192005b80448016e0846005b805f8016e0186005b81e08016e00ee005b83a78016e004a005b81638016e09d6005b836b8016e0432005b83d181f5a004b0025002dc092400b704bd002dc133400b7028d01644009604720025832f800960c620025836b800960f5a002583eb800960f4607be800ec111c003b0441000ec10f4003b02bf000ec1cd4003b040b000ec08b4003b0425000ec0324003b0089000ec108c003b00bf000ec030c003b00c5000ec0434003b00d3000ec0824003b01e1000ec07740261) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x43f0012c1cac004b07210012c1cf4004b043d0012c0144004b001b0012c0044004b071f0012c103c004b00230012c012c004b072f0012c1e24004b010f0012c03c4004b00670012c0154004b00570012c014c004b040b0012c0054004b00030012c001c004b04070012c1c64004b07170012c1c54004b07130012c0094005f075b0017c005c005f00190017c0204005f00bb0017c0414005f005b0017c1d24005f00d90017c02fc005f07650017c003c005f00cf0017c0194005f00410017c00bc00bf0421002fc02d400bf078d002fc064400bf0773002fc1ddc00bf010b002fc10640e81005b83928016e0886005b840a8016e088e005b821f8016e0e7a005b803b8016e018600b28012c0224004b02090012c02fc0219001d8392800760886001d840a80076088e001d822080076087a001d815f800760e46001d821d80076087e001d8395800760e42001d839e8007600a2001d800d800760022001d838f80076081e001d8011800760096001d8397800760f12001d839a800760026001d80298007600ea001d80388007601e2001d8213800760816001d800a800760006001d800280076000e001d820480076080e001d83d8800760806001d838b800760e2a001d83898007600be001d800e800960f3e002581568009604420025802d80096084a002583ad80096045e0025800b8009600320025805d80096004a00ab8063802ae0f1600ab83c9802ae00ee00ab806c802ae01b600ab8007802ae0056) (ReplayFast.packedGroup 0 0x4b07230012c1c94004b04430012c2054004b043b0012c111c004b))))
def a17 : List (Nat × Nat) := [(14,0x20009f030807803a017008803c012005), (18,0x80030807803a017008803c012005), (49,0x25810007d03d01820bc05882600f803c01d80c005a02b014009003000c), (61,0x2000fd07d03d01c00da05e02e013809904b02200f8018), (74,0x5302000fa07a03041780b104c01f00a004401600a003000c), (76,0xb005602000f406d02f016e0b2050827c13209604902200fc07d03c01840b805602a014009004001600a0040018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89001fc108c007f0761001fc008c007f010d001fc0824007f01e5001fc07c4007f0335001fc00d4007f021d001fc08c4007f0235001fc12f4007f04f3001fc144c007f0517001fc0d9c007f039901d5400d60ac600358247800d60aee003582ba800d607320035819080ea2005f07350017c1c94005f04430017c2054005f04470017c1104005f043d0017c0afc005f001d0017c109c005f040b0017c0054005f00110017c000c005f00050017c1024005f04070017c10fc005f07230017c1c7c005f04030017c062c005f00250017c1f4c005f002f001ac1094006b0393001ac08bc006b02b7001ac0884006b021d001ac0f0c006b0023001ac01ec006b042b001ac0bd4006b0423001ac0924006b047b001ac120c006b02c9001ac0a34006b0091001ac11f4006b009b001a400be0e4a002f8221800be102a002f8223800be0882002f8203800be0006002f8205800be003a002f821e800be057e002f8002800be0316002f8012800be0fa6002f800d800be0026002f800a800be0022002f8003800be0e46002f838f800be005a002f801d800be005e003f8163800fe0472003f811b800fe0592003f823d800fe051a047c8017c1c7c005f07230017c004c005f07250017c110c005f08150017c001c005f00030017c0044005f00150017c006c005f04470017c101c005f040b0017c0074005f04410017c10f4005f02bf0017c0014005f018b0017c0094005f002d0017c00ec005f07d30017c1cd4005f043b0017c015c005f00530017c100c005f002f001fc0f0c007f0023001fc10ac007f02f5001fc108c007f0089001fc03f4007f0091001fc1544007f04dd001fc08d402ad002f8223800be0882002f821e800be057e002f8203800be0876002f821f800be0e56002f8219800be056e002f8032800be0462002f8116800be010e002f80e5800be012e002f806080d2a005b07350016c10f4005b043b0016c014c005b04470016c10fc005b072b0016c1104005b00690016c03cc005b00650016c0224005b04330016c108c00450025822080096087e002580108009604620025815680096043a0025816381572004300210012c08e4004b023702474008e0fa603c0800ec006c003b0725000ec110c003b0815000ec10f4003b043b000ec0144003b0053000ec004c003b0011000ec000c003b0005000ec001c003b0447000ec10fc003b072b000ec1104003b0723000ec1c84003b071f000ec103c003b073d000ec008c003b004b000ec01d4003b072f000ec01c4003b0735000ec062c003b0025000ec10e4003b001d0016c017c005b002d0017c1e2c005f01e90017c0764005f00a30017c0594005f07cd0017c0b24005f012b0017c00ac0531002d802f800b60826002d8012800b60872002d800e800b60e4a002d8221800b6102a002d821e800b6000a002d8001800b6088e002d8008800b60026002d821d800b600a6002d8028800b6087e002d839e800b60036002d838f800b60e42002d8207800b60046002d803a800b600e2002d80c5800b60e46002d8395800b60096002d8397800b60e6a002d8078800b6007e002d8213800b60816002d800a800b6000e002d8204800b6080e002d8220800b60806002d8017800b60112002d8212800b601c6002d80b2800b6005a005b802d80206055a0081815b80206010200a5816380296059200a5812680296048a00a5803d802960fd203c08040c171c010304990040c0f04010307e9003d4016e02ca005b821c8016e087a005b80c58016e084e005b82238016e0882005b83d88016e00b6008183e680206059200818095802060572008181228020603de008181d68020602060594802dc059400b7043d002dc111c00b70441002dc1ec400b705c7002dc172400b707d3002dc0eb40571002d8389800b60816002d8001800b60e2e002d8003800b60022002d800a800b60e46002d8392800b60886002d840a800b60876002d8223800b6087e002d8395800b60e42002d839e800b6087a002d8028800b60036002d838f800b6081e002d8011800b60096002d8397800b601e2002d8203800b60812002d8002800b60026002d801f800b600a6002d803a800b600e2002d839a800b6004a002d821c800b6003a002d802f800b6005e002d8044800b60eb6002d800b800b603fe002d8082800b60032002d8071800b60f12002d8087800b600aa002d802b800b60e32002d838a800b6082a002d8015800b6005a005b80198016e001e005b83bd8016e014e005b80528016e01b2005b83b98016e00ee005b83bb8016e0f1e005b80858016e02ce01fa8017c10e4005f07250017c110c005f08150017c10f4005f018b0017c111c005f043f0017c1cf4005f04410017c1c8c005f071f0017c108c005f00670017c00bc00b702b7002d4019e088e006782208019e087e0067820a8019e0056006780198019e0856006781748019e0b26006782e38019e0b66006784128019e0f9a0067814380b2200bf0025002fc10e400bf001d002fc1c8c00bf0725002fc110c00bf0815002fc10ec00bf0447002fc10fc00bf072b002fc1c8400bf073d002fc10f400bf0051002fc006c00bf0011002fc1c7c00bf040f002fc008c00bf004b002fc1cbc00bf0789002fc1cd400bf0013002fc014c00bf0075002fc01c400bf0171002fc03c400bf0067002fc00fc00bf040b002fc005400bf0003002fc001400bf0007002fc102400bf0407002fc1c5c00bf0713002fc019400bf003b002fc10cc00bf01af002fc016c00bf0089002fc1d6c00bf00e3002fc1d9400bf0017002fc01dc00bf0141002fc047c00bf01ad002fc07fc00bf078f002fc1e5400bf01ab002fc07ec00bf076f002fc1e0c00bf042f002fc05bc00bf0429008b4016e0872005b821e8016e0316005b82238016e0882005b821f8016e0846005b80178016e055a005b81588016e0782005b82c98016e0b4a005b82e38016e051a02c88017c0314005f00c30017c02fc005f04230017c10e4005f040b0017c034c005f01e10017c07740261) (ReplayFast.packedGroup 3 0x541001fc1f5c007f07ad001fc1e8c0f7d002f83c4800be0e6a002f8392800be0886002f840a800be088e002f8220800be087a002f815f800be003a002f8213800be0036002f821d800be00a2002f8029800be0816002f8009800be002a002f8008800be0006002f8002800be000e002f8204800be080e002f821f800be0e56002f8201800be005e003f8416800fe00e2003f803f800fe01f6003f8032800fe0866003f801f8012e084a004b83ad8012e0eca004b81c98012e045e004b80868012e00ee004b81568012e0442004b810e8012e0eae004b83c78012e0492004b80748012e066a004b803d8012e03ca0034801fc10cc007f0735001fc111c007f0441001fc10f4007f02bf001fc102c007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b83918012e0e3e004b80798012e01f2004b801d8012e00ca004b80d28012e034e004b803b8012e0e9e004b801f8012e0f9a004b81638012e0472004b811b8012e0592004b823d8012e051a047c801fc10f4007f0447001fc1104007f07b1001fc10fc007f0087001fc1e7c007f02ad001fc0884007f021d001fc1204007f0559001fc14dc007f) (ReplayFast.packedGroup 1 0x4b83928012e0886004b840a8012e088e004b82208012e087a004b815f8012e0036004b821d8012e00a6004b82058012e0026004b80018012e000a004b821f8012e0e56))))
def a18 : List (Nat × Nat) := [(14,0x30807803a017008803c012005), (16,0x3f014209f03e0100038018), (17,0x4001fa0fa07a037017607c), (18,0x1bb08003f017c0b804f825811c07c0200078038018), (22,0x36e12d08003f40f807503081780a004801e00a804001e00d006002e005), (23,0x10004f81f00ea06101e00a803c017008803c012005), (26,0x8003f01e80b805b82700fc07c03c0120038018), (31,0xdb83d01ac0c005c027c12c07e02000b005001e00e006002200f), (37,0x2c210007a02e013e07d039015008003c0150078038017008803c012005), (51,0x1b709604001e80dc05c02780f804001e00c005a02b014009003c00c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd02bb400be001e002f8392800be0886002f840a800be088e002f8220800be087a002f815f800be003a002f821d800be00a2002f802b800be00a6002f8205800be0006002f8002800be000e002f8203800be0f62002f821f800be0e56002f8391800be0e42002f8201800be0316002f8012800be0fa6002f80178017e0e6a005f83de8017e100e005f84078017e101a005f83978017e0392005f802f801ae058e006b811c801ae046e006b8164801ae0096006b823d801ae050e006b8015811fa00bf07d3002fc018400bf0413002fc017c00d702b90035c1e7c00d702210035c087400d707d70035c120400d7054f0035c0c54042d005f815b8017e0762005f81d68017e0462005f81168017e0086005f80968017e084a005f80df8017e0fae005f80ee8017e0fc6005f810b813a2005f07250017c110c005f08150017c111c005f04410017c101c005f00030017c102c005f001d0017c10f4005f02bf0017c0014005f018b0017c0094005f07d30017c003c005f04130017c109c005f00130017c0054005f00110017c001c005f04090017c1ec4005f04030017c00bc00bf003f002fc016c00bf02b9002fc088400bf021d002fc01ec0901005b82238016e0882005b83e98016e087a005b80c58016e057e005b82038016e0f62005b821f8016e1016005b815b8016e0762005b81188016e045a005b80968016e012e005b80068016e0126005b819f8016e0fae005b80278016e046a005b83d28016e0962005b82608016e0f5a07be8027c1204009f05370027c1504009f07a30027c1eb40f7d002f8392800be0886002f840a800be088e002f8220800be0816002f821e800be057e002f80c5800be004a002f83e9800be087e002f8015800be005e004f81638013e0472004f811b8013e0592004f823d8013e050e047e8017c1c94005f04430017c2054005f04470017c1104005f040b0017c10f4005f02bf0017c062c005f00250017c1f4c005f04130017c109c005f07b10017c100c005f002f0027c0ae4009f02210027c0874009f007b0240400be0e4a002f8221800be102a002f8223800be087e002f8015800be082a002f8205800be0882002f821e800be057e002f80c5800be004a002f821d800be00a2002f8395800be0e46002f8390800be0e3e002f815b800be075a002f8116800be084a002f80178013e038a004f80e48013e0066004f83978013e0856004f81748013e0846004f80e880222005f040b0017c111c005f04410017c10f4005f02bf0017c08b4005f04250017c08c4005f00430017c10fc005f00610017c104c005f04270017c10ec005f00570017c014c005f034b0017c06fc005f042d0017c0774005f00190017c08d4005f04b10017c1344005f02530139400660222055a8007c1c94001f04430007c2054001f04470007c1104001f043d0007c0afc001f001d0007c006c001f043b0007c0144001f00530007c102c001f00130007c0044001f00030007c0014001f00070007c10fc001f072b0007c1c8c001f07210007c1c7c001f04030007c003c0033072f000cc01340033004f000cc01b40033007d000cc0274003300f7000cc00ec00330065000cc01c400330433000cc062c003300190017c0694005f003f0017c021c005f002f002dc1e7c00b70221002dc087400b707bd002dc201c00b70481002dc153c00b70217002dc1f7400b7031503eb400fe0f9a004a8017c10f4005f018b0017c111c005f04410017c0afc005f00870017c00fc005f021d0017c157c005f03410017c0e8407a9001983928006608860019840a80066087a00198002800660006001980c5800660866001982238006608820019815f80066003a0019821d8006600aa001980298006608160019800980066002a0019800880066000e00198203800660e3e00198201800660e2e0019838980066004a001983e98006600960019800c800be084a002f83ad800be0eca002f8117800be002e002f804b800be01ca002f8006800be05a6002f80dd8037a00330443000cc205400330447000cc11040033043d000cc0afc0033018b000cc101c0033040b000cc0094003307d3000cc012c003300190017c1ef4005f080d0017c00bc00b70231002dc086400b7021d0240400be088e002f8220800be087a002f815f800be0316002f8203800be0816002f8012800be0fa6002f8025800be084e002f821d800be00aa002f8029800be0812002f804b800be001a002f8169800be0126002f8216800be005e005b81248016e043a005b81168016e018200868025c0b1c009702390025c08dc009702c90025c11ec0097028d023e400be046a002f810b800be0ab6002f808e800be08420200800cc110c00330815000cc111c00330441000cc1f4c0033043d000cc062c003302bf000cc109c003303c3000cc008c0033042b000cc0bd400330423000cc0244003300ed000cc03bc003300b9000cc023c003302c7000cc08e40033009501644003e0036000f83928003e0886000f840a8003e087a000f821d8003e00a2000f80298003e0026000f800a8003e0022000f80018003e000e000f82238003e087e000f83958003e0f12000f80178003e0f26000f80078006600e20019803f8006601f600198032800660192001980d3800660eb600768007c1c94001f04430007c2054001f043d0007c0014001f00030007c00bc001f078b0007c0cd4001f07930007c1e24001f07350007c111c001f04410007c0afc001f001d0007c006c001f043b0007c0154001f00530007c102c001f00130007c0054001f00110007c001c001f04070007c1ec4001f043f0007c1cac001f07230007c1c7c001f04030007c1c5c001f07150007c1c4c001f004b0007c0324001f04250007c1d6c001f03930007c08bc001f00170007c01dc001f079f0007c0ab4001f02b70007c0884001f021d0007c0064001f00bb0007c069c001f00d90007c036c001f00bd0007c0194001f000f002dc01a400b7006b002dc0b4c00b7003b002dc10b400b70099002dc0f4c0921) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5670036c0d0c0aed006b8405801ae075e006b81d6801ae05d2006b8035801b603ca01be8035c152400d7053f0035c14d400d705650035c1eb400d703790035c1fc400d703590035c095c04bd005f82238017e0882005f821f8017e00c2005f82098017e087a005f815f8017e0876005f802b8017e00a6005f82058017e0f62005f820a8017e0056005f80198017e0856005f81748017e00be006b811a801ae097a006b826b801ae04a6006b8153801ae04e6006b81e6801ae085a006b80de8145a00bf0447002fc110400bf043f002fc018400bf0413002fc10ec00bf043d002fc015c00bf0053002fc102c00bf07b1002fc14f400bf054d002fc094c00bf02a7002fc09cc00bf03cd002fc10b400bf) (ReplayFast.packedGroup 2 0x758267801d6097e00758255801d609ea007583d6801d606f2007583f8801d606b20075812b8097a00db04250036c111c00db04410036c10fc00db00610036c10f400db02bf0036c10ec00db00570036c014c00db04070036c01ac00db01270036c010400db000d0036c0d2c00db))))
def a19 : List (Nat × Nat) := [(7,0x40013e06101e00a803c017008803c012005), (12,0x36e10007a038018009c04d025812008e03c01200800280100078038018), (23,0x80027c0f806102000f003c017008803c012005), (31,0x4001820be05d82e013e04001600a0038018), (37,0x4001820be05e02e013e04001600a0038018), (39,0x7a03541800bc05c02c813804001600a0038018), (45,0x6dc1fa0fb07a030013e09602000b005001e00e006002200f), (47,0x6dc2fc12c08003ec1e80dc05c028413e08e03e017807803001680ac05002400e006002e00c), (53,0x2fc10007e83ec1e80dc05d82e016e09c04401f00f4076030817809004101f00b005001c), (54,0x36e17e08003ec1e80df06e02e013e09c04401f00c204802080b005602800e005c02200f), (58,0x1fc0fd07903b41d40b805b826011007e02400b0050018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19815f80066003a0019821d8006600a2001982058006600060019800280066000e00198203800660f620019821f800660e5600198391800660e4200198201800660e36001983898006600320041839a801060f6e00418397801060392004180208026601020099815c802660f3e0099810f8026604420099805380266001a0099801580266007e00998298802660a9e0099829b802660aa60099840d8026605ae0099812a8081a008304470020c11040083043f0020c0184008304130020c10f4008302bf0020c102c008304070020c0adc008302310020c08b40083009b0020c0104013300990055c08dc015702350055c0274096100418203801060816004182238010608820041821e80106057e0041811680106084a0041821f8010600c20041821d8010600ae0041802980106008200ab8015802ae069600ab801f8021a0133005f004cc14dc0133054b004cc094c04e50019801780066086a00198007800660826001983928006608860019840a80066088e0019822080066087a0019815f80066003a00198213800660816001980088006600060019800280066000e0019820480066080e001983d880066087e00198391800660e4200198201800660e36001983898006601320019804080066003200ab83cf802ae043e00ab8156802ae044200ab8053802ae001a00ab8015802ae007e00ab8027802ae0a6200ab829b802ae0ab200ab82a9802ae0fae00ab840d802ae05b600ab812a8081a014f07250053c110c014f08150053c111c014f04410053c10f4014f02bf0053c000c014f00050053c029c015704810055c017c058d00a783928029e088600a7840a8029e088e00a782208029e087a00a7815f8029e014a00a7811c80b1a014b00030052c0014014b00070052c1c94014b04430052c2054014b043d0052c100c014b071b0052c1c4c014b05310052c153c014b05370052c1564014b054b0052c206c014b02530052c081c014b02d90052c1f5c014b03190052c1e8c042d0019821380066087a0019821d8006600a20019802b80066081600198223800660882001983d880066087e00198395800660572001983da800660f9a0019824080066003200a5810b80296086200a583c58029603ce00a58210802960e5e00a580cf8065a01330447004cc11040133043f004cc018401330413004cc10f4013302bf004cc101c013307b1004cc202c013302af004cc0adc01330231004cc08b4013307eb004cc0264014b02370052c08d4014b012d0052c12c4014b009b0052c0274014b000d0052c00ac014b00930052c1304014b033f0052c1eb4014b07d70052c1e940f7d009d82688027604a60272804dc1fac0137080b004dc200c013703cf01da40266080e009982238026608820099821e80266057e0099821f80266056e00998116802660fd60099811880266055e0099840580266082600998204802660f620099804c8026e001a009b80158026e007e009b80968026e009e009b80498026e067e07d6804cc111c01330441004cc10f4013302bf004cc10fc013302b7004cc08b401330231004cc0abc0133080b004cc1ec40133005f004cc14dc01330019004cc152c01330431004cc094c01330273004cc0a9c013307f9004cc0f3c013307e504084017e0472005f81648017e08f6005f8143811fa005f07250017c110c005f08150017c111c005f04410017c10fc005f000f0017c0184005f04130017c10f4005f02bf0017c0074005f043b0017c0144005f00570017c014c005f040b0017c004c005f00110017c000c005f00050017c101c005f002f002fc01c400bf01cd002fc017c013307c3004cc1f1401330335004cc11ec013304bd004cc07c40133021d004cc0204013303ad004cc08b4013304bf004cc1094037d005f83918017e0e4a005f82218017e102a005f821d8017e088e005f821f8017e0e56005f83908017e087a005f80288017e0022005f80098017e00a6005f80178017e00e2005f803e8017e0e5e005f839a8017e039a005f80bd8017e013e005f803c8017e001e005f82098017e0882005f815f8017e003a005f82138017e00ae005f82058017e002a005f80018017e000a005f80038017e080e005f83d88017e0e3e005f82018017e0e36005f83898017e00be009980408026600fe00998047802660a8e0099822d802660ac60099829980266091e0099829e802660ae2009983e7802660f5a0099815c802660f7e0099810f802660442009983d1802661036009983eb8026604aa0099816c8081a011f04430047c2054011f00810047c111c011f04410047c10f4011f02bf0047c1ec4011f07d30047c008c011f006d0047c0ae4011f04230047c10ac011f02f50047c0884011f00910047c01ec0905007f8030801fe0826007f83d8801fe082a007f8015801fe0066007f803f8023e0856008f83e980f0a010304470040c11040103043d0040c0afc010307b10040c1f440103021d015c401fe0a66007f829e801fe0ae2007f82a6801fe04a6007f8153801fe04e6007f813e801fe085a007f83fc801fe04fe007f82b7801fe03e6007f814e801fe02d6007f82bb801fe0852007f81c3801fe04be007f83d781fc200db07d301e14017e0e46005f83928017e0886005f840a8017e0876005f82238017e087e005f83958017e0e42005f821e8017e00a2005f80088017e0026005f80298017e005e005f80388017e00fa005f83978017e0e6a005f80e68017e01f6005f803c8017e0882005f80078017e00c2005f82098017e057e005f800e8017e00ae005f82058017e002a005f80018017e000a005f80038017e080e005f83d88017e0e3e005f82018017e1016005f81578017e056e005f81188017e045a005f82128017e0fd6005f80448017e0846005f802f801b600da007f811a801fe00ea007f8229801fe097a007f8266801fe0f5a007f83df801fe044a007f83d2801fe04de007f83eb801fe0ffa007f81a080ed200eb080b003ac0ebc00eb03ad003ac0ba400eb0075003fc0794037d) (ReplayFast.packedGroup 3 0x2350020c1efc008304b10020c1eb40981002f803d8120200330221000cc1f9c0459000f80098003e002a000f80088003e0006000f80028003e000e000f83928003e0886000f840a8003e087a000f80178003e002e000f80c58003a002f0427000bc1c94002f0443000bc2054002f043d000bc10ec002f0051000bc014c002f040b000bc111c002f043f000bc1cac002f0723000bc1c84002f0717000bc1c4c002f0071000bc07b4002f007d000bc03ec002f072f000bc1e24002f078b000bc1e4c002f00c9000bc1d6c002f0017000cc01dc003300bb000cc02f4003300e9000cc10840169000f80178003e086a000f8007800660826001983928006608860019840a80066088e0019822080066087a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4182238010608820041815f80106080e0041822b801060902004182a780106010a0041810b80106001a0041818a801060aa6004183eb8010606760041811080e4a005f04470017c101c005f04410017c10f4005f02bf0017c062c005f00250017c00fc005f07b10017c016c005f00230017c0064005f002f0020c0874008302310020c089c0083) (ReplayFast.packedGroup 0 0x41821e801060316))))
def a20 : List (Nat × Nat) := [(7,0x20009f03080f003c017008803c012005), (11,0x7d030814009004101e00c004001e00c005c012005), (12,0x6e836c17c0bb04f825811c01e), (23,0x1b708003d01c00bc04f825811007c02000b005001e00e006002200f), (32,0x36e0f206a030013e09c04b025011004802000b005001e00e006002200f), (47,0x10006082f81780b8050827c13804001700a0038018), (54,0x4001fa0fa07a03b017607c), (58,0x2fc10007e83ec1e80dc05d82e016e09804401f00f4076030817809004101f00b0050018), (63,0x17e0b804b02000fa07a02f81760b805b827012c08e04401f00ec061028010407c03c01d80c005a02b014009003800c), (64,0x1b707d02a813e09d), (71,0x14c08003f41f40f407002e015409f04b02200f8050022007003000c), (77,0xfc07d83bc1be07a), (78,0x3b81800be05b82a8152098047010005c018), (82,0x3681800b804e026412c092047022808002e00e0044012005), (83,0x8003681780b804f827012c092047022808002e00e0044012005)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d801d800b60066002d8209800b600c2002d8015800b60856002d801680176008e005d824980176094e005d824b8017600da005d81298017604fa005d81d68017604e6005d8144801760952005d821680176053a04a08023c1e24008f07350023c102c008f07250023c110c008f08150023c111c008f04410023c100c008f07a10023c085c008f04210023c00bc008f05d10023c1184008f05f50023c0c64008f03210023c0c54008f05f90023c1f5c008f01f10023c1e3c008f07510023c0824008f075b003b400be0842002f8213800be00da002f8174800be075a002f8211800be01d2002f80f2800be03e2002f82e9800be064205fa8016c00ec005b04270016c1154005b05210016c14a4005b04790016c14b4005b024b0016c01fc005b02190016c0854005b03b10016c1e8c005b031503eb40096001e0025800e800960e4a0025822180096102a0025821e800960876002580288009600ae002582058009600060025800280096000e0025822380096087e0025839580096088200258391800960e420025820180096031600258012800b6104a002d80b2800b60a3e002d82db800b60932002d83d0800b6042e002d8210800b60642002d82e2800b603ba002d8016800be0e6a002f8397800be033e01968016c011c0199002583928009608860025840a80096087a00258002800960006002580c580096001e0025800e800960876002580288009600ae002582058009600260025800380096088e0025821f800960e5600258391800960e420025838f80096080600258016800960e6a002583db800960e5e0025802680096033e00258012800be005e005d809e80176058e005d816480176047e005d809b801760926005d820a801760066005d814980176025204a08012c1c8c004b07250012c110c004b08150012c10ec004b04470012c10fc004b072b0012c1c84004b043d0012c0144004b002d0012c1cd4004b072f0012c067c004b07bd0012c1edc004b00050012c000c004b018b0012c003c004b001d0012c102c004b00070012c1104004b04030012c009400bb0181002ec016c00bb02c7002ec04dc0591005b821e8016e0316005b821d8016e00a2005b802b8016e0816005b82038016e088e005b82208016e0932005b806a8016e0142005b810b8016e0b92005b80228016e001a005b82108016e0b76005b808d8016e070205be8012c1c8c004b07250012c110c004b08150012c10ec004b04470012c10fc004b072b0012c1c84004b043d0012c0144004b002d0012c1cd4004b072f0012c067c004b004d0012c1edc004b00050012c000c004b018b0012c003c004b001d0012c015c004b040b0012c004c004b00070012c101c004b071f0012c100c004b003b0012c104c004b002b0012c016c004b02c70012c0b24004b01330012c009400bb023f002ec124c00bb0287024b4016e0f7a005b839a8016e0316005b824c8016e0b0e005b82d48016e0332005b810b8016e04a6005b813e8016e0512005b82e28016e0842005b808d816fa005b07250016c110c005b08150016c10f4005b00050016c000c005b018b0016c003c005b001d0016c006c005b043b0016c0144005b00570016c102c005b00130016c0054005b00110016c001c005b04470016c10fc005b072b0016c1104005b07230016c1c84005b04030016c00b400b7002f002dc1f4400b70047002dc0b1c00b702c9002dc08fc00b70493002dc0a1c00b70137002dc125c00b7002b001b4011e0146004783c58011e0e5e004780cf804f2006f0725001bc110c006f0815001bc10f4006f043b001bc0144006f0053001bc111c006f043f001bc1cac006f0723001bc1c84006f071f001bc00ec006f004d001bc01a4006f00f3001bc1cbc006f0065001bc1e24006f0793001bc0324006f01a7001bc1d6c00ed002f8392800be0886002f840a800be087a002f8002800be0006002f80c5800be001e002f800e800be0036002f821d800be00a2002f802a800be00a6002f8009800be002a002f8008800be000e002f8223800be087e002f8395800be0882002f8391800be0e42002f838f800be0a32002f828f800be0f9a002f8163800be0592002f809b800be0526002f8146800be050e002f8293800be0a3a002f8094800be0056002f801b800be008e002f8026800be00d2002f8079800be05a6002f8397800be00ca002f80a2800be0192002f80d380502005b07250016c110c005b08150016c10f4005b00050016c000c005b018b0016c003c005b001d0016c006c005b043b0016c0144005b00550016c014c005b040b0016c004c005b00150016c0044005b00070016c111c005b043f0016c1cac005b04410016c1c8c005b07210016c1c7c005b04030016c0334005b07cd0016c0b1c005b02c90016c04cc005b01370016c0094005b023f0016c124c005b02930016c0a1c005b04a10016c125c005b002b0016c00ec005b00470016c0134005b00690016c0b4c005b072f0016c0194005b01450016c00b4005f076500a040096001e0025800e800960036002583928009608860025840a80096087a0025821d8009600a20025802a8009600a60025800980096002a002580088009600060025800280096000e0025822380096087e00258395800960e4600258390800960e3e0025828c80096052600258143800960a4e0025828e8009600560025801d80096008e002580268009600d200258169800960e5e0025803280096028a00258016800960eca01408007c0074001f04270007c1c94001f04430007c2054001f043b0007c10f4001f00550007c015c001f00530007c102c001f00130007c000c001f00050007c001c001f04070007c111c001f04410007c10fc001f04030007c0afc001f000f0012c1ccc004b07390012c0164004b073f0012c1cec004b005d0012c062c004b003f0012c0094005f002f002dc1ef400b70807002dc203c00b70041002dc087400b70231002dc08b400b70087002dc025c00b70425002dc030400b7034b002dc071c05a5) (ReplayFast.packedGroup 3 0xfb0017c001c005f00030017c0054005f00170017c20b4005f000f0017c0074005f04270017c102c005f04090017c1104005f04030017c1154005f05210017c14a4005f04790017c14b4005f051b0017c092c005f02190017c0854005f07a30017c1084005f002f002ec0c8400bb0315002ec10ac00bb0373002ec14ac00bb07d7002ec149c00bb01f1002ec1d4400bb0201002ec0d3402d9002d8391800b60e4a002d8221800b6102a002d821d800b6088e002d821f800b60e56002d8390800b6087a002d8028800b600a6002d8038800b600fa002d8397800b60e6a002d80e6800b602f6002d807d800b600f2002d800b800b6105a002d802b800b60816002d8220800b60e3e002d8201800b6082a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d8220801760fa2005d821e801760f62005d8011801760846005d8197801760446005d8048801760572005d81358166a005f07230017c1c94005f04430017c2054005f043b0017c111c005f043f0017c1cac005f07210017c10f4005f00510017c0044005f00130017c014c005f00250017c01c4005f007d0017c1cbc005f07350017c05ec005f) (ReplayFast.packedGroup 0 0x5d8215801760886005d840a80176088e))))
def a21 : List (Nat × Nat) := [(7,0x10004f818403c017008803c012005), (18,0x20006102000f003c017008803c012005), (22,0x10005f02e013c09004701840a004802080f006002d014008003c01c00c005c012005), (23,0x8002e013806101e00b003c017008803c012005), (27,0x1f40c205002400f006002d015008003c01a00c005c012005), (35,0x5802000ec05c027813a09903e01d40c2050024010404001e00c005c012005), (45,0x1b70bc040018009e04a02200f807903a018409004001600a003c01c00c005c02200f), (46,0x14c08003f41f40f407682f814a0a104f02740f805002200b003c00c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b0023c11fc008f02870023c094c04f9004583928011608860045840a80116087a0045821d8011600a60045822380116087e00458395801160e460045838f801160076004580348011601e600458032801160352004580868011600ee004583ad80822005b02bf0016c0adc005b03af0016c08c4005b07f10016c0b14005b02570016c0d6404b9001383928004e08860013840a8004e088e001382208004e087a0013815f8004e08720013821d8004e00a20013802b8004e00a6001382058004e0006001380028004e000e0013821f8004e0e56001383918004e0e420013838f8004e0806001380178004e005a001383978004e009a0013807b8004e0076001382098004e005600138009801160f3a004580088011604720045811780116042a0045821280116084202088008c1c94002304430008c2054002304470008c1104002307d30008c10f4002302bf0008c10ec002300570008c014c0023040b0008c000c002300050008c1ec40023043f0008c1c8c0023071f0008c100c002305370008c0044008b02b90022c087c008b022100524004e057e001380178004e084e0013810b8004e04320013811c8004e08ae001382a78004e0a6e001382ac8004e002200128017c0084005f045b0017c158c005f05710017c08c4005f02190017c0854005f03150017c0884005f07a303eb400b60e4a002d8221800b6102a002d8223800b60882002d821e800b6057e002d821c800b60876002d802b800b600a6002d8205800b60006002d821f800b60e46002d838f800b60806002d8016800be0472002f81ef800be0462002f8117800be0432002f810a800be0f3e002f8110800be084a002f83d1800be0842002f83f1800be0412002f83eb800be01e6002f80e8800be0ae6002f801d800be00c201be8016c1c94005b04430016c2054005b04470016c1104005b07d30016c10f4005b02bf0016c109c005b043b0016c015c005b00530016c102c005b00030016c0014005b00070016c1024005b07b10016c10fc005b07230016c1c7c005b04030016c115c005b054f0016c14dc005b05590016c0044005b00130016c085c005b07b90016c00b4005f04130017c00ac005f02b90017c087c005f02210052400b60e4a002d8221800b6102a002d8223800b60882002d83e9800b6082a002d821c800b6084e002d821e800b60876002d8029800b6087e002d8395800b60e46002d838f800b60806002d801d800b600d2002d8079800b602ea002d8032800b6005a002f81de800be0846002f8044800be01d2002f83b280432005b05370016c10e4005b042b0016c0dfc005b05570016c0454005b04290016c097c005b025b0016c094c052d001383e98004e08720013818c8004e06420013818a8004e0fae001381108004e0032001381168004e077a0013819e8004e06fe03fe8008c1564002304570008c0afc002304390008c1ec4002304330008c0adc002303b70008c0ec4002302310008c08b4002300430008c1094002301bf0008c0c5c002301c50008c10840023003b0008c085c0023002b0008c1e8c0023054b0008c1f5c002302530008c1f94054d000f800e8003e0e4a000f82218003e102a000f821d8003e087a000f802a8003e00a6000f82058003e0026000f80018003e000a000f80038003e080e000f82238003e0882000f821f8003e0806000f800780046002a00118008800b60e5a002d8399800b60e72002d802c800b60e7e002d839d800b6004a002d828f800b60b6e002d824c800b60b86002d822f800b6019a002d82e3800b60b2e002d8050800b60f42002d80cc800b6101e002d810b800b60b8a002d818a800b600b6002d83eb800b6033a002d81d8800b6064a002d8169800b6077e002d8216800b606e6002d8022800b6028a05be8012c10f4004b00150012c2094004b02c70012c04dc0591001583e1800560f8a04928008c1c8c002307250008c110c002308150008c10ec002304470008c10fc0023072b0008c1c840023043d0008c014400230011000ac004c002b0053000ac0094002b0071000ac01f4002b072f000ac1cd4002b00fb000ac027c002b0079000ac001c002b0003000ac0054005b00170016c003c005b040b0016c0014005b04410016c1ec4005b071f0016c100c005b002d0017c00a4005f02a90017c0acc005f02c10017c00cc005f002f0023c01fc008f07a10023c011c00bb07bf002ec085c00bb042b002ec108400bb005d0048c164c012307ad02d240176084e005d822180176102a005d8223801760882005d8011801760846005d8197801760122005d80748017603ca05dc8019c10540067003b0019c00cc00bb002b002ec10ac00bb006d02d9400b60e46002d8392800b60886002d840a800b60876002d8223800b6087e002d8395800b60e42002d821e800b600a2002d8008800b60026002d8029800b6004a002d8038800b600fa002d8397800b60f12002d839a800b6039a002d807d800b6013e002d8003800b60006002d800a800b6002e002d8007800b6003a002d8213800b600ae002d8002800b60812002d8203800b60882002d83d8800b60e3e002d801680176005e005d83e88017600ba0099825180266089a0099824980266092a00998253802660f5a009983df802660f4a0099803f802660866009981d880266075a009983eb802660952009983a78026603ca009980b98026601b6009980868026600ee009983ab803a200ff04a7003fc110c00ff0815003fc111c00ff0441003fc008c00ff006d003fc108c00ff032f003fc10ac00ff0091024e401760e4a005d822180176102a005d8223801760882005d83e8801760e6a005d820580176087a005d83d8801760e3e005d8201801760f42005d80ab80176008e005d83df80176042e005d802e801fe0b26007f83d68169200bb07a1002ec110c00bb0815002ec111c00bb0441002ec1f4400bb043f002ec017400ff080b003fc0adc00ff03b1003fc0ee400ff0229003fc09b400ff045d003fc166400ff0319003fc0c540fad) (ReplayFast.packedGroup 3 0x5582188015603a6005581d1801560336005583ac801560eaa0055805a80156030e017e8022c109c008b07250022c110c008b08150022c10f4008b043b0022c014c008b04470022c10fc008b072b0022c1c8c008b071f0022c00ec008b00690022c03cc008b00650022c0824008b00ed0022c1d840219001383928004e08860013840a8004e088e001382208004e087a0013815f8004e08720013821d8004e00a2001380018004e000a0013821f8004e0e56001383918004e0e420013838f8004e0026004582408011608f600458247801160916004581ef8011607da0045824880116091a0045802380116007600458026801160e5e004583c780112008f04470023c10fc008f043d0023c104c008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b810e800ae0462002b811b800ae046a002b8272800ae045a002b8212800ae0872002b8213800ae0876002b802b800ae00a6002b83d8800ae087e002b8022800ae0826002b8030800ae0056005580408015609a20055804e80156076e005581298015604fa0055821680156071a005582768015607fe005580df80156054e0055827180156062e) (ReplayFast.packedGroup 0 0x2b8392800ae0886002b840a800ae088e002b8220800ae087a002b815f800ae0816))))
def a22 : List (Nat × Nat) := [(7,0x80018403c017008803c012005), (8,0x8083f41800b8055027c13809904902380c205002000f006002e016808003c01c00b8044012005), (9,0x10107a02e013e09c04701f00c205002000f006002d010007803801a00b8044012005), (10,0x1720b704f00a003c018), (18,0x6dc2000c105e027808002c0140078038018), (21,0x8083f41e80b8054827c13a08e03e01d40c20500240100078030016808003c01a00c005c012005), (22,0x4041fa0fb07903901920c105d82e016e0a9051027c12c08e04400ec05001e), (23,0x7e02f81760b804f827013209604702200f80480200078038018), (25,0x4b02000fa07a02ec15c09e03e00f0076030016809003c00c), (35,0x6dc1820be054827013008e01680ac038018), (63,0x14c08003e81e809e04e82600f8050022007803000c)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70006c101c001b07b10006c100c001b071b0006c1c4c001b004f0006c115c001b05310006c153c001b05370006c1564001b00850006c0034008705530021c00ac008703930021c087c0087081b0021c0954008702d70103400ae0676002b819f81f5a002707250009c110c002708150009c111c002704410009c10f4002702bf0009c10e40027043b0009c0144002700570009c014c0027040b0009c000c002700050009c001c0027043f0009c1cac002707230009c1c840027071f0009c004c0057021d0015c08c40057022d0015c0084005702350015c08dc005704250015c12c40057002b0021c1cbc0087004d0021c07240087003b0021c104c008700610021c0204008701730021c0edc0085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3815f8000e0006000580028001e000e004382038010e0806004380178010e0fa6004380068010e0472004381188010e045e0043810c8010e042a004381658010e0f3e004381108010e0f46004383f18010e0fae004382a28010e051a053a8006c1c94001b04430006c2054001b04470006c1104001b043d0006c0afc001b00030006c0014001b) (ReplayFast.packedGroup 1 0x2c095c000b035f0002c0844000b002d0002c1fc4000b07e10002c0db40779000383928000e08860003840a8000e088e000382208000e087a))))
def a23 : List (Nat × Nat) := [(1,0x3d017009f04e026412c07c02000b003c01c008803c012005), (2,0x10107e83d01e40e906483041780bb05c02dc15a0a9053828813e09c04c025812a092047022010807c01d80a003c014), (6,0x3d01800bc05c027c13809602000b003c01c008803c012005), (9,0x8083d017009f04701f00c205002000f006002d010007803801a00b8044012005), (21,0x1e40df06a033c13e092)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1057 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1057 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1057 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1057 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1057 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1057 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1057 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1057 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1057 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1057 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 44, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1057 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<684) : outRef i%2≠0 → outRef i/2<1057 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he5_8 : i<512
    · by_cases he5_6 : i<384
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
    · by_cases he8_9 : i<576
      · have h := routePg8 ⟨i-512,by omega⟩
        rw [show 512+(i-512)=i by omega] at h
        exact h
      · by_cases he9_10 : i<640
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · have h := routePg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<684 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<684 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<684 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<684 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<684 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<684 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<684 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<684 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<684 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<684 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<684 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<684 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<684 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<684 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<684 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<684 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 33, newAt (1024+i.val)<684 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1057) : newAt i<684 → wantedMask (newAt i)=get4 s24 i := by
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
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg0 : ∀ i : Fin 64, outRef (0+i.val)%2=0 → outRef (0+i.val)/2<5560 ∧ wantedMask (0+i.val)=rootMask (outRef (0+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg1 : ∀ i : Fin 64, outRef (64+i.val)%2=0 → outRef (64+i.val)/2<5560 ∧ wantedMask (64+i.val)=rootMask (outRef (64+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg2 : ∀ i : Fin 64, outRef (128+i.val)%2=0 → outRef (128+i.val)/2<5560 ∧ wantedMask (128+i.val)=rootMask (outRef (128+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg3 : ∀ i : Fin 64, outRef (192+i.val)%2=0 → outRef (192+i.val)/2<5560 ∧ wantedMask (192+i.val)=rootMask (outRef (192+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg4 : ∀ i : Fin 64, outRef (256+i.val)%2=0 → outRef (256+i.val)/2<5560 ∧ wantedMask (256+i.val)=rootMask (outRef (256+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg5 : ∀ i : Fin 64, outRef (320+i.val)%2=0 → outRef (320+i.val)/2<5560 ∧ wantedMask (320+i.val)=rootMask (outRef (320+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg6 : ∀ i : Fin 64, outRef (384+i.val)%2=0 → outRef (384+i.val)/2<5560 ∧ wantedMask (384+i.val)=rootMask (outRef (384+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg7 : ∀ i : Fin 64, outRef (448+i.val)%2=0 → outRef (448+i.val)/2<5560 ∧ wantedMask (448+i.val)=rootMask (outRef (448+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg8 : ∀ i : Fin 64, outRef (512+i.val)%2=0 → outRef (512+i.val)/2<5560 ∧ wantedMask (512+i.val)=rootMask (outRef (512+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg9 : ∀ i : Fin 64, outRef (576+i.val)%2=0 → outRef (576+i.val)/2<5560 ∧ wantedMask (576+i.val)=rootMask (outRef (576+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg10 : ∀ i : Fin 44, outRef (640+i.val)%2=0 → outRef (640+i.val)/2<5560 ∧ wantedMask (640+i.val)=rootMask (outRef (640+i.val)/2) := by
  unfold rootMask wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.c6RootBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldEq (i : Nat) (hi : i<684) : outRef i%2=0 → outRef i/2<5560 ∧ wantedMask i=rootMask (outRef i/2) := by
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
  · by_cases he5_8 : i<512
    · by_cases he5_6 : i<384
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
    · by_cases he8_9 : i<576
      · have h := oldPg8 ⟨i-512,by omega⟩
        rw [show 512+(i-512)=i by omega] at h
        exact h
      · by_cases he9_10 : i<640
        · have h := oldPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · have h := oldPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2_H1_R2.H2 := by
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
