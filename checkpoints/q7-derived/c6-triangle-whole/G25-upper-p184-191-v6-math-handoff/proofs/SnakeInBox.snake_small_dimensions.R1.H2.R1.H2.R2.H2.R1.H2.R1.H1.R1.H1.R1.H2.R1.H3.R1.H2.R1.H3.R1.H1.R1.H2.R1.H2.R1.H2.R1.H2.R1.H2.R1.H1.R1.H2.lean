import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x113da08681da0668143100c3da036841a0aaaf6ab3aaa6a9caa2ea7ea9baa5c3db8f6f3dc558b5c95578624d57e5c7cf1251dcef45a54f025196a5a45388b121708782212a5916eaa584b9c393a95d1760872a5616c45aba954cc50e0aa5429f059d1648591111043010bc3450bd82f1 else (if page < 2 then 0xabfaafcabd6ae6ab4aa63abeaafbabd2ad1a9896bb73c2af3aba2ad0aa0aa615241b965291b8f5299b914ecd3c26bb93bf4aad2ba6a42acfaab2a8faa06a603ca8f276dfdb7d3838e1c3834e1a6a188ee23708db6b688e323808d7236aa5f162c58717205c76e085c66dbdb666d95a0b else 0x67899d567919d667a59d767859e3679658d9dae59d9dca58b9fca5949da25a39dd6803a18a59c9dc67f1a18d782a01162958ce6b89d926a39a8a7199a0e6eb9bca1279bb209c800a657800664b917e57590de4d784464608f163ca8f1a2278251966659d97265a1973abdaaebab4ea93)) else (if page < 4 then 0x5cbd5c552c52fd4af11884488f453878ce02a3ca06172c4550c5422b06568f6a3de8fda3e28fca81e8fea82a900a832a3ca90aa00a90687da226888a22e9eea8baa40a06a81da75aa249e2a95da8825fb96c699b92be4aca53697ca64a212a472964802692d6875a1c68a1a2768959d8 else (if page < 5 then 0x699da666995a5c6935a4a68f97595d597545d4174e5d3173e58094214d6d3554cbd2194264ea73a80e853a04e6c3964e562d84b5f2c986d91b486d11b286c51ae469119e466c1911946a41d9f776d1db07691d897615d67753dd1f743dcfd7361c667145c347085c036f49aef6a498d0 else 0x9cb6858922e6c491ca847922a6c39f9647e9aee7e49f4e7cf9f326237f3dfbf7d99f137c51d5f4bedaa74be9d0373b918473ad0b342c8cde7101a0f6838e055c8cc504a6965f27e572e27f911a446510d424907727d49ef083c1ddacf1d2b720dc7a71e5c786c1db056c11afe6bf5a6c))) else (if page < 9 then (if page < 7 then 0x7279b5e2dc9ce77315cc470e5bf06b49cff01b1a7475d9d82a345b475e25daf767eb3bacd6b2eacb6b2aaca6b28ac9eb26ac96b24ac8eb21204247ba09247aa62e95a3e2e9498dfd00ca3b1a7aa8fa660a88662ea4a2927a49a4e7a7a63e1a73e39ea492923a48a9bda6e5efaa29a859 else (if page < 8 then 0x9cc288097a29a688e68d28162250711e4c8a27e8c9a29174a93be4f1873a02b89128c3a316256a5be16ea085f808ee1bd102a2b395ad96d352686876d063984eb57512cad1d19b4dae9acca39c7c09c8a7e6c03975c9391526d81a6e293bbacc0f2f4d0cfa895a164f50bd3664891786 else 0x4899b605e2165150c5a766f7d1b371b68846f5dbe150416ee7e0a49344f93790f7c1525be1861a47e746a1b1714a1da484880a8f07b027dd82e9e72a6de8821db4dce551d80b5c04174553500507c83750f621cd620181d14fd706109987761e44d413c4537558556308dc3ae263c3d6)) else (if page < 11 then (if page < 10 then 0x3cdab3342f8989739517e45f46dd4c69c9c0b708a01e388a63cd51921e351b66965a5a4651b892619f57876530446fd0bfacddaeb02ac3c772c5a414fa403c6e380a911bd0bd2621d58ace87032161f7120e08196f603ad92a5b786dd024431a44f2a0d83617e19cdb6f893de6b4d368 else 0x162636c066a9c537150dc549164a3f918b344a518a61b94f772e5b8872dc4af5598f8610243a8116c8761df04d91f78850165c7391e7d62f1bd96f5385df543cc4c769cbdd9c74e86d418d86002b61d34a6210c102093c30e903a712d8c41127a5cda2e17811a9c74a6dd5d4472c854d) else (if page < 12 then 0xa04dd37629d8a56b246de3ac4ea24858b742db1c903ad507441d4e1f770a5a78141d149b0a5c47568406a0f44894a289b070409523c944ef120580c12fd70323b29c73dae93c4f7e5cb7020a367365b7023aea1e2290250066164062c1774a19df8462c98af817524911b43f1701a381 else 0x3ac0ad92d8a444508d35778a5e2a9fea8ab784492c78b1dba8ef9947615d86d6a44fc4a3115389b38258095c54ba6e28786d8912327da661a0cc52c43d9479211d6f11eda8f9751819247e5cae93341af123e81651304e336f87a3025162da8708b86920f805230950253c5231402367)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x3ae0dc68fac3fd0fe16e90ec47ada2f68bc0d883fc1da5b8658849b34a9672c9b1e8b42e556a21241e0a382517f677194895826a498481fc5df53bca0719dd1cadd7ea3c9d2c5d49d2d5cfceae3aa1c7e720890113b882b0fc262a7461dd2679cbad3f6648da711e8950cc0b33e41c8b else (if page < 15 then 0x4a198a454ac27266ed9db0aba1d758197281b01af13c548ea5899c0e561d58606d48304a1dd45750cf8e7011ee51269b5c06511c0548a8ad75edb72451a179738ab3171c1ac4a8445d13dec0814e61e710ea80f9694c0512ec44ae2fd40be4034f96403c4db3d74f5227147103d78f87 else 0x7b59ed5a2cdb15a019b0f02b27499a4a86da2c9b35785e431a2c0eba66f9b2c7865e137b35ee87b727739d39883a5fe4ae91000347852a259f2e9b59242788a6566957546a0fa65a5b4a68a9c99e0a5ada6c6a0ea04ab3d65b28b51e707e941fc82941f9644384880e5ca58114b24814)) else (if page < 18 then (if page < 17 then 0x337c4010f48f736c2e7353ae5b4867099b1a1e59b6a3699bc3db0498547188d992441f54794b33c595b05675f6d6c35f016d6d5a0569a8693cc9cf4ac7cdf1ac7931938112b45c0045a1161964a371516882db4e53be7d73d296f002c86db560139920cdace72f5ead7ada85d463dea9 else 0x57f4240189a6b293116575621d1e765d7854c1930201d176fa07d75a591d19f23a162e2fc51a03ce67ee3c905180b784c008b19da024414b208058816299ab5de5ee6a3bc7686d148882af86dc7661c919fa81975fe94c99c0a8db3e244ac735db797ad4f2d0f2a86071f5b5655b9b61) else (if page < 19 then 0x6bd9b02590972763156ec21d04a93971dac3b948c92b4d7692385f83813989b9ff18a676527698131d90a1799cd623e76657c13031e1176a5d89575397849d1b8d9c61e19b1883100c6121470f1c944845411c057195d196cf27a56ab489593a18aa6021aaf6ac4c3c601d4f46ac0459 else 0x11edd3f74e5d3b3f598ac65f458da6d150d891847c02e05960b804b01375d71929e49f74cdc9a539127d121c8044e3cf9910799653711b5869ec0c9a1998ab91fd8bd53c9b5914848416d3e8df6c5d5696286206763d8bc764cf8f2dc1b4023d88f51f4dd6f7abe85a3e44fde99a9264))) else (if page < 23 then (if page < 21 then 0x3c8d997542a5a112f23e51398f439fc0f2c49dc0673db4ed6154d4937b28bac9fd14db40ea76e5541ede4db245c01f15485319b83239a5857834e085acdc983a45a54065997a72183211ee84d895e69430c7080b5484fe25cac81fa28d0101b094d60c586ee973cde320286e067b847e else (if page < 22 then 0x750114b53d99d136e94f0144e4bd040cfc337e52885419ee93b24da237a95555860dae141150b4e2d556552d4fe75b42d53e6d51d4914f9d6529552a2c54b49f8cfe1546d4b254694c46e5186304415517aae5ce5340fa162a285b01b8f9a961df756230b2d4cc9a427b9cdfa31c4bd2 else 0x3a8553575e44bb123a48014f47b81e6a76f5839d8c6acc89a1f247c1912d7fd1f586d37b09d7d233019b0e8d9cf9fbe45691565679fcd95c60827f976a9b5175e9d7892f9f897fd4112536410101fe563669e5958788fee3fb4dd701a40f72e5908f3684de803b850103b0f2e9fd5d57)) else (if page < 25 then (if page < 24 then 0x37d0dcf5408ffc37dde7e6ce9da966a951266f4b758931e8c89099b41eadedf226e23f7b8e46666224ec02aa59166fe44c58f848d913659b7a4e59a37f47951bd07b2374c14d1259b421ea0b71239c7c51e9479836e0799371c8e97a2e43d91a084b22f257d1e0ceb3540c7d01f487d5 else 0x1681f03164c7bb168669f1e2c7bc1dede91002c1a11ca04941e4c78a1bdd6391dfc7bf693c0a77b880807bada5711e5a501df9ec81ecc8e51ef47881ea4dff66a19a69629a565510056696280c5c654c362b6175ac82b227509a2311859c81c6c7c01bcc31d09d15007d40dc8368d4dd) else (if page < 26 then 0x53e4e0a51194414f247cb1f5c87f1f3d4bd1eb959223ed3c81f613ca4f193cb1f287be1244727122848c120c787000407313e40ef6d114fb01c850d37094cf1a9499837e178411807c462887a41f1c48b1e3d7211e447a61c547901f307c603144971f35e8f1c8c6df1e514df020c076 else 0x2b401f0deb91ed47856ad1b166cd8dfb1edc7b01df44931ee47171f087dc4e547b11ed07af125449253e07f0)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1afaac3ab0dae81bc889287214e8ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0c07b56cc50320d547eab0c1af1e0aac357547846a7c54c1d9076b56b077c2186ac3ab0eac3028c7839f6c77b36e4da8000475615259369f8d0071e787721df478a36e9e4e36d8789000077f else (if page < 2 then 0xab0eac3ab0eac3ab0eac35bcaac3ab0eac3ab0eac31e36ac31e015d31e22ac3ab0e7dcab0eac360e2ac3ab0e14fab0d8ddab0c47b36aaac31e1c47d2d3eac31e32ac39f744a0ab0eac3ab0de611346ac3ab0eac35432ac3ab0eac3ab0eac3ab0c0b78f25495ab0c89cab0eac3ab0e3c6 else 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0d6b8ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0d5dd)) else (if page < 4 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else (if page < 5 then 0xab0eac3ab0e777ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0d6dcab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0d57bab0eac3ab0eac3ab0eac3ab0eac3ab0eac3))) else (if page < 9 then (if page < 7 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else (if page < 8 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3)) else (if page < 11 then (if page < 10 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3) else (if page < 12 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else (if page < 15 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3)) else (if page < 18 then (if page < 17 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3) else (if page < 19 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3))) else (if page < 23 then (if page < 21 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else (if page < 22 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3)) else (if page < 25 then (if page < 24 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3) else (if page < 26 then 0xab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3 else 0x2ac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3ab0eac3)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x51026811401bb40a204d022dd028813408bb409a04b022dd026812c08ba4092045004d90248114013a40b2049022e281940aa045c502a813408b4109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203c01c00c00418208102080c70410204101ce08104072031c1040810407f8204101f80c70408203f01cff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017cdc2233605b01d807c03801b80c804dc4082031008c101880a40230406202d008c101880bc0232f088ef01f80bc01f2d088eb01780b4057780b405600b948447380dc05e027dc05e027003c7c2237c07e01f007fe01f00d803e3a111b601f00e806fe01d00d802e32111ae03700f805e780bc02200f9e01f008803ef00f804401f3405a01d006cd00e804401b6807402200de804401a00b92029008802648064022009,0xaef0ac10a930a650a370a0909db09ad097f09500921090b08f508df08c908b3089d08870871080d07a90745071606e706b80689065a062b05fd05cf05a10573054505170501049d046f0441041303e503cf03a1038b035d0330031a02ec02bf02a9027b024e0238020a01de01c8019a016c013e011100e300b50088005c002e0000) else (if page < 2 then (0x17d0bcdf42e37d0b0df429b7d0a0df42237b0b6de42e3790b0de428379088ff03c81dc06ffc0f2077033dc42c3710a7dc42837108edc4223c40de04f017ff03881bc09fc40de067017f1037819c09fc40de06b017f103781ac09fc40da04d016fd03881b405bf40e206d026f103681ac05bc40d2049014f903881a4053e40e2069024d8428361096d8423f6108ed84223fc0be04f00fdf02b813c03ffc0c205f027e102f816c09ff40ba04d00efd030817403b840ba04d00ee102e816c03be40c2059024f10308144023c40a204d008e10288134023c40c2051026f1028813c023840a204f008d102781240234409e04d008d3c2234e06701b80bc050027812801d4e06701b80bc050027811801d9e06f027803f3c0be04f007e781bc0be04fde05f027803f3c0de051027e7817c0a204fde05f028813f6817409a045,0x9e109cb09b5099f09890973095d09470931091b090508ef08c10893087d08670851083b082507f707c9079b076d073f071106e306b506870659062b05fd05cf05b905a3058d057705610533050504d704a9047b044d041f03f103c3039503670339030b02dd02af02810253023d01d901750146011700e800ba008b005c002e0000) else (0x808304162041c105882840830106082e4083820b90508106020c105f81070417e0a1020e082fc162041c105f82e4083820bf05e8107fc17e0af04fff82fc16e0afff05f82ec13ffe0bf05d82befc1760af04fff82fc1760b7bf05d82dc13f7e0bb05b82bffc1820bf04fff830417e0afff06082fc16ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ffe0fb05f82efe817c0bc05d82c815403aff07b82fc16f7c0b805b82c814c09601b7b02f81700b7059025806de20c105882a7c41820b1057f882c415e0a9c105882bc153820b105782b6c415e0ad054d882bc15a0abeb05d82bc157760ad055822eec15e0ad055f482a414e089e7057829c10fce0b7057829edc15e0a7043db82bc1520a7e10608284133c20c1050827f8414209f04ced82ec13e09bbb04f826c117c20d905082668413e09904beb82dc132097b704f826412f9e0af04f823f24152099044c081c40c20418103c8184083020790388106040fa061020c081f40e2041bf8586fe14fbf8506fe11f,0xbd40ba40b750b450b160ae60ab70a880a590a2a09fb09cc099d096e093f091008e108b208830854082507f607c707980769073a06e406b5065f060905da05ab057c054d051e04ef04c0049104620433040403d503a603770348031902ea02bb028c025d022e01ff01d001a101720143011400e500b6008700580042002c00160000))) else (if page < 4 then (0xb901cd880c6bc05f5602ba9014d3809e9404b3e01f9d00ecd806e5c02f2a0158f007c68036240130e00785002c041f20e1060c041fa0e1060c041fa0f9060c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9070c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cff83ec1ee0df8083fc1f60f7ff07d836c177fe0fb07582eff41f60eb05dff83f41f60bbff07e83ec1b7fe0fd07d83ae020ff07c83dffc1ee0e705bff83e41ee0b7ff07c83dc1affe0f907b839ffc1de0eb057fc83c41d20c9f907883a41cfc20dd06c8287fc1be0cf04fff83841be0cff90708364133c20d906b8267c41c20d1064f883841a20cdf1070834419fdc0de068033c1940c604776837419a0c5eb06d833c197ae0cf063821f9c19e0c9063f2831410a045d5062821408bca0d506281175419a0c5022ea832418a045808304142041,0xa3c0a270a1209fd09e809d309be09a90994097f096a09550940092b0916090108ec08d708a708770847081707e707b707870757072706f706c7069706680638060905da05ab057c054d051e04ee04bf049004610432040303d403a503760347031802e902ba028b025c022d01d701a80179014a011b00ec00bd008e005f00300000) else (if page < 5 then (0x1fc0e006401f80c0048fc07003200f80600247c03801900780300123c019c0c80380138091fc0cc06401f8098048f806603200f004c02467033019004e0260123f81f00ba03f01e0075fc0f005d01f80e003af807802e80f007001d7f038017407e03000ebe01c00ba03c0180075e00e005d01c00c003acc06402e809804801d78033016c07002600dbf81e00ae03f01c005dfc0f005601f80e002cfe07002b00fc0600167802e815807001d00b3f81e00a803f01c0051e00ba03800e8047fc0f004f01f80e001efe07002780fc06000f78032013c070024007b3019009e026012003d900ba04f012007401efc05702780f802e00f7802b813c070017007bf81e009803f01c0031f00f004c01e00e0018f005d02600e003a00c7f03e012007e03c0043f81e009003f01c0021f80f004801f00e0010fe07002400fc0600087803801200700300043f019809003e0130021fc0ba04801f8074010fe05702400fc02e0087f02b012007e0160043c012007001180433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfc40e3de06fed036f481a7940cbbe05fdd02eec81675c0afaa055d1028e68137240937e03f,0xdb10d680d1f0cd60c8d0c440bfb0bb20b690b200ad70a8e0a4509fc09b3096a092108d8088f084607fd07c10778072f06e6069d0654060b05c20579053004e7049e0455040c03c3037a033102e8029f0256021a01d101bb01a5018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x5e82ec15b820bd05dfc82e4133f20b9054dc82a4133f20c105ce082e4133820b9054fc82e416f720b704cdc82dc153820b905bfa82cee4167760b7059d682a414b2e08f043d3822410f8a0a5042e2822410b16085fa07903aef03580af781ac097b40d602bf606d035f7037819f4819c04fdc0d2067d6023ce023f605b00dfb02f816ee815408b640aa0458203d00ef902080e6080e4033040720298203901bca015ea039e402bc80973012da029012e60239c0475403a015e806402b1c02e007b003f40396ff03e01e007e03c01c3f01f00e003e01e00c1fc0f007001f80e0060fc07803800f80700307c03c01c00780380183f01f00ce03e01e009df80f006701f00e004ef807803380f00700277e038019c07c030013be01c00ce03c018009dfc0f006401f80e0048,0x94f092d090b08e908c708a508830861083f081d07fb07d907b707a2078d076b07490727070506e306c106ac068b066a06490628060705e605c505a40590057c055b053a051904f804d704b60495047404530440042c0419040603f303d303c003ad038c036d034c033b032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0xe046ed0700183581a1c19c04eb5057f04c0063961c5c1cc066e5870307201938b1bb41c8064e046d906d016b6c1abc1a8054d606870660133a01c5c1d406aaa808a0420028009a20cba0c802476907e03e00f8078ed60f803c71419c0c0e2830009dc401d76b07f01fbb583f00f9cf8e2fc08db7ac0d13ab8d0fa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b53698aff4004001c408203e01e00e00400118003841820be05e02c01330007c83941b00c505c7883841820be05e02c0133c507283378a0e5064d0018008002080f8060020e28334193e80c105d82dc148094b002000c205e02e0140041c20de06e03601a00c1e28134093fa0f907afb839c14fee0e9073f2831414bea0e5062f6839418bd20e5062fd836c137f60dd06dfb835c12fee0d906bea831412bea0d5062ee835418bb20d5062ed83575c1abc80d4066032018a084fd06082f7f417a0bb,0xa900a5e0a2c09fa09c8099609640932090008ce089c085d082b07ec07c707a40781076b07460721070906f106d906c106a9069106790661064906310619060105e90578052104d70481045e043b03e403c10378032102d802b502930271024f022d020b01e901c701a501830161013f011d00fb00d900b700a2008d004400220000) else (if page < 8 then (0x2000fd07a03ac1760ad8003f41e80ec06e02ee000e106f03701a00a08003841bc0dc06c0343801800a104e02601210107e03e01e00e00607402e01600a90530223c01800b105602a01217c04001f40f406c02e7d03781b80db065026bf41f40f407603701790007f83e81ec0ee05f4001fa0fa07a03b01797a03f01ec0d405a01d7003741b40d40660273f01c00dd06a0330139bc0be04f826812c08ed805c026412c09404470030014209e04e0242000ff07b03b81bc0be8003fc1f40ee06f02fbc01a20ce0660320121f80f007683a81c80ccec05e02b41540a40464001f20e806a8314171c506482178a0ff07382f81700b7059025b8a0f00700354120051aa801f008803c009d00e077804001e40e807103380df8a0b701bf4037681c40de064017db024006c010e282c414204ee283e817c0bb0550257ab1c0c0e206d033011405bc00cc06402e80c003acc06402e813003a00c7141980c805702a005c0288003c41dc0ec06802a78a065026f02358f203301900c504af883901a80d10678314109c507e03801980c803e01835813c09804b821aaa002800c004ed610106081f00f17004001c40dc04f02680c005bd58e06071037819005f7c04001f40e806c02e00f3ab1c0c0e206f032013fab1c0c1c8071036819805bbb0d5fbb0d8605f027807ed807003681a80c804c01650018008003f810407803701070037c1b40d6067027b1b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403a,0x112210d8108e10440ffa0fb10f670f1e0ed50e8b0e420df90daf0d650d1b0cd20c890c400bf70bae0b640b1a0ad10a880a3f09f509d2096e092408e508cd08760853080707d807a8075e070506bc0673061c05d205af0597055b050504ae047204400401039d035102fa02ae0255023d01fe01a7014300fa00c80096006400320000) else (0x5f805400a357033809d97017403ac680b601b63405700bb430320091ac41ac0d402b0152fd02b015002c01471607203800c8060ff07e83e41b80bbe046af02d01580a9c08d5e0d702d015358033815c04e0175e010007903b015408a038e2833410b0007083781a00c906082665c04f01f00c005e02a0135c0100071027813405e02d8e017007801f00e80640191c01e008003a01a0088016f008003c81d80e804901c5f80fe076038818409e03eff07883841aa0cf062c001e20ee074034015b0007e83e81aa0c505dde010007903981a00710007e83e81f20cd05dc001fe0f906a82dc133dc0be05782a815208efd07c83a01b00c1e405602a014a084f807b83981ac0b6da04f027013608ad404e026012a084fc07c03d41c80d48003fc1fa0f406e02ee3c07f02780f804001f00d0046c008003881840bc04d0100076e00cf04001c40d805f02780c2f808003e81e80aa04501e5e010007903a017c0ae0388e01f40c2045010007400b7004001c40d806802780c2c008003081700ae05001046006e02000c80500220078e017007802000e80500171c03e818404001d00a0033fc19e0be04f826812c08ebf02000fe07a03b01b807d7c04001f40f407402e00f25c06e01f00c005e0260075e010007903a01a00b0038a601b00b805002681280197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d2e03700c005e02a013003ae008003881b80d00500185c010007103701b00a00308800c004001100700300111002800c004001100700323005801c008003201600a4700b803c010007402800c,0x12cf12aa12851260123b121611f111b21173113410f810b9107a103b0fe40fc10f6a0f130ebc0e650e0e0db70d600d170ccd0c830c390bef0ba50b5c0b200ae40aa80a6c0a3009f409aa094608e2087e082707d00779072206cb0674061d05c60570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 11 then (if page < 10 then (0x35881fc0be05400ff57358eb1011eb1009f5638181f40e206d03363405702a006e027c6c5d105702a006e027afc09000863406082c405c02cd620e00305540148044014009b802000e206e03381240600118003e81c40dc04d018008003a011b802000fe071036013c060011e046af03f817c0a801fc680cd05d80b8058028aa8110027812406002000e8046fd17441d80bb05780b0051ac0cba1c50260123570714098048c680ec05d80b8058028ed46af03881bc0c804faa8013f406282f01700b204c8217781760b704f826813208ecb80ec05480e805c02ccb80f905f025807403601700a3a01bb4047cf8ddbd58e0607d036819809b55009e0110078012aa04400a004f02280c004001100676a35781a80cc064cc06401a80cc06402601232e03c41dc0be056823807402eaa8110027813408a030010004400c004e806ed03f81bc0c804faa802f008803c00910027812406002000c804401dda8d5e023e046af009f0235781cfb51c0e3c05e02780f804001f00b00465006702480dc060029008f603141780ad05502165006802480c0052026008d8010006102f015c092020008eb102d01580a90006102f01700a0030010004401c00c8003e41c20de06e0340133c08d5e07f02f815009fc08d5e06102f815009f1002780c00400110060023811abc0f205a02c80663c07f03080f804001f00d003bf41f20f607083601711c01e008003a01a00a0044017ab838a085d5c1c5032eb106b81680a98d816c0ae01b00bb4483300997e015802c,0x11761137111f110710ef10a3106410180ff30fb40f8f0f500eec0e7c0e180dcc0d800d1a0cc10c820c500c040bb80ba00b4a0af40aa80a420a1d0a0509b9097a090708c80872080c078c07400701069d06780653062e061605b2055b051204bb0457042503a80351030502b90262021601b20169010500e000bb0089004a00250000) else (0x358853819c06e03201780a8050027812401dae0c905c02dc14009904a6ae0e2801758197438a0d5d6216004001840a804f024811404001d9401bc0ce03801800a40497004001c40ca05002280c3e41ce0be05b82c8152036b002000c205502801140418d016c0ae02080fe5006502280e006002901363405b02b8150027e806af0bf02000fe07d03701900bc05401f7d03a01c40dc05c0280134082030ed46af03f81c40de064d5e0fe03881bc0c804feac70307303900cc064a082000e206e0248114060020008803bab1c0c2e00e403e81e40e206e02800c3000fe07103381780a004101f00c00410007103701b00a003c01800b404800c9203c01800b4054024010004401c00cfa05002680c004001d00a004401d7c09602000fa06102680c005a011fe079036017008202d00f80740237007c03c01b807c03a01a00c803a2004f02480c005202000f80465c06e02780f806e02f0148046aa044009e045018008002200f88013c09203000f80640232c03600c005a02400e8047e41760b705782a412c0368e01f409a02000e80500237803e81e40e205802480e2f808003e81b00aa01df405e02c8152099042f0235781840be05400fc700fa0550100074035fe0eb06783341760ade7e0fe07e01f80f9cfc1fc0f003f01c3a083c01200700085d204f024003c010ba4098048006002174813c09800f00639f83f01e007c0387e83e81e20e1066f03011eb12aa04781a805e02a00f804001f00e8038009d58e5a17c07f83ec17608003e81d005b400780300100074034014008803801910038818406001f00880380192e037010407c02f015004401df40f2071037014009203000cc4009e04901800a40400110074001c20de06c033418a0a0ff07c83d81dc0e106782fb6c17c0bc05d82c815403afe07e024010207102080422004f02480c005e02000c80475881840be054027eb107801c35881a80cc0649701c40dc03e01b80bc05200e,0x163615a91553152e14fc147c142513ce1378132112e2128b124c11bf1150110410b8106c0fee0f6e0ef10e740df80d890d180ca90c3a0bd60b720b0c0ab50a5e0a0809b1095a091008c7087b083107e807a9076a072b06ec06ad066e062f05f305db054104c1044503e1037d031b02b70260020a01b4015e00fa00bb009600640000)) else (if page < 12 then (0x2000ff07c83d01b00b7d6210106081f80e18d016c09e02080ff1a02b813c04101fd5507803300e004cba009000855507f02780fc01eaaa0e004f018003d5541c00a803000a2e802600315541fc09803f0062aa83f81c007e0305d004f007ae8169c045748b52022ba45a704f008803d7609f04d8218109c20d5060827fe01e00e406402e01600a905202235787141f00cc06401fc0f0071037c001f20f407883601700a9ff07083781aa0c10506b1039c001c40dc05002680f006002d0120032000fd07c83d81b00b888013c09a030010007402200eb802000f207103701400600298003081780b805001e008003a01a00a6ec0e281680ad1e02f00f804001f009f02357817c0a804f00fc780c204f01f008003e01a0077d027813406002d010007402200ebe02000fa06502e01140791e01f008003e0130075e010007d03c81a00ae038d5c1c5028813c023ab838a0d5a0030008203e01e00dc060020d6065d0e283301918d01820bf01b00ba000e106f03701920c50506ae0e281566c0b603b00f806e02600b6b032e87140cbac0cba1c5038814409fac0cba1c5028813c023ab838a0e5eac7030b8039010007903881b809a030008c400a003000e804401c008d6065d0e28017fc1ae0be05c02dc16409901b6a82d815c04101ffd02f81760aa04d00ebfc1fa0f406e0304177ac0cba1c5042e362fc82d815c04101fdd02d815c04101ff402e01600ad054822258051026811407803001680a62007102800a4040019008803a3805c010007403400cd6065d0e28157d01780b705902b4152094,0x120a11c011811142110310c4109f106010210fe20fbd0f7e0f3f0f1a0ef50ed00e910e550e260db60d430cec0ca30c8b0c0e0bc40b600afc0a7f0a4d0a0309b7095308e4088d084307ec07ad0788072406e506a6064f062a05d305a10555050904e40457040003ce036b032f02e6029d026b021f01e3019a013600d2008800560000) else (0x55507e02780f801eba00c10508078031748aaa0f004c01c0031c20d8067831417c0bb05c027c1338d8aaa0f005701c005d5541c00ac03000b2bc13e08f04267827c11e0848003fc1c80d406782f816ffe0f907703901bc0d406082fbb817c0af05682a411c084afc5550096782bc11e0848a0430213fc1ce0de06c035c18c096bc01f40f207102c0124083ac42fc0e406a02000fe079032015009e03ed6217e06a02000fe07903701900bc05401f76b07e83d81820710348126000fa07a03a01840bc05c0248114078020ff07d03e41dc0de05f5c0100071035813c09a0308003e41e80e106482a70010005002080f80600200088038011800800280104078038018008002200e0044b80ce04f01f00c005e0290076c20e28353fc1f20f6077038419e0bbe283fc1f204ebf45d105602a004b74813c09c04c007802bdc0e605f02d81600af05502a2000ff07c83d01be0d705c4b807c030017808c01d8d8ba212805b02a00d003001780932e02cc08203f017cb00e204d01e00b4052011bc02000f20760328114071ac0cba5540e2830010004101c00c003a011fd07c83d81d00c1e060f003871409a005aaa1c50540130090028e0607203501980c9960ba04e026eaa011403a011006801a2004902080b403a0110074001fe0fa077037816f7004001e40e204f02480c005f1e02f00dc05e02000f806401df40f2071030812407002000ecb008202d01500a403a011eac7032aa04b80dc06401f00dc06002f0070013d817c0b7053025806dac0cba1c5072dfa05602a0082031008f141e00e503801300918008003081540a004502080f8060020eac703037819009e02fc0040013c08203e01e00e004001f009e0013c08203e01e00e006002000f804f0008203e01e00e006002f011808001dac423c05602a013c07c02000f807401db00c105b827c132094,0x152f14f014b1146513f513a9136a133b130c12b5125211fc11d711a81186113010d9104c0fbf0f660edc0e930e3c0df20d750ceb0c870c620c0c0bdc0b9d0b510aee0a970a4d09da099b094408ed0860082407ff07dc07900751072206d6067f063505d1056d050b04b4041a03d1039f03530309028c024001c3014600c900490000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0xba010007f83e41dc0e406a02f803d7c08e02000fa051026811404001df807083781b60d00668320182098be047010007d036013404001d0064001840aa05002280f004001d0066b10a081f40f206102a8104071f00f004001f00e804c01c00cfa071026810407c02d00e8046000ff07e83b81c80de06a02fa000ff07c83b81c80de06a02fa800f006001f00e805002200bfa071030817809a02000e80322204101680a803a01a008f141fc0f007001bc0c004fbe05b82c815209904380da3807d030808003a01a00a5c00f20710370140082029e283fc1d60be05d82c815bfe0f9078839019a0c1054c001fe0fd072035019e0be8e018409a02d01000740337804001fc0f205802a80de2005002080b403a0110076f02ec16e0a004f82381097c03e81d00e204d0208076f007d03c81c40ce038013ed830417c0bb05902a80837c03e81d00e205c0268106000fe070835418a0a004f7141ec0bb05c02dc15e0a9ec05d82c015e0ad0524a00d002f014804400ffe0db05d82a813e03ad5e0fc03881b40cc02dff07e83ec1f20f105bfd03041760b705501063807d0268074032011e7e0fe07c01f80f1fa0f907583701835541f00f003c01c3301900ba03280eb9f83e01e00780386a82e809804801d74107c02780f001eaaa0f004f01c003d5541e00e003801835783800e60608083e41e20118f017806e02000f806801d2803c81240600290120046000c205e02e014004001d00d00339018a0c105882bc14b97438a0fe0660320108071037f203301900c505c02801320880427f83f41f20cd06082f80838007f03881b80a0049022810406001d00ce5f0e28240082020fd07d83e41b20bb04cf6a2aa87141abbc0cf05f02ec14009f04c82131a15f826c12e09402d815c0a804201b809e04501f00e006e030017f802b812007000f803c009f80f9078030408203001055507e03800f8060,0x1598152514b4144413d3136312fd129c123a11d61172111010ae105710000faa0f530efc0ea50e4f0df80da10d4a0cf30c9d0c460bef0b990b420aeb0a940a4b0a0109b8096c092308da08900851081507d6079a075b071f06e006a106620630060005a9055204e20499043303c3036d02e302a4025b022901c600eb0095003f0000) else (if page < 15 then (0x6af0b803e0100071037013c09a030014e5e31b02e815c09e02080fee008003c81c40dc04f02480c22005001800b404001d00880239f83f01f00f004081070415a0a9020dd004f027013008002080f80700370180080011ec0de06c035018c0be05d827c12c08ee283c016c090028813c06df00b604c0104073c50780380120070028813c021e00e0067033012005102765e05d02b813c04101f807f2e87141e00510278047fc1b00d705f02e016e09904400db81197438a05a02b63605702400e2041018dfa05602400e2041018d5408e016c08a03c0100074032014008801a000e206e02801340780300168090023abc2e00f804001c40dc06d02680c0053da8dda0f003876a35783c00e1dac1f20f407803b01c00d4066030413804101800832e87141ca055e406782f816e0b00578212e8030414205c02800c005a01e008803b2e87141ca0ce02765d0e2833809c005c680c1059025806c02e0145c0100071032813c08a0308003fc1dc0e406f035019e0c705f76b08003b81c80de06a02f80fc078fe07801c00c205f02a013e5c0cf028813c07c030017809bb01600ad05502339f07140d4066ed4741357e5d0e283800d406603065d0e283e00e206a0348198099c58d6065d0e28392d415541200120087563819ac0cba1c503c81c409e04902080f807803001074008f01c80bc05401f00dc04001f00e8038009d58e066b032e87142e008003881b809e030016f141ec0f407203041760b805b82bc1580940424001f40e806b02800c005a0200088038019ac4aa811e042015009e03e01b808003e004cba1c508003fc1fa0f9078833c15204c02455402f00f807001f00c805002200e005001358197438a07d03c81840bc05001e00740339c06e034817809e04902280c00400110076002000f205702080f80780370100066aa0140078038018007c03a0190088013811abc2c008003d81dc0c205e02800835881e40e2064030815009e049018008381197438a16004001f40c205e02800837017806e030017809803e01d00c803a000e206e028013408203e01c00b404100071037018409204101f00f0052020b082000fa074030813408a02000e80527812408a03001680a404001d00c804700100071037013c09a04101c00b40418007f03881ac0bc05002080f8060020,0x1a4719c7196e190a18a6185a182b1791171416bd1681161d15c7156e152214b21473142713db134e12d11251121f11ed1146111410be103e0fff0fc00f670f100e9f0e2c0dd60d720d360d040cdf0c930c2d0bee0baf0afb0a6109c7092f08a50818078b06fe067105e7056a04ea046a03ea036a02ee027101f4017600fa007d0000) else (0x4001e20ee06a034018a0c10548212000f1072035019e0c506082a4109fe0fd07c83901a80cf05f55407203781a80d0067831415e0840277141fe0f907203781a80c105bd5407703901bc0d4068033c18a08e042013ae815501a80cf05f02ec140084008803c009dac2000ff07e83e81f20ee06f02b7c41c80bb05b82b4153fe0fd07c83dc1e20c505dff83e81ec0e406a033c17dac0cba1c507703781a00cf047013bb81c80be05b82c015e08e0426002f816e0a004f8267fc1f20e4070835019e0beba00ff06f835003dcfc1fc0fc0780204083dc0e406f03501a00cf064823809ddc0e405f02ec1600af0470213b81c80c105f02bc15208e04272033c1820be05782a4109c80cf05f02ec1600af04272033c1820be05782b41090007f83e41a80cf05d82bff41da0e6056f5734385f819c08003f80fb841ba0d6066fc83681b2099e106c02ec16e09f04ceaf03901a80cc064011002800c004f107202f815e0a90470213e41e20ea074dd02d8167fe0e106f8353fc1fa0f907703901bc0d406682fc133fe0ef07202bf841be0d4067f8839019e0cd05d82b4153d5c0e5fe0f10778393fc1be0d4067ff837c1a809fff077839019ffa0e106e835bbc1c80cf057ef835019e09fda06b0353a81cc0e4ff07c83d01d00d805bf6839ff5638185f010007d03d01e40e2066020c001fe0fa077035019e0be9600f006002d01180740232e01f00c005e02300f80465007903880e0060029011cb80e204f01f00bc046011940124070030014808f8a0d705f02e016e0b205300db5783800fa05d02b015003bdac2800c1038813808203e01e00e0040011c6c5d1057829c082039be02000fa07a03c81340797e8ba212c05602a009a03c01800abf01f20c10388104040011,0x140f139e132d12d7125711f3116610d91066101d0fc70f710efe0e9b0e520dfc0dbd0d710d010c9e0c3b0be50b8f0b390ae20ab30a5a0a2b09fc09b3094008ea08bb0899086a07ed07be078f0739072106f206c3069406650636060705d805b60594054b053304b3045c040503ae0357030002b6025201f9016c012000c900560000))) else (if page < 18 then (if page < 17 then (0x5d004f02700b601bba009c04c02000b804101f00c004000c8002e010407c038018008003a01400663405b02a013c09c04c024010004101f00e0060020e2820409d0007883b81c80d006483141820adba010007f83f41dc0e406a030403dfe0fb07203501a00cf066032418c04eed60fc07c0204083bb41fc0f007002040830007e83e41c20d905deb107c03801020418003f41f20ef072033418a0c1e7e0fe07c03c0102041d620b603f81e40c805e02a01040780370180082000c205e02680c003a0110077c83c01d80e80648304082030e283301900ba04f01fc08203fc705b02a014f7e8ba20ac05402000f207103081340780300067c83c01d00d80608104061c80c105d82dc15e08404001fc0dc05e02080f807803801b00c35899702000ff07703901bc09e02080fc03fc502700c70415c09002080c7141700b705802bc1520858003f81dc0e4070833c18a0a004f023810804ee407083501a20cf06282132e87141aa0ce0275f80608240082031bf45d105602a0082031e283fc1fa0de06082ef5881840be05400feb103c81c40d4069d625d02aadf010007d03c81c40c203c0168077b51abcba0555c6c5d106082c405c02cbe01f40f407903080f003babc1f007103501a40cc029bc02000f207603081540718409a041018008003a014008803b0812407003000c805002200ed5060827c130060020fc83c41ce0d50628307e41aa0c10548104061c507203041760b005782b411dac038a0ce066032009d97438a0fe07c03c01ca0d4067020007c030ff07d03e01c20de06b030417c0b6a0030008203e0180094041abc2f00fc04001e40d4068033016008a038aa804f00f803c009ac4ba45550480042fc0c103f81d80dc05e02080c75885c010007903881b80c805001800b65807102680f006002d0120046e815541f80cc03e01335883f80e206f0327703501a00cf05f028013e084e406782ec1600af04f8212000ff07b03841ac0d405f02ef1b17441c80cf05f023810802e01600a35019e0be05d828013e084,0x173716f8167815fb1554153114c0144d13d01391134512fb12bc1258120c1172110f10ac104810190f7f0f290e5e0dd10dae0d720d1c0c840c2e0bef0bb00b640b1a0adb0a9c0a770a0609d40988093108d80881081207b00767071e06d5067106250598052804d10444040503c6036202e2027e023201f30190013a00d600560000) else (0xd406082f81760b705782a413208402080dbb817c0b005782a8070030014809004001100600231b071413c04e01700780210007f83e41e20ee07203801a80ce06082e01600a9e283e81820bb05b826b1b17e42000ff07c83b81c80d406082f806d7e8ba20c10388104063ac0cba1c507f03c019c06fe7e10107883040fc07cee06283041760af05680eb1b17441dc0c506082ec07402e0166362e883fc1c80c105d821007402e0165d009701b808203e01800bc036017009004401c004fd07c83141820bc05d82dc15a09901d7e83e41d40d80628304171dac38a0d406082f817609c03f01f00758d8bf21c506b830417c0bb05300dafd174418204101600a32e87141c005102780471b17e41820bb053025806d40040010407c03c01800800337e018204101600a3811abc1c005f02a007e000ff07703901bc0be05d82df5783f80be054027807f8a11e07e03901b40c105d82e016e05e01f008003e00eaa804500b80280131e02f008003e0130075d02aa801f8a0d506082c81620ac0540106aa04b80dc06701f00c005e02d007001220045018008002200e002d8010006102f016009e020008f6a357853819c06e03201780a8050027812401d97438a14e07003380dc06002f014009e04900773f07e03c0182081020fd037c17c0bc05d82c813c09c01d72033c1820b705802bc1090007e83e41ce0d8060c001840bc050026808003a01a008fc82e409d0007d03c81c40ca06102e00f005e011e04555060828404401e00c76a2aa8240021dac2020c103f01f3a083f81c007e0307f839c1c80db06a033c17c0bb05beb00e28330190005d620fc07c03c01c80c105702000a004502080f8079ac42f017007e03e01e00e404001a80a004501c00c2000fd07a03c01c80dc06602f0159fe0e106a834019e0c5060c001f40f206c02e010407c03001076b07e03e00a004d022810407c03c018008002200ecba1c506603200cbac40fe05f02a013fb81c80be05d82c015e09f04270236183800be04f00fc7007802000e804c0190007f83f41dc0de05f02ef8a0f007003301900700307141fe0fd078833c19804ec6c5d109402d815c0ac05401a0061c507f83f41c204e,0x18e8185e17ba176116bc167215e51599154014f4149e142b13ab13041287123111b1113e10f210a6104d0fe90faa0f5e0efa0eae0dfc0dbd0d730d4e0cea0c6a0c130baf0b150a7b0a2f09bf0969091f08af088d081007b70785074607070697065805b1050a0499044303d3032c02ed02ae024b01ff01b5015e010700b0003d0000)) else (if page < 19 then (0x1a1838a0ce02a813b2e871419c0650277f835c17c0b805b82c813e036bf40a804c0104073c507f03941820af04e02400fc03fbc02000f206802a8114071de0c104001c409a04101800b402300071037013406002d010004401d8d02800c104a022010004101f00f006001eaaa1c507f033019007ed6065c06082bc08203f016007ee803f81980c806082bc13807e01f8046e803601900c1054025012008400f0062f81780bb05b82c015e0a604580ebc01980c8038014409e011e2835410bf00f007203201820af0548290111820af042810407f0007f83b81c80de06a02f816f9781740b604f010407fdac1fe0ee07203781a80c105f01f80f9c507f83ec1f00f107203501820be05b82bf0416e0af0548290111dac38a0ee06a030417c0bb03f01f2000ff07703901bc0d405f02ef0417c0bb05902a813c09c0450107040fe04101ff141f60ef07202f81700b705902bf2f17e438a0c105f02bc13e03a01b6b032f174438a0c104700e805c02cba0161028013c08a03c01800b404001d008f141f40be05e02ec16408b01d7141f40f607383041780bb05b8210075c507c83c01c20ce06680c2fd030413c09002080c403db00a004d01e00c005a029010004401d1c01e00b404001d0098047fc1dc0d406082f815e0a004f82100830007d03c8134082030016808003a011d601c5067021409dc507502dc15e0a70456082000c806102a013809a04802080f806001d0088012000c204d02080f806002000e804401d3408a04101800b405202000e80640238409204101800b403a019008c0014009a04101f00e006002000e804401ddac1e00ec06e03040f00410186b00e283940ababc38a0fe070033019009e02feaf0e283f81980c805701c40dfc507f83f41820be05d827813804e8003fc1e20ee0740334161fe0ce060826009c04ceac6b108883f01f00e404001c40d00640248114070030008f141fe0fd070030417c0bb04f02732e04001fe0ee072037817c09e02080fef808003e81e40d605c02080f3381980c102701338419c0cc0608138099d58d6217808003fc1f80f007203781a80be04001f40f2071028011408203c0180067ab1ac42f810007f83901bc0be04001f40f2071035811408203ceac6b10a083f01e00e404001f40f20710280114082030e106803381980c102701328204d022810406002000e805002200e,0x1aed1aae1a6f1a0c19cd195c1905189518251798174c16e6166615e61576152014fd148d145113ed13a113211296124d11da1176110610d710660ff30f800ef30e8f0e110dba0d610ce50c8e0c110b940b550b0b0a5a09dd096108ff0875080f07dd0777071106a006490600053f04ce044e03ea03ae03650256018800d4007e0000) else (0x2800f006002d011808003a0110075550e283c01aa070aaa1c507f03c01c807e0385550e283c010a070fc07c83c018208102080832e04001fe0ee072037813c04101fc081fc083d00d5c5540e285381c00ce03701800bc050027803b8a0fd07c83841be0d4e283e41e00d106703041200410187141ca0cc06082bc15a09c048554088014009e045018009c04001d008803b1b155015c09e027803c009c08aa81c5060818009e038018008002200fbf05540880304138050020804401c00d004d5408f83380dc05e028013c08a030010004401db68d5e0f907083641a8054027810407c01f00e806401ddacd6065d0e284001fa0f907783040f80788003f41c20de068033c19a0998003e41ca0e10628266e815541f80f003e01c3579740aaa0e00305041e00cc05c827c13207102080f8061abc2e00f80660320100071037014009e04101800a72e87142820f807002000a004f02400c004001d008803b00100071027813408a04101f00c005e020008eb10b802000e2064027813406002dba011004f027012004f02680c00412c07703901920be05d82dc15e0a904700f006002d0065041980c806082700fe0710308107811abc2c007903081780a004101000778a0ff078837819e0cd02771409c049aa8111037017808203e01800bc04001f0088012000ff072035019e0c105dc001fe0ee072035019e0c104f010407fc507f837c1a80c105f02ec16e099d5c1c507f833c09c03fed46af2fc05c018208003881b80a00490228104061c507c83c019e0cd0276ec2e8155023c0e406a03040bc04101f007c01d28038812407003001680a4023c507c83c01c20cf066032009d0007e83e41ca0e10628307901c20d4067833415e0840276b10e283c019c0cd03c01800618d816c0ae04f010407fc506082dc15e0a904776b0e283901a80cf06082f817607e03e65d0e2835019e0cc06401f009c03fed60f406e030417607e03e4001f20f006f83501820b802080c0041da8d5e5d22aa8260031c504f813b5707140e2051008e5d0e283800e2051008f140c204e02680f803a011ed60df06a030417007c03c7703901820be05782a413e0848003fc1c80de06a033c17c0bb8083e418204101800835785801fc0f807802000e006102a014009a0450107e83e41ec0f007783141820a8c6813609704a016c0ae05401b808a03e01c00c005e029,0x1af61a871a4819ef19b0195a18e718c5181e17d4176316ff16721619158c14ff146513b1132412c01276122a11eb116d10c610120f7b0f080e950de30d720cf20c9b0c780bde0b870b090a980a4c09a5095b08c1085d07f907a2073f06d9068d064305c3055004f70479042d040a03cb037f032802cf026c020801be011700b40000)))) else (if page < 23 then (if page < 21 then (0x6af070017c0a804f00feed07803a81ce0e00548204083ac0cba1c508003c01c00c105f02f017008102080c2000ff072035019e0bb04fdd00e2830013809804001c80dc04101f00e806002f00f004801dc507282f01700b204e02632e974038a11e04e017807c02000f806401d97438a0e006a817c03fc508003fc1dc0de05f02ec16f97438a0e002f813c03f97438a0f0072830008203c01c00c0053974aa81c508f022809e03e010007c03a00a0027f03d01b80bc04101f00f007003001065d0e284d816c05a01f00e006e02300fe5d2aa071425c06e01f00dc06002f016803b2e87141e006f02780bf3c18a0be05b82c015e0a90426b12e807141800ae04f010407c03000e8066000ff072035019e0bb05bdd00be027013008003e81d009a04502080f806104043fe0f907883901a80cf05b82bf58997438a17004282000f2071037013c0610007f83c41c80d4067831415e0ad0426b032e87142e008003c81c409e03001780b758197438a100070837819e0a004cf5638198d8ba212e05702b00e406402780f806e030009003800997438a1700780380190080035018009e030eac70331a050416c0ae05402100c804f01f00e0061c5078033019007f038017c09fac01980c8028813c023c507203041760af056827f781a80c105d828013e08e0425f010007d03c81ac09a04100edd008c027813809802c00df57955438a0e006603200c155419809e026007aaa833019004c02465d0e28330190005fe07c03c01c008103f0107a083e01c00780305f82e804a02300a804c00e006e030013008002200ae0465d0e282dc15e04e02080f806001d008f0232e955038a14e037014009e01f00d805c01dfe0cf05f02bc1540a604ffc03dc1e00e90720322e8155023009c04c00e0040016008802a820cf04001c40c2050027813408a03001000475785c01fc0f004001f80d80500278114061abc2c00fe04001840b805002781140418d816c0a802080e78a0f9078033012006102700800230007e83dc1e80ef07583901796007e83e418a0c105c02000c205e0280083e419809003081440210007d03a01c40d806802e0140078030bf00a804c02400131803c812407002000c80500230007f83841b00d00628282000e206e0278134078030016809003bbb0d861c508003fc1dc0de06002fc15c09c0278104060020008eae0e2850409e03e01800bc04001d00900478a10007f83f41f40f807883901a80cd020eb032e87142200500278104060029010007402200e,0x1c7f1c331bcd1b261acf1a0119aa191d18d1186d182117a11707168b160b157e153214cf144213eb1351133d12da124d11cf114210cf10010f740ecd0e690e1d0dc60d630cff0ca60c4d0c0e0bcf0b900b3a0afb0a5409c7092d08d7088e080e077606e90669062a05b9055504ca0481040403c50361030a028d01bf013200a70000) else (if page < 22 then (0x1abcba055507801c31a030015c09e04001c409e04101f00c004d97438a0fe07c03c01c00ce06082000fc0710260104061c508003fc1a80c105f02ec16e0ae0560264083abc38a0d406082f817608003f01c409e04d01e00c005a02901000778a0e407003301900ae04f0270108071027810407e030cba5540e283c01c00d4067030417008003801b809e04901f008003e00ee282f81780bb05b82a8135c08cba5d00e2830013c09c040015008203e01e00c0044004cba5d00e285041c009e04e01800a804f01f00f00417e438a14107f83b81c80e006a030017c08003881840bc05d026010406001dcba1c50b80380100071030013c060029bf014006002b015008002080c3fc1c80cf05d82c015e084d6265d2e8071423c09c042813c07c02000fd80100061027813404001f00ecb00e204d01800b405201dcba1c50b803fc1aa0cc06402ec10007102780c38a0ff072034019e0cd05d82e016e0a6047021006d700b004781520a604c8220100071030813c08203e017807c03bc08d5e0e006a030010006102f014009e04502080f806001f00e803b8a0f0070035418208102080c35785c01fc0cc06402000fc071027811406002ded465d0e285c01f80f804001c409e030eac70332e85c01980c804001f40e206402780c3f01e00e006082040e204101876b07083781a00a003e01e2e8046013809802c010401197438a141070033019008003881b809e0300107c83c01aa0c102080c3ab1c0caa812c09401c40de03c01c00c005a029d6065d0e2850410007103701840bc05001800835887142820ff07083501a00c105001e409c041d6065d0e285c01f80f804001c40dc04f0187f83f41c80e106a033c17df20f006a030417c0bb05b827c08203a01b00c38a0df06a02f81780bb05c02df58858010006102c014009e0450107141fc0f907803901a80cf0648304082030cb817e060821010007f037017808203e01e00e80700360187c83c01ca0e10628304082030c681c50a083501820bb05702a013c084037013c08203e01c00c38a0fe078033815c070037813f2e87142fc0fe07e03c01c808003801b809e03ee7c5540e284b80dc04f01f00c005e02900265d0e285c01f00d504001c40dc04f0187f835019e0bb050027c109fe0e106a834018a0a0c685d00a083fc19e0c005f82ec15c098027811408203e01d00c358974023c11804f026010804f02280f80700370107141fc0e505d027808203f8003fc1c80d406782f817755025811e067832416e0af04402100bc03c01800b404802000f8038016004d6065d0e285041fc08003881b80c204f01800838a0ff07803901c00c005f02ec16e0ae04ff141f80f805e02e0164085c6c0ae04f01fc08203fc6c0ae04f026008203f00c63605702b013c04101f80b38a0f004281c0098048ff072033c16e0b0057821357997438a14107f03c018208003881840bc04f02080c003b55028205e027811407c03c010007c03a01aaa8141042017809e04502080dc03e019,0x220121c2213520811fe91f0e1e5c1d741d1d1c5c1bb51ac01a4019da198418f71893183c17a216fd1631155614f2145813d8133e12db12821229118f114610ac10120f780eeb0e950dfe0d9a0d270c9c0bdb0b780aaa0a4609ac091f089f084908000732068b063405dd04e8044e03c3036c032002c7026e022401ce010d00800000) else (0x1abccba5d02aa871419e0be04c818003dabccba5d02aa87142e00fd06782f810007e03881b809e04c0186af32e9740aaa1c507e833c17c07e03c678300100071030813c09204502080f802200ee066b032e955438a14106782f811c080038813c09804101700b003a0110074001fe0f9067831417c0b704ccb80e204f01f00c005e026007678300100061028013c09a04101f00c003a011e046b032e87142c008003081780a002000e8046000ff07203781a80b7057e5d0e284001fe0fd078830417c0b705782640c0036ed60f1072035018209f03f01f32e871419c0c10270132fc15502200c104e014009e04502080c0023ac0cba5540e2844009e0410180074023c08d5e65d2aa0714100061027810406001d008fe83c41c20cf04f8266fc0500100079030810407c03ce046af0b001e40c2054027810403a011ba455507802400e0010ff06782f815e0aa0530212e815541fc0f803f01e2c007103081780b8041008dd02aa8016e81554017220418003fc1e20e406f02f81760b78003fc1c20d006683141400998003fc1c20d006483141400998003f81c20d5068033818a09eff07883901c20d406782ec16fdac2f00fc07c01d80b0041ed617c07e03e010007a02e00f3fc1f20f107203581a80c105f02df2e87142000f907a035416e07ecba1c5067032009ddac1f20f107703901bc0d405f01f80f197438a0f106a82e015207e03c7141fe0eb05d82dc15409aff07c83c41dc0eb07403781b60d804f0264110086f9078834019e0c904c821fa0155025c0e407001900c004f01f00c005e02d00276b3581974bf01c50a083f01f00ac0540200078030ed46af32e98d8ba01c508f03f815c09e04c015009e03e0100013811abcaa811e02f015009e03e010007c03200e0024001ec0ee06f030017e0b6057027bb583e01c80d406782f8102041ff07883901a80c105f02dc13fc507f834019e0cd05f02ec16e0990476af32e9740aaa1c50b0038013c08003c813c098020d6065d0e28580100079030817809e04c0106b10b003e01c008002f014004001dba055408c027013003801b80a404000a0026342aa04d825c12808f033c16c0ae054013c08a03e01c00c004001f0026342aa04b825011c08c02d815c0a802780f807803001000740332e02780f806002f011e5d2aa071423c08502780f804001f00ed5409604a02000f1077034016003c01c00c005a02900ed540a0817809e04501f00f007003001680a404001f00e80132e871423c08502b013c07c02000f807401d55038a0be05d82dc15a08400f8074036004cba1c507f017c09e01fe283fc1e20e106782ec16f740aaa073,0x1e011d811cb31c331b9c1aa71a4319df194818ae185717b0174a16fe167115f11557150e14a8142813dc1386133a12e312be12991284122011bc115810f4109110380fd20f620efc0ebd0e3d0dd70d800cdc0c860bdf0b380a6a09c3095208ec0889080b076406d7066405d704ef042103d7035702a301e2015500c8007c00250000))) else (if page < 25 then (if page < 24 then (0x358174438a0e006002f811c08003c81c408203e01800b803bac0cba1c50b002000f2071030817809e02000ef6b32e87141e00e1067030414007802080c35887142c00fd07c8304170080030814009e020d620f807002000a004f022810407c03000eff833c16e09f04d0264109ac0cba1c508003841a80c104c813bb583e41e20e406a030413e07ecba1c50780354182081020f141f20f0070835019c0c10500104061abcba055507c03c0102041ba01c506f03501820b704f8264031c508003c01c20d50670304140090de06a030415e09f04c82138a10007f83e01e20e106a830415e0990486ed07e03e01c0081020c401c009e030014009e04502080c005a01d008c001fe0f107203501a00c506082c015a084ed46af2fc04401c00c104e013c08a04101800478a0d505c02a01400990484001fa0f107703901a80c506082b4109ac0cba1c507c83b81bc0d006782c015e0ad054826758197438a0ff07803b81c00c004c8204083c508003f41ca0e005e0273f813c07e027804401e004d6065d0e284001fe0fd06782bc13fac41f80f0040810758197438a100070833c13e0998003ec1f20f607883841bc0d406802dc15c09901b6b032e871418004f02080f806002900e804401df20f107083781a009f04cc001fe0ee07203781a80b704fc001fe0fd07c83c41c80d4062830016c0990427141fe0fd078833c16e09fed66b032e87142f817808003fc1f00f107202f81700b705802bc10007d01c00779f85041f80f0040014409a045010007402397438a0fc07c03c010007803a012004001d00a0047581974afc5540e285041f80f0040012008203e01800bc03a011b002000fa06102c014004001d8803040a0030010007402200f002eb032e974438a110060813c08203000e804401dac0cba1c506082dc1600af02776b3581744aaa1c507f83f01e00c005f02000e204101f00c005c02c00e8047589748aaa09800c7141e00e0028813c023974ba01c50a083f01c0080027810406001d008f6b358197438a0ff07e03901c20c005f02000e205002080c005201d008eb132e87142c00fc070020009e02000e8047579740aaa11c07001f40780220100077811ac0cba1c50b0038010004f0100074023ac42c00fc07002000a004f022808003b740aaa1c5078014409e011ff07e03e81e00ee06a033c1800af04f8264109c20c005b82bc13e099cf06282dc15e0ad0548266e8155438a141035013c09804101f00f006002f0148046fd174418204101880478a0c105b82bc15209faa8110028013c08a030014808003a011ed46af2e9155413c01ecba1c5078035418207802080c3579974bf05540e28304100071027813008203900e80472e87141fa0f006082640f004e026010407c01d008e5d2aa07142820ce06082000f8071026010403a011,0x1ff21f311e971e0a1d701ce31c8d1c1a1bb41b5b1add1a841a1119a0194a18bf187317db175016b6165f15e1153a14ad14561400138d134e12e8124311a9115310ef105710000efe0e710dca0cfc0c980c270b8d0b270a3209f309a9090f0827079a071a068d060d05b4051d04d4047e03ca037e033402b402680202014e00a70000) else (0x2e803841a80c105d821009e011007f883901c20d406883141098d01e20e406082ec10801f008803f581974bf00f1072038419c0c1040010407c03000e80471b17e41e20e406082ec10804f008803f3c18a0be05b82c015e0a9d60554088033019004f02280c004001d008e5c2aa85041c20d406002a013e08402080f806001d008d5408f044018004101f00c005a01f00e8047c41c80d406783141760ad05482641097e02820c0054027013004101f00c003c01100500180097e025811c08003c41dc0d4068031415208401e00c004001d008802800d974bf05550a084001e20ee06a034018008402080f806001d00c8047581974ba211007883901800bb02080f806001d008803b5807141f80e507002000bc04e01f00f004001d008eb12e8047822009e030813c08a03e018008003a0118882f81780bb059010405a02400e8050023c506082ec1700b7054827c132036bf0110060813c092041018007c03a011d6065d088038018209e030013c08203000e80472e871410a04c0245d204f00bc044012008803c0090007883901a80cf062830415a084c6814106082ec0bc03e01d00c005e02000f807401c004f1072033c1820bb05782135807141aa04c0246002000c205e02080f806001d00d804401dac038a08502601235818d02820e006782f017605e028813c08203e018007c03a0118003c41dc0d4068031415a0a90425f80a083901c00d406782ec16e09f042010407c0300178074023ac038a085028813c0239702820e006a033c17c0b6057027c10804101f00c003a011aa8141067831812c08e043813c08a03e01800bc04001d008d7e067820009e04101f00dc06002f01680740230407601dd620ff07803901c20cf05f0204083cfc1fe0f007703901c20de06a033c17c081020c001fe0ee07203841a80d006782e815e09fcba1c506a81300917004001e40e2067028013c0617e0ba01410540270082037018006402200a0025550e28394098048fd07c83841bc0d806802defc07142300e106f02dc15e0ad04f82701340980480238071ac038a14007f838417409e04001040780380186b00e283fc1c80d406082e816c09f02080fff419a0ad05502a4119cf8aabcf8b4fd04d5e0f00384001fe0fd07c83c41dc0de06282f808bac0cba1c5030810406001d00c804401dfe0e406a030417c0ba057827c108041d6065d0e285040c203c01c008003a019008eb032e974038a110070018009e04101800740231c030813407802000e8050023550220050027811406002000e806402200aaa8110028013c08a0300100074022008ed665d0e283f81e00e1060827813207802080c38a0f807002e0140099042d8010006102a813c08a02000ef02358197438a16007f038010004f010007c03bdacd5e0fe078038018008003881900a8050027810407c030,0x201e1fab1f551ee21e2e1dae1d581ccb1c171b8a1b0d1a591971189617e2173b1694160915981518147e143f13d9136812b4125e121f11951156108810170f490efd0e3c0d7b0ce10cc00c4d0bb30b280ae90a8509eb09ac0956089507fb076e0725070d06f506c3064505c5054804bb042103bd033002b0021601bf015b00c10000)) else (if page < 26 then (0x38a0fe07c83c01c80e106f034019e0c105d8138082030fe072030008201dd621c506001fc0e204101800bf58833c18007f038814009e04502080c005fac4c6c5d10b802ec10007903881b80c805002080c005d744aa811007603001760af040014008203000e80472e97e0aa814105f02ec1640a904001c40dc04f0208074023ac418008003701b40d2064027810407c03001780475883f81800bb02080dc03a011d620c003f81b80c805402781040780370186b132e85041d80c005d82b810006e028010407c0300170074023ac038a0bb0578214082031fe07c83001760b70520250023dacd606af31a05c01f00ec066032017608003881b80a004f02080c005dab82c008003c81840bc0500208074023ac0cba5d10e285c01c80c005f023810007903881b80a004101800bb57955438a17007203801800be047021010007103001040700300176af31a05c01fc0cc06402ec15208003f01c40c8050027811406002ebf0554077030017c0bb057821010005002080c003a011bf055408802ec15e084028013c08203000e80475718d02200bb028013c082030017007402200ed6065d0a082000e206e036814008203e01c00c003a019008eae0e28504100071037013c06002000e804401dab8aa81c5088013c06002000e804401dac0cba1c50a082000e206e02800bc04001d008803aaa05040dc050027811407c030017808003a011fe078810403b6a023c05e027810407c03700f807402000e002702358197438a0fe070020009e03e01b808003e01d0075540a0817809e04501f00f006e02000f807400997438a0f107203541820bb057813b58997438a17e07203541820bb03f813c082030fe05602a010004f02080f806001f00e804001c004c6c5f90e284781c80c105e02ec15205e01f00d804001f0076b132e87142fc17c08e039017c0bb05782000fe07d032013c07c03c0100077b59ac0bf45d10a083f01f00f1077039017c0bb057823810003c01d00c35807142c00fe07e038010007e0278104021ac0cba1c50be05e023811804001f40f203c0100074032014e0465d070030010004101f00c003be20ee05f02ec15e0ad01d70232e871423807902800f0070030014808003a019008803b2e84401fc0c105701f809e0410180074023c506f83501820b8057027808203faa812c077030417c0bb05902c015e09e02080e006002d0148074023da8bf0554088038018204f02080c003a011cba554088033019004f018008003a0110076b132e974038a0e504001840bc04f018008003a011ed65d007883901c20cf062827c09e04101ce5d2aa071422008502780c004001d008d5406002000a004101800a403a011aa811c088037819e0be05b827c10804f01e00c005a02000e8064023da8d601c507f03941c008002780c004001d008f0232e17e01e20e4070030017c0af04702101000410180074023da8cba5d0070020009e0410180074023740aa809e04c01400780380180074022004ed465d088030409e041018007402200eed45f9078838018208002080c003a011e106a033c17c0bb04f8264109ac0cba1c50a082000fa0790100074032011cba5d02aa02600fe04f02080f807001f00e8048023ac4cba5d00e284781ca09e03f80f804001d008eb132e87142fc0e406a83381820bb04202000fe04f02080f8061ac4ba011e06a02780fe05401f008003a00e0026b132e97402820c104c013808203e00e804401c004,0x27062654261825b22525247123ca2309226221fc216f20a120481fe51efd1e7d1da21cc71bec1b381a9e1a04194318a91829178216e816b9161f156b14d1145e13c41320125f116a10820ff50f340ec10e6b0daa0d1d0cac0bd10b440ab70a1009830903089007b5071b064d05cd054004c0044003dd035002a9020f014100a70000) else (0x6b00a084b023811007f03901820af04001c009e04101f00f0070030017008003a011d606350a083c01820af04001c009e0410180074023c20d406082ec15e09f0426b007f039010004e02080e006001d008dd02aa84b023803c01800b404001d008eb00e2833818204e02655407203841a80d0067831415e0840276b032e87141dc0e4070823809dfc0e4057020008203000eeb107f030413e080027810407203000e8047588304100071037013c08203e01c00c005e01d008df82aa030410005002080f807003000f80740237e0aa80c1040014008203e01c00c003a0110076b132e83c01d80e806082ec0f004e02080f806001d008eae0e2844009e030017808003a019008eaf2fc03f81f00c105702000fc071037013c08203000e80475787142e00fe060827810007e03881b80c804f02080c005801e008f6a32e87142e008003881b80a004f01800b75803f8182080038813c08203e01c80c005e01d008eb007f030415c080038813c08203e01c00c003a011d600c104001c40dc04f02080f80700300178074023ac0cba11007803040e004f02080c003a0110075f80780304100070028012008203e01c00c003a0110077141fc0f9078039019e0c105e02e016404e02080c2820c105d82dc10007f037010407c03601800bc03e011,0xef30de40d3d0ce70c670be70b9b0b1b0ab50a5f09d2092b089107f7074306c306020527049a03f3034c02a5020b015700b20000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1689 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11072 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200001000100100004000001000000002000080000000000100010000000080025101400120020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11073 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11073 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11073 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11073 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11073 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11073 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11073 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11073 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11073 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11073 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11073 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11073 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11073 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11073 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11073 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11073 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11073 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11073 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11073 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11073 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11073 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11073 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11073 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11073 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11073 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11073 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 25, refAt (1664+i.val)<11073 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1689) : refAt i<11073 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<11073, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1689) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11073, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1689
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x351012cc164404b30153012cc1f5406f901e985a6807a614ae01e9861c807a606be01e98347807a6069e01e981a4807a6071201e9851580d3200eb0d21003ac07ec00eb0cfd003ac30e400eb02b9003ac295c00eb0d2b003ac19d400eb0201003ac257400eb094b003ac0d7400eb01e9003ac027400eb0075012cc0964050303490140c0d14050308370140c2d44050303530140c0d440503047b0140c0a04052305e70148c2f3c0523096b0148c335c0523001b0148c00b41a510281861c80a0606ba028181a280a06106e028181a980a0606a20281823d80a0606be0281834580a06013a0281869080a0619fa0281866580a0604520281815c80a0614ae0281852080a061a5a0281824080a060bd2028184a180a0605020291826c80a46124e029182f580a4605e6029185f280a4604220291867180a4616aa029184c382662050306730140c295c050309730140c10d40503088f0140c08440503017d051f4096619fa0259833a809661296025981ae809661872025981af8096600ea02598345809661a56025980f480966013a025986908096612ba0259811480966045602598116809661996025985a68096614ae0259834780966069e025981a580966069a025981c08096606a2025982cd809660b4e025982c18096611e2025981a980966106e0259812c80a060be6028185e780a06160a028185d780a06012a0281806e80a06117a0281804980a0608120281803c8136a04b3009d012cc12ac04b30a41012cc34b404b30385012cc2e7404b300e50687401d61a56007580f4801d6013a0075867e801d60cea007584a5801d606ba0075861c801d606be00758114801d6045600758116801d606aa00758665801d6169a0075852b801d60d1e0075803a8096608f6025981c08096606a2025984788096616c6025981a48096606a60259806e80966143e025984d98096608160259868780966042e0259826d8096606d20259810a8096611aa0259842f81d5a00eb0d2b003ac07a400eb009d003ac33f400eb0675003ac252c00eb0d21003ac257400eb0201003ac332c00eb0c39003ac0d7c00eb022b003ac08a400eb02b9003ac07bc00eb0259003ac0d3400eb0349003ac0d1400eb0b65003ac009c00eb002d003ac037400eb0281003ac01d4052305e70148c17ec052300410148c25ac052300c90148c15ec05230c930148c23fc0523047f0148c2b7c052309ad026c403260e8600c981ae80326072600c9850f803260e6a00c982638032606ea00c9806480a46019a029181b680a460a620291809b80a46037a06b8803ac07bc00eb009d003ac30e400eb035f003ac08a400eb0cfd003ac2d9400eb00dd003ac00b400eb0027003ac005400eb0345003ac08ac00eb022d003ac348400eb02b9003ac295c00eb0a41003ac19cc00eb0481003ac34b400eb0291003ac0a5400eb057b003ac136400eb04c3003ac26b400eb047f003ac1f6400eb0219003ac102c00eb0071003ac1c6400eb00750250c084409430be5056440a56000e0295861c80a5606be0295811480a5601ba029583a180a5601720295804e80a5606ba0295825580a5619fa0295866580a5605720295852b80a5607260295850f80a560e6a0295826380a5606ea029581bf80a5601920295806680a5606da0295850e80a560dee029585ad80a560a620295810780a560d6606b48148c25cc052306370148c262c08fd028180c280a0603060968812cc027404b3035d012cc12ac04b30c39012cc0d7c04b30229012cc08ac04b3022d012cc332c04b30a57012cc0d4404b30579012cc166c04b305a7012cc160c04b308f1012cc2d8c04b30353012cc130c04b30095012cc02e404b300dd012cc287c04b30b9d012cc343c04b30d2d012cc344404b30b05012cc22f404b30093012cc01e409b501e9867e807a60cea01e984a5807a606ba01e98690807a612ba01e98100807a6187201e981af807a6045201e98115807a61a5601e98116807a603f601e98665807a6057201e9852b807a604de01e98297807a613f601e983a9807a60eaa01e9817e807a606b201e982bd807a60b6a01e982db807a60e5e01e98261807a6069a01e9866b807a6069201e98013807a6005a01e9805c807a6068a01e98250807a6052201e98696807a6192601e982f3807a60bf601e98179807a6024e01e98020807a612d601e98171807a611fe01e985f6807a604b201e9814a807a6054a01e9830c807a60d3a01e9862f807a603f201e98140807a603d2057d8365815f60afa07a28250c16dc094305ab0250c1cf4094308610250c0cb4094304d90250c02a4094304a102e3419d619fa0675861c819d606be06758114819d6045606758695819d6045a06758690819d603f606758665819d60572067580f7819d614ae0675802d819d600c20675802e819d600ce06758070819d61a620675804e819d60cea067d81a4819f6068a067d85b2819f61a52067d846a819f609de067d8240819f60e72067d823d819f606a2067d8478819f6152a067d8608819f61402067d81a9819f60812067d82e5819f6001e067d841b819f619aa067d833e82fea0e73035f039cc08ac0e7308ed039cc208c0e730133039cc08640e7301e7039cc10240e730405039cc085c0e7301e5039c419d6013a06758070819d601820675802e819d619fa0675861c819d606be06758114819d6045606758116819d61a42067580fd819d61996067585a6819d614ae06758347819d6069a067581c0819d611e2067585b1819d6152a06758205819d60cea0945862c825161a66094585d78251603ce094584a2834d6073a0d3583bc834d600ea04da8699c30e41a67035f0699c16441a6705790699c01741a6702290699c07bc1a670b4d0699c295c1a6709c90699c31fc1a67055d026d419d606a2067581a9819d60b22067582bc819d6148206758696819d6173a06758351819d60cea0d3383d981c9a1a6302b90698c295c1a63005b0698c019c1a63005d0698c01841a630d2b0698c34841a6301fb0698c34c419f9) (ReplayFast.packedGroup 3 0x281846a80a0608fe0281809f80a0604b20281823c80a060b5e028185d680a0618ea028184d080a0608f60281869380a0603ce0281817e80a0605c60281805180a0618be06d280f4c33f403d30ccb00f4c2d3403d30a5700f4c30e403d3035f00f4c1a3c03d3034f00f4c0d2403d3038900f4c07a40503034d0140c0e04050304ab0140c0d44050302fd0140c0b8c050303650140c340c06f90279861c809e606be027984df809e603f6027985a6809e614ae02798347809e6045602798114809e60c5e027980f4809e6068a0279823f809e60bda0279809f809e604b20279823c809e60b5e02798515809e6109a0279852f809e608f60279813c80a06030608fe812cc0d7c04b3034d012cc0e0404b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9182cd80246169a0091852b802460d1e009181a78024606960091815c8024616c6009182618024600420091804a8024618be0091846e802460bce00918582802460dd6009182088024601220281814d80e8204f3086b0614407a603f601e9867e807a6199601e985a6807a614ae01e9861c807a606be01e98347807a6045601e9813c807a603d2) (ReplayFast.packedGroup 1 0x24605fa0091861c8024606be009186658024604520091811580246045a00918478802460b46))))
def a0 : List (Nat × Nat) := [(58,0x6b007f039010004101c00c003a011), (72,0xd6065d2aa03f81820be05d82c813c04f02080f80600280120074028011), (100,0xd5e17007f03c01c80c105d82dc15e08003f01c40a004f022810406002d), (244,0x6b007f03901700af03c013808203e01b00c005002400e8060028011), (300,0x6b032f18d41c80c105802bc09c03a), (316,0x8003f41f20e106f03401760b7)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x770118c0abc080101e985a6807a614ae01e981af807a60d1e01e982fa807a6068a01e981a4807a6070201e98171807a605d201e980a9807a603f601e981a7807a6045601e98118807a611d601e98099807a6129206b8809fc0244027f0c39009fc0d7c027f0b4d009fc01d4027f05f5009fc0d14027f0349009fc0d34027f0ccb009fc13c4027f0341009fc3074027f052f009fc1694027f035d009fc12ac027f0cfd009fc08a4027f022b009fc08b4027f08f1009fc0d44027f0353009fc0e4c027f0583009fc1644027f0579009fc295c027f068f009fc0e04027f0d21009fc0d3c027f034b009fc2904027f0d2d009fc0e14027f037f009fc343c027f0497009fc0394027f0435009fc32dc027f0afb009fc0bd41429013d861c804f606be013d8665804f6169a013d803a804f60bea013d81a2804f60692013d81a6804f619fa013d8114804f60456013d8048804f6045a013d8478804f606a2013d81a9804f614ae013d8347804f60702013d8690804f603f6013d81a7804f60696013d81a3804f60572013d802d804f600c6013d8070804f60206013d809e804fe027e01e9854a807a6081201e98205807a603d20291829580a46160a0291814880a6e0b8a029b845480a6e0e5a029b81ae80a6e0bc6029b820a80a6e0586029b816280a6e043a029b814d80dd6073a0375835e80dd60cb604da814dc0d1405370349014dc0d3405370351014dc0d4c05370b4d014dc295c0537035f014dc1a3c05370381014dc0d3c0537034b014dc08ac053708dd014dc23ac053701f7014dc20c405370983034140a461872029181af80a460122029185a680a4600ea029182fa80a46068a029181a480a46069a0291858280a4600c60291869080a4619fa0291852b80a460d1e029181c080a4602a60291817e80a460b22029182cd80a46069e0291811480a4605720291840b80a46198a0291854180a46197a029181de80a46160e0cbe80f4c17d403d3034500f4c0d2403d3034d00f4c0d4403d3035300f4c0e4c03d3059100f4c15e403d30a4100f4c34b403d3038500f4c0dfc03d3023b00f4c1f340e4d013f809e804fe0572013f852b804fe00b6013f8081804fe0182013f861c804fe06be013f8665804fe169a013f803a804fe0bea013f81a2804fe0692013f81a6804fe19fa013f8114804fe0456013f8048804fe045a013f8478804fe06a2013f81a9804fe0726013f82c1804fe0b22013f82cd804fe0af2013f8347804fe0702013f8690804fe069e013f81a5804fe068e013f8317804fe047e013f85ac804fe0932013f8533804fe082a013f8389804fe06fe013f8696804fe0a56013f8662804fe10aa03bc809ec0ae4027b0a57009ec016c027b0c39009ec0d7c027b0ccb009ec2d34027b0075009ec17d4027b0345009ec0d24027b034d009ec33f4027b0229009ec08ac027b0091009ec08b4027b08f1009ec0d44027b0353009ec160c027b0591009ec166c027b0579009ec1a3c027b0381009ec3484027b034f009ec0d2c027b0347009ec1694027b062f009ec08fc027b0b59009ec1dac027b0499009ec34b4027b052b009ec3314027b085501de402461872009181af80246169a0091803a802460bea009181a2802460692009181a6802460b06009182c8802460af2009181a88024609e2009181a080246183a009181aa802461a42009180fd8024619fa009186658024614ae0091834780246069e009181a58024604560091815c80246132a009184df8024604b2009181be8024609b6009181b480246027e009180be8024602fe0091809e80246106a009183d3802460cce00918559802460016009181c18024610960091815980246012201e9802d807a6129601e98297807a60d6a01e9842c808ea01230b4d0048c17d4012303450048c0d240123034d0048c0d44012303530048c332c01230c390048c0d7c012302290048c0ae401230a570048c019c012300c10048c2b7c012305890048c2614047100758690801d603f60075867e801d619960075861c801d606be00758115801d605720075852b801d600ea009180ff802460552009181558024605620091815b8024605660091815a802460096009180f4802460122029181a280a4611aa0291823f80a460bda0291800380a46027e0291814880a6e08f2029b82d780a6e171a029b84d080a6e109a029b82f380a6e03ce029b837980a6e052a029b823d80a6e0b46029b814080a6e13fe029b833480a6e0bca0340814ac04a4052b013f014ac0bf4052b02e3014ac2594052b06e3033240a4605660291846a80a46000e0291815a80a46068a029182f680a461872029181af80a4604520291811580a46045a0291815b80a460552029180ff80a461996029185a680a4614ae0291834780a460572029181a680a460702029181a880a460b460291847880a4606a60291814080a4615fe0291841b80a460ba2029182ab80a46019a029181b280a4606de029181ad80a46073e0291822580a46037a029183468238a050303510140c0d4c050302b30140c2354050300070140c0adc050302ab0140c0aa405030c390140c0d7c050302290140c0ae4050301ef0140c295c05030b650140c006c0503002d0140c1004050305430140c083c050300810140c085c05030b850140c248c0ea50091802580246056a0091815980246056e00918158802460556009181548024603fe009185a68024614ae0091861c8024606be0091834780246069e009181a5802460692009181c480246069a009181c08024602a2009182bc802460b22009182d18024605c6009184a38024601220281814080a460f0e029181c180a4611b20291846f80a4613420291847f80a4605be03a28140c0d44050303530140c0bf4050301510140c332c05030b4d0140c295c05030c390140c0d7c0503068f0140c0d3c0503034b0140c08ac050302290140c0ae4050305ed0140c179c050308370140c23fc05030b050140c0d9405030c090140c1a0c050305ef0140c239405030a150140c250c08e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb81c08002e0af2000b82c88002e02a6000b8005801de027a00778158801de05660077815a801de077a007781c1801de11fe05288005c30e40017035f0005c332c00170b4d0005c01d4001705f50005c0d14001703490005c0d3400170cfd0005c08a40017022b0005c02440017022d0005c23c4001703510005c0d4c001705830005c169c0017059b0005c295c0017068f0005c0e04001704f10005c0d0400170c1d0005c34840017034f0005c0d2c001703470005c0ae40017094b0005c0d740017052f0005c22a4001705a50005c04fc0017052b0005c205c00170b050005c0104001703bd0005c07a4001700c90005c037c001700e30005c024c001708bd0005c136c0017000b003bc282400ef) (ReplayFast.packedGroup 2 0xeb09bf003ac08ac00eb0207003ac028c00eb0991003ac2d9c00eb0c31003ac315c00eb07b7003ac269c00eb07a7003ac199c00eb07dd01824002e1a42000b867e8002e169a000b852b8002e1872000b81af8002e0d1e000b81a78002e0696000b81a38002e00ea000b82fa8002e068a000b81a48002e069a))))
def a1 : List (Nat × Nat) := [(5,0x1ac01fc0e4040010406001d), (58,0x65d0e283901820af038814409c011), (320,0x65d2fc15501e00c1040014009e04101c80c003a011), (330,0x1820be05d82dc15e0a904c8210074036)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df81c08077e069a01df81a58077e068e01df80058077e102a01df867e8077e075601df82558077e06ba01df84a58077e199601df82828077e045601df81148077e057201df80648077e16ce01df84be8077e00da01df84058077e09fe0854809fc0ba4027f0207009fc26fc027f0153009fc0bf4027f0505009fc08ac027f04ed009fc0f24027f009f009fc2adc027f0b67009fc315c0ff100778005801de075600778255801de06ba00778665801de0a0a00778690801de19fa007785a6801de14ae0077861c801de06be00778347801de069e007781a5801de045600778114801de00ee013f80ff804fe056e013f8159804fe056a013f81b2804fe130e013f8562804fe0d06013f84cc804fe064e013f8111804fe0166013f8116804fe1a3e013f84f6804fe027e01df82768077e134a01df85658077e024e01df84bc8077e027a01df832980eca027f009d009fc0364027f094b009fc13f4027f03ab009fc2d34027f0a57009fc30e4027f035f009fc1a3c027f034f009fc0d2c027f0229009fc2fe4027f00bd009fc041c027f00b9009fc0394027f0455009fc3184027f04e5009fc102c027f02c7009fc0e5411b900b3815a802ce056e00b385a6802ce14ae00b3861c802ce06be00b38347802ce027e00b3823d802ce070200b380598077e069201df81a2817b2027f0c39009fc0d7c027f0995009fc295c027f0ccb009fc0eac027f04ab009fc0adc027f0365009fc1a0c027f0303009fc0c9c027f0ac5009fc0acc027f02b1009fc07fc027f022b009fc054c027f013d009fc02cc027f034d009fc0d24027f0479009fc11fc027f02e3009fc134411fd013d80a9804f6056a013d8158804f6169a013d852b804f60d1e013d81a7804f60696013d82f6804f612f2013d81a2804f60f0e013d81c4804f611b2013d846f804f61342013d816f80e8a01670c390059c0d7c016709bf0059c265401670a570059c332c016703ab0059c12ac016703650059c1a0c0167035d0059c252c0167022b0059c08a401670c090059c2e0c016704ed0059c0eb40167062d0059c01b412590077867e801de0016007781d5801de0956007781ae801de129600778665801de0a0a00778690801de169a0077852b801de1872007781af801de0d1e0077815c801de00b60077802e801de00ee00b3823d802ce070200b381a4802ce068a00b3841d802ce0166013d804e8038a016703450059c30e40167035f0059c2654016700750059c346c0bcd0077815c801de19fa00778005801de075600778255801de06ba007784a5801de14ae0077802d801de02060077807b801de01c20077802e801de00c200778665801de0a0a00778690801de1872007781af801de0452007780a9801de00ee00b3806c802ce013a00b383a1802ce081600b3810a802ce01c600b381a4802ce069a00b3865d802ce012200b38059804f606b6013d8276804f614a6013d80ed804f606ca013d84358215a01c70c390071c0d7c01c702290071c07bc01c703450071c20ec16c900b38070802ce199600b38005802ce0a0a00b3804e802ce075600b38255802ce06ba00b3806c802ce081600b3810a802ce187200b381af802ce045200b383a1802ce19fa00b38115802ce045a00b38690802ce02a600b38081802ce01ee00b38030802ce129600b380fd802ce169a00b3852b802ce0d1e00b381a7802ce057200b38642802ce197600b381ad802ce012200b38276802ce1a5a00b380ed802ce016600e3867b8038e06ca00e384358215a01670c390059c0d7c016702290059c08ac0167022d0059c0174016701ef0059c2d3401670a570059c20ec016709c905c04024606a2009181a98024619960091861c8024606be0091805982a1200ef02b9003bc33f400ef000b003bc0eac00ef04ab003bc0d7400ef094b003bc295c00ef005b003bc03b400ef00e1003bc018c00ef0ccb003bc141400ef0d21003bc30e400ef035f003bc08ac00ef0229003bc265400ef00770048c0d34012303490048c0d140123083b0048c179c01230d1b0048c028c012300a50048c13b4012300910071c077c01c704630071c0f3401c709610071c0b6c01c702d90071c0f1c01c7090b0071c26ac01c7095f0071c320c01c703650071c11fc01c700c504ba40246001600918665802460a0a0091867e802460756009182558024606ba009184a5802461872009181af80246132a0091815c8024614ae0091802d8024601c20091803b80246069a009181a480246068a009182f38024610760091868d80246014a0091827680246014600918103802460206009180768024600ce009180328024609fa009186908024604560091811480246012200e380648038e120600e384d28038e127a00e3806f8038e08f200e38071804f608fe013d8561804f6018a013d8558804f612ea04fe8071c0b8c01c702290071c08ac01c701850071c0cc401c701530071c0bf401c702f10071c23fc01c70ab70071c04a401c706fb0071c1e340f4500df861c8037e06be00df81148037e057200df852b8037e078200df80748037e08ca00df831a8037e09fe08628064c054c019307d50064c34940193017d0064c05fc0d8d009182828024612960091861c8024606be009184ca802460692009181a2802460bce0091841d802461a36009180528024609da0091805180246040e009180a98024605720091852b8024600b6009180768024600c60091802e8024603f6009181158024604520091846a8024609de00918240802460faa00918411802461206009180f380246134a009180c2802461182009180628024612ea0c82803bc30e400ef035f003bc26fc00ef0d21003bc33f400ef0153003bc002c00ef03ab003bc12ac00ef035d003bc252c00ef0ccb003bc141400ef04fd003bc2d3400ef0a57003bc1a3c00ef034f003bc0d2c00ef0229003bc01d400ef0573003bc202c00ef0409003bc102c00ef0217003bc085400ef0d17003bc204400ef059f003bc1b7c00ef0b67003bc315c00ef07d3003bc1f5c08e1) (ReplayFast.packedGroup 3 0x9f81a68027e1426009f804f8077e13620b66809fc081c027f02b9009fc33f4027f000b009fc0eac027f04ab009fc0d74027f094b009fc295c027f005b009fc019c027f0c39009fc0d7c027f09bf009fc2654027f0d21009fc2d34027f068f009fc01dc027f05f5009fc0d14027f0349009fc0e04027f0153009fc0d34027f034f009fc0d2c027f0347009fc2054027f0ccb009fc08ac027f01ef009fc0ef4027f02e3009fc04fc03bf01df00f4c0b5c03d302db00f4c0b6403d30c5700f4c253403d3095300f4c07e403d3013303c14077e169a01df803b8077e077a01df861c8077e06be01df84ca8077e14ae01df83478077e069e01df86908077e03f601df847d8077e0bea01df81a28077e0692))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd21003fc07ec00ff08fb003fc17d400ff0345003fc0d2400ff0381003fc0d3400ff0ccb003fc141400ff034b003fc0d1c00ff0229003fc081c00ff013f003fc037c00ff0365003fc2e1c00ff08af003fc261c00ff0999003fc027c00ff04ed003fc33fc00ff0c09003fc2d9c00ff0529003fc01ec00ff007f022d4027e0bea009f81a28027e0692) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb003fc0eac00ff04ab003fc0d7400ff094b003fc295c00ff005b003fc03b400ff0061003fc30e400ff035f003fc265400ff0077003fc2d3400ff068f003fc0d3c00ff) (ReplayFast.packedGroup 0 0xff02b9003fc33f400ff))))))
def a2 : List (Nat × Nat) := [(59,0x3f81c808002080c003a011), (63,0xfe07202000a204e02080e006001d), (72,0x32e85041fc0c104001fc0e2061027810406001d), (89,0x1ac41fc0c1057820009c04101c80c003a011), (100,0xaa80fe07203841a00cf06283041760af04f021009c041), (111,0x1ac42f008003f81e408203801b80c003e01d), (113,0xd625f808803040a004f02080c003a011), (158,0xe283041760af04f0260082039)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9808380366142a00d98387808f2012303510048c0d4c012307530048c0d94012305830048c18bc012304990048c169c01230aa90048c159c012301d904ee401de169a0077852b801de1872007781af801de0d1e007781a7801de0696007782fa801de11e600778296801de052e007781a3801de045e007782f1801de16b200778427801de108a007781a4801de0702007780a9801de05fa00778026801de10a20077803b8024612760091840b80246012200d981de80366013e00d9808080366081e00d9865e80366160e0842804fc2d34013f0a57004fc0d7c013f068f004fc2114013f0349004fc0e04013f02fd004fc0134013f0813004fc104c013f021d004fc039c013f0221004fc24fc06f100918026802461872009181af8024610a200918074802461992009180808204a00ff0c39003fc0d7c00ff000b003fc214400ff0cfd003fc2d3400ff0845003fc0d2400ff034d003fc166c00ff0ccb003fc014400ff0a57003fc1a3c00ff034f003fc0d2c00ff0347003fc17d400ff08f3003fc2d6400ff0817003fc160c00ff0351003fc0d4c00ff023f003fc18bc00ff0499003fc213c00ff0381003fc33a400ff0153003fc0bf400ff004d003fc08e400ff0c03003fc331c00ff00bd003fc0ef400ff0cbd003fc124400ff0b070421401de169a0077852b801de1872007781af801de0d1e007781a7801de0696007782fa801de11e600778317801de108a007781a4801de069a007781a8801de06a600778427801de0702007780a9801de10a200778696801de128e007783b5801de047200778074801de1386007780838204a00a30cfd0028c2d3400a3000b0028c211400a303490028c0d3400a30c390028c0d7c00a305830028c169c00a305790028c08a400a3022b0028c214400a3022d0028c332c00a308f10028c213c00a30a570028c1a3c00a303810028c33a400a303510028c0d4c00a303930028c131c00a301530028c013400a301fd0028c0d3c00a3034b0028c00e400a3062f0028c1d4c00a30c1b0028c14bc00a304990028c014400ef093b003bc34b400ef088f003bc01dc00ff0b9d003fc0d9400ff0107003fc2aa400ff0567003fc076413b90051861c8014606be005180058014610a20051867e80146169a00518422801460692005181a6801460b360051852b801460d1e005181a7801460696005185c7801461996005181a88014606a60051801c8014615fe00518261801460b06005181c980146098e00518297801460c5e0051824c80146095e005183b28014604520051811580146045a0051847880146109e005181c08014602a60051817e8014600a2007f8026801fe03fa007f8644801fe00fe0091819e8024603b6009185548024602020091808280246086e00918514812a200ff004d003fc2d3400ff0a57003fc30e400ff035f003fc1a3c00ff034f003fc0d2c00ff0b8f003fc332c00ff0845003fc0d2400ff034d003fc0d4400ff0353003fc00e400ff0aff003fc214400ff0051003fc0e4c00ff04c7003fc14bc00ff062f003fc12bc00ff0c89003fc0bcc00ff059b003fc130c00ff0583003fc126400ff0765003fc15e400ff0229003fc08ac00ff022d003fc23c400ff084f003fc0e0400ff0ce9003fc054c00ff0af3003fc0dfc00ff0cc7003fc136c00ff0389003fc0a5400ff08b1003fc2c1c0c21007785a6801de108a007781a4801de069a0077861c801de06be007782c1801de10a2007781a8801de06a60077824c801de0af200778427801de14ae00778347801de070200778674801de02a600778696801de128e007785ce801de01d2007780838204a00170cfd0005c332c00170b4d0005c295c00170c390005c0d7c0017068f0005c0d3c0017034b0005c0d1c00170d210005c002c00ef03ab003bc12ac00ef0077003fc17d400ff0345003fc0d2400ff0381003fc0bf400ff0153003fc01fc012302b10048c0adc012302b30048c0ad4012303bd0048c0d94012303830048c14a4012302e30048c1a0c012303270048c14e40529007f867e801fe1872007f81af801fe0452007f8115801fe00fe00918116802461a42009185a68024614ae009183478024600ee009182fa80246068a009181a4802460702009180a980246069a009181a7802460696009181a38024600160091840a802460756009182558024606ba009184a5802461996009182828024605720091802d8024600c2009180318024601c20091807b802460206009180488027e0e86009f86608027e09da009f865d8027e06b6009f80ed8027e013e00d981b28036617f600d9817a80366133200d984f68036604f200d9809280366024e00d981de803660a5600d9829480366016e00d9858782a02013f0c39004fc0d7c013f0b4d004fc295c013f068f004fc17d4013f0345004fc0d24013f0381004fc0d34013f02b9004fc252c013f005b004fc040c013f0cc1004fc08a4013f00e1004fc1d0c013f00ed004fc0364013f034f004fc0d2c013f0347004fc197c013f0a53004fc0aec013f0d2d004fc1b54013f052b004fc0ef4013f00b7042a401fe1a42007f867e801fe1872007f85a6801fe14ae007f81af801fe0d1e007f803b801fe0bea007f81a2801fe0692007f81c0801fe02a6007f817e801fe069a007f8005801fe0756007f8255801fe1996007f81a7801fe0696007f84ca801fe00fe009f81588027e056e009f81598027e027a009f81de8027e06ca009f85c38027e0706009f81718027e0d06009f81938027e0a7208fe803fc33f400ff0c39003fc2d3400ff0a57003fc0d7c00ff068f003fc01dc00ff05f5003fc0d1400ff0349003fc0e0400ff02fd003fc002c00ff03ab003fc12ac00ff035d003fc252c00ff0ccb003fc141400ff0d21003fc07ec00ff034f003fc08a400ff02b9003fc016c00ff00e1003fc040c00ff007f004fc15cc013f080b004fc33dc013f0409004fc102c013f0365004fc085c013f0215004fc261c013f0683004fc0c9c013f03e7004fc18c4013f0221004fc0874083d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2290026c08ac009b08510026c08b4009b004d0028c07f400a30ccb0028c0d3c00a3034b0028c0d1c00a30ce90028c23c400a305790028c166c00a305830028c1cbc00a30051003bc17d400ef08f3003bc18bc00ef023f003bc2d6400ef0753003bc0d5c00ef0499003bc01dc00ff0365003fc0bd400ff0091003fc24ec00ff0817003fc01fc01b301dd006cc0cf401b30529006cc2c9c01b309df006cc040401b30aa9006cc204c01b3021d02474024606a2009181a9802460ea6009181b28024605ea009182c180246169a0091811f802460c5e0091824c802460a5a009182bc8024604520091811580246045a009184788024602a60091852b802461a5a00918447802460ed60091811c802460122) (ReplayFast.packedGroup 2 0x2e19fa000b86658002e169a000b852b8002e1872000b81af8002e0d1e000b81a78002e0696000b800580136009a005182828014611e60051801c817d2009b0cfd0026c2d34009b000b0026c2114009b03490026c0d34009b03510026c0d4c009b084f0026c30e4009b0a570026c0d7c009b068f0026c0e04009b01530026c0bf4009b))))
def a3 : List (Nat × Nat) := [(5,0xfe072020008201d), (79,0xe587170bf030416e08404001fc0f206e02f0104074031)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb05001ec13cc0e19002b8005800ae13e6002b81ae800ae0956002b81d5800ae19fa002b861c800ae06be002b8114800ae0456002b843b800ae045a002b802a800ae00a6002b8665800ae169a002b852b800ae0d1e002b815c800ae009a002b8088800ae021a002b804e800ae0056003d823d800f60702003d8138800f604d6003d81a8800f617de003d82cd800f60692003d85f6800f606a6003d81a2800f6024a003d8093800f6106e0c928015c013400570cfd0015c30e40057035f0015c08a40057022b0015c002c005708770015c08b4005700550015c013c005702270015c332c005702b90015c2d3400570a570015c00ac007b0153001ec00f400ef0077003fc01fc01b30091006cc0d3401b30349006cc0d1401b305e7006cc003c01b300d90073c27dc01cf02f50073c27b401cf09990073c2fb401cf086b0073c09e401cf01270073c0cac01cf08e30073c11e401cf05ed0073c083c01cf01370073c06f401cf054d0073c07b40b2900d9861c8036606be00d980058036610ee00d986658036619fa00d9802680366005600d9801e8036600ee00d9803f80366012200d981a680366069200d981a2803660bce00d98007803660c9600d9804e80366021a00d9802a80366009e00d984f980366045200d980f78036610ca00d985aa80366098e00d980288036600420b648048c054c012302fd0048c27cc0123035d0048c12ac012303ab0048c08a40123022b0048c21dc0123022d0048c0154012302270048c2d340123072f0048c0d64012308b90048c2194012303270048c27bc0123086b0048c0bd4012309ed0048c2fb40123093d0048c123c012308b30048c238c01230c290048c05f4012305b10048c04dc01230a170048c194c0c81007f861c801fe06be007f8665801fe19fa007f8005801fe00ee007f8325801fe10ee007f8026801fe013a007f8088801fe13e6007f81ae801fe0956007f8114801fe0456007f8116801fe00aa007f8029801fe14ae007f8436801fe0bd2007f8452801fe04a6007f8446801fe0dca007f81c9801fe13ca007f84f8801fe012a0cd0803bc08a400ef022b003bc21dc00ef022d003bc015400ef0227003bc2d3400ef0185003bc060c00ef0ad5003bc0f541689003d8114800f60456003d843b800f6045a003d802a800f600fe003d801e801de1a5a00778092801de0916007785f6801de0726007784328131a007b007f001ec2904007b01f1001ec054c007b02fd001ec21dc007b009d001ec0444007b09f3001ec0d74007b04ab001ec0eac007b0055001ec014c007b0227001ec08ac007b0a57001ec28c4007b086d001ec17a4007b0acd001ec0974007b02f5001ec2664007b0393001ec2794007b0327001ec29ec007b048b001ec0d34007b0673001ec0d24007b0a3f001ec0d14007b017d001ec1d2c007b088f001ec083c007b0867044d400ae1872002b81af800ae0016002b843b800ae009a002b804e800ae0222002b867e800ae0452002b8115800ae045a002b802a800ae044e002b8665800ae0572002b85a6800ae14ae002b803b800ae069a002b81a4800ae08ee002b81a2800ae0022002b806d800ae0056003d84fb800f6158a003d817a800f613da003d84cc800f6064e003d8325800f6007a009182f380246012200d985f68036610d600d980938036611c600d98195803660bda00d981ff80366041e00d9824080366000e00d98369803660036045a8048c27cc0123035d0048c12ac012300550048c013c01230a570048c21b4012305e90048c2234012309e10028400f619fa003d8665800f60016003d802a800f600ee003d81a6800f60692003d823b800f60056003d8562800f61872003d81af800f60452003d8115800f610ee003d8116800f6007a0091809282fb200570c390015c0d7c0057000b0015c21dc0057004d0015c036c005700110015c0d140057009d0015c043400570cfd0015c01540057004f0015c27cc00570ccb0015c08a4005701ef0015c219400570b550015c131c00570b650015c0e4c005700310015c15ec005705170015c2a9c005708d50015c230c0057002b039b400f61872003d81af800f61996003d867e800f60016003d803f800f602aa003d843b800f6009a003d803b800f6069a003d823b800f601b6003d8008800f60692003d8088800f613e6003d81ae800f600aa003d8029800f6009e003d8114800f61462003d8436800f60bd2003d8452800f6194e003d81c9800f6004e003d8018800f6007a00918244802460af6009185968024611aa009180fb802460a020091855c8260200ff0055003fc177415a900778005801de13e6007781ae801de0956007781d5801de19fa0077861c801de06be00778114801de04560077843b801de045a0077802a801de009e00778113801de1996007785a6801de14ae00778347801de069e007781a8801de195a007785f7801de0b36007782c1801de0e5e007781a9801de004200778013801de06b2007781c9801de117200778432801de10da00778193801de10d6007784f7801de05ea007784f6801de17da0077849e801de10ae00778471801de04f200778092801de024e007782d8801de042a007781ff801de1652007783298220a009b000b0026c27cc009b035d0026c33f4009b00550026c013c009b0c390026c0d7c009b08770026c089c009b0ccb0026c295c009b07530026c14bc009b07550026c27ec009b026f0026c0d4c009b04890026c15ec009b05b50026c122c009b03590026c130c009b03510026c192c009b0cd10026c0d34009b001b0026c0084009b00310026c0d24009b03450026c013400ef0051003bc095400ef0a41003bc34b400ef025f003bc28c400ef046f003bc0bd400ef0999003bc2f9400ef0247003bc1b5c00ef0927026c40146072209ae8026c0d74009b07530026c0d4c009b03510026c0d34009b03490026c15ec009b04c30026c14bc009b02290026c08ac009b022d0026c0984009b0aab0026c145c009b0aa70026c2354009b08c30026c00ac0e6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b81c6800ae008e002b815b800ae056a002b823c800ae08ee002b81b2800ae0bda002b808b8150200170ccb0005c2d3400170a570005c30e40017035f0005c1a3c0017034f0005c0d2c001703470005c08ac001702290005c33f40017000b0015c089c005709f30015c21dc005700550015c0d740057022d0015c12ac005703ab0015c00ac007b05f5001ec08fc007b0235001ec22a4007b0345001ec142c007b0111001ec0434007b0349001ec08ec007b0241001ec0d34007b0ac5001ec0bd4007b09ed001ec2664007b0bed001ec24f4007b0327001ec23c4007b059b001ec0244007b0279001ec0494007b0127001ec16c4007b0233001ec279c007b03bd001ec14ac007b0529001ec194c007b) (ReplayFast.packedGroup 2 0x2b861c800ae06be002b81b0800ae0016002b82d0800ae0726002b8263800ae066a002b819b800ae1996002b8114800ae0572002b852b800ae0a0a002b83a9800ae0a5e002b84b1800ae0c26002b81a6800ae0692002b81a2800ae15fe002b8639800ae193a002b802e800ae08fe002b8199800ae00ae))))
def a4 : List (Nat × Nat) := [(5,0x7f039008201d), (21,0x1fc0c005d827c10007002080c003a011), (40,0x6ec3619740aa811e072035018204f02080f803e00e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4781ae8011e19da004781de8011e05c6004781a78011e19f6004781c38011e09fa004781158011e063a0047819a8011e066e004781a58011e068e004780f78011e0a520047815a8011e14d60047802b8011e07060047826e8011e01c2004781758011e0e06004785678011e14ea00478180808da00870c390021c0d7c008703630021c08a40087022b0021c061c008707a50021c2d3400870a570021c1a3c008703450021c0d24008703810021c062c008706670021c1b44008702e30021c057c0087034d0021c0d84008703350021c0cdc0087034f0021c0ae4008701ef0021c0fdc00870ac70021c0bb4008701170021c015c0087078700a4400ae1872002b81af800ae06c6002b81b0800ae0016002b819a800ae066e002b8109800ae1996002b85a6800ae14ae002b8347800ae0452002b815c800ae00560043823d8010e0702004383b28010e0c26004383a78010e0692004381d58010e0a0a004384058010e068a004382558010e00aa004381ae8010e19da0043867c8010e11220043823c8010e08ee004386518010e009a004382768010e172a085c8015c30e40057035f0015c0d840057000b0015c0cd4005703370015c1684005702130015c08a4005701ef0015c2d3400570a570015c00ac008700430023c0274008f05610023c011c009f034d0027c0d24009f03450027c179c009f000f0027c013c00ef00b7003bc012400ef0333003bc1c0400ef0559003bc017400ef055d003bc27240979004f80158013e008e004f81a68013e0692004f81a28013e0bce004f861c8013e06be004f81b08013e0086004f804e8013e0016004f819a8013e066e004f82d08013e0426004f81148013e14ae004f81ae8013e12da004f82558013e193a004f81d58013e08fe004f86398013e00ba004f806e8013e0666004f802283372008f0c390023c0d7c008f000b0023c1684008f03610023c084c008f002b0023c010c008f05610023c0274008f022b0023c0c74008f03350023c0cdc008f0b4d0023c295c008f068f0023c0d3c008f034b0023c0d1c008f02290023c184c008f074f0023c0eac008f04f90023c13ec008f04fd0023c12ac008f035d0023c2244008f004d0023c0124008f0a8f0023c179c008f05e10023c0d04008f06690023c33d4008f0c9d0023c0374008f04dd0023c1394008f09cb0023c0edc008f04e901274010e1872004381af8010e06c2004380058010e0b42004381c98010e098e0043819a8010e066e004386658010e04520043852b8010e0a0a004382978010e0c26004381a68010e0692004381a28010e15fe004382f38010e18e6004380248010e00ba03328015c30e40057035f0015c0d8c005703610015c08ac005702290015c002c0057018b0015c061c005705a10015c084c005702b90015c295c0057002b0021c0274008705610021c011c008701650021c010c009f004f003bc323400ef0077003fc0d3400ff0349003fc0d1400ff05ed003fc0ad400ff029d003fc1a4400ff0057003fc018400ff005d003fc038400ff0cd9003fc139400ff0c2b003fc002400ff00810200401de1872007781af801de045600778114801de0016007780c5801de030e007780f7801de06c600778023801de02ca00778021801de191a0077821e801de03f6007782d0801de06c200778109801de0056007782b0801de013a00778190801de169a0077852b801de0d1e007781a7801de057200778309801de075600778677801de09560077802a801de068a007781c4801de19ce007781b2801de056e0077867b801de01c20056802ac30e400ab035f002ac0cd400ab0337002ac28cc00ab0613002ac0d8400ab02b9002ac295c00ab05ed002ac20ec00ab02b5002ac130c00ab0ca5002ac017400ad004d852b801360e02004d82ac8140a00870c390021c0d7c008703630021c08a40087022b0021c002c008701870021c062c008700470021c0594008708010021c1684008703610021c084c0087002b0021c15840087009d0021c1e94008706710021c332c008701ef0021c2d3400870a570021c00f4008703f70021c0d740087011b0021c0f7c008701ed0021c0484008705df0021c1e8c0087004d0021c0d34008700530021c010c00ab0cef002ac248418010053823c8014e05c6005381768014e025601488026c30e4009b035f0026c0d84009b03350026c0cdc009b02b90026c295c009b06130026c1d3c009b0ac70026c13b4009b05070026c121c009b00570026c02a4009b02ab02e44011e1872004781af8011e0016004782d08011e06c2004781098011e0056004782b08011e066a0047819b8011e04520047852b8011e009a004780278011e00a6004781a68011e08ee0047802380156139a0055867d801560022005581998015606de005582ae811d200a7002b0029c013400a7004f0029c30e400a7035f0029c002c00a705a10029c0d8400a702130029c158400a7009d0029c0d8c00a7022b0029c08a400a7018b0029c061c00a703350029c0cdc00a70b4d0029c295c00a7068f0029c0d3c00a702b90029c184c00a70cef0029c33e400a704850029c0e1c00a701610029c0b8c00a703450029c323400a7083b0029c17b400a70c9d0029c0ad400a703b10029c33cc00ad004f861c8013e06be004f81b18013e06c2004f81158013e0452004f80058013e0316004f80c38013e066a004f819b8013e0572004f852b8013e06ba004f84b68013e0956004f81d58013e0c26004f86398013e069a004f802e8013e0692004f81998013e00ae004f81a28013e0402004f815a8013e191a05ec8026c30e4009b035f0026c0d84009b009d0026c002c009b05a10026c084c009b0ccb0026c295c009b003d0026c0d74009b004d0027c0d34009f04770027c011c009f0cfb0027c24841801004d861c8013606be004d81b080136013a004d81b180136169a004d852b801360d1e004d81a7801360452004d8309801360e9e004d867c8013609da004d828380136070e004d81a28328a007b04ab001ec0eac1931) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4c70015c08ac0057031f0015c0c74005703350015c0cdc00570ccb0015c08a4005702b90015c07bc00570b4d0015c295c005703610015c00ac008702270021c27cc0087086d0021c1f7c008708650021c0d740087096d0021c2764008704ab0021c0eac008706130021c22840087034d0021c11ec008703490021c21ac008703fd0021c0d140087033b0021c083c008705f50021c17b4008701ff0021c0be4008702ef0021c31cc0087029d0021c11fc008704790021c006c008700150021c1094162d002b861c800ae06be002b81b0800ae0452002b8115800ae0016002b80c3800ae066a002b819b800ae0426002b8665800ae169a002b852b800ae0d1e002b81a7800ae0696002b81a3800ae0572002b80158010e0bea004381a28010e0692004381a68010e0c26004383a78010e1466004381d58010e0a0a004384058010e102a004382558010e06ba004386768010e19f6004384488010e077a004381c38010e008e00438021801260a560049840b801260092004f81998013e00c6051e8021c30e400870b4d0021c295c0087035f0021c1a3c008703450021c0d24008703810021c057c008703630021c08ac008702290021c062c008701870021c323400850047861c8011e169a0047852b8011e06be004783478011e0056004782fa8011e068a004781a48011e07020047815c8011e06c2004786658011e0016004781a68011e0c26004782828011e0426004784058011e0e9e004781d58011e0956) (ReplayFast.packedGroup 0 0x15c30e40057035f0015c002c005705a10015c0e4c0057))))
def a5 : List (Nat × Nat) := [(21,0xfe060010406001d), (30,0x1da838a0fe072838010004f018008003a011), (38,0xd620c003f81c40c805e028010407c030), (41,0x31a02f81760af04c825810e036)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4982978012612c600498522801260c260049845080126096e004984a580126069a004981a480126068a0049857f801260bce0049868d8012618e6004982618012613c20049815880126056e0049815980126137a00498254801260b5e004981b28012603d604ca8023c010c008f002b0023c002c008f0b4d0023c295c008f0c390023c0d7c008f068f0023c0ae4008f00470024c027400930049002ac11ec00ab0381002ac184c00ab0349002ac0eac00ab0d1f002ac038c00ab04ab002ac017400ab035d002ac252c067d0049802180126008e0049804e801261872004981af801260016004982d0801260426004982b080126005600498115801260452004980c580126030e0049819a80126066e004985a68012614ae0049834780126069e0049815c8012603de004980248015612960055802a801fe1a3e007f802d801fe1a3a007f802e801fe138a007f8071801fe09da007f869680e1a00ab002b002ac012400ab094b002ac011c00ab0043002ac30e400ab035f002ac08ac00ab0229002ac002c00ab018b002ac061c00ab0613002ac0d3400ab004f002ac34b400ab0d0b002ac343408ed004f80058013e1872004f81af8013e0c26004f81a68013e0086004f804e8013e0b42004f81098013e0ac2004f80158013e0456004f818f8013e063a004f81148013e030e004f819a8013e066e004f86658013e0572004f80f78013e14ae004f801e8013e0ea2004f81b28013e056e004f802d8013e1a12004f80708339200930c390024c0d7c0093000b0024c1684009300430024c084c009300470024c15840093002b0024c08ac009302290024c062c009301870024c332c00930a570024c0d74009304ab0024c00f4009303ab0024c2abc00930d2d0024c184c00930d130024c0d340691004780218011e00560047861c8011e06be004780058011e0b42004781c98011e098e0047819a8011e066e004786658011e04520047815c8011e03de0047852b8011e0a0a004782978011e12c6004783098011e1142004784a58011e069a0047823d8011e0692004781a28011e15fe004785b28011e09860047802e8011e1a320047846b8011e03fe004781588011e0566004782f68011e08f20047862e811fa0087002b0021c30e40087035f0021c002c008703350021c0cdc00870b4d0021c295c0087068f0021c2654008709bf0021c010c008f00470024c11ec009303810024c2a6c009302650024c0934009306130024c0d24009300a30024c0154009303450024c02cc0093083b068d4011e00860047861c8011e06be004780058011e066a004784df8011e08ea004784ca8011e0056004781158011e0452004780c58011e066e004781098011e19960047815c8011e03de0047852b8011e05fa0047802380126069a004981a480126068a004982f3801260092004f84a58013e009e007f8557801fe00ee007f81b7801fe04ea007f8405801fe056e007f802d801fe01da007f8081801fe01be007f823c801fe1562007f8174801fe02a2007f8171801fe1a02007f827f801fe14ea007f823b801fe12ea007f814a801fe018a047e803bc30e400ef035f003bc08ac00ef002b003bc332c00ef000b003bc2abc00ef094b003bc0d2400ef0337003bc0ae400ef01ef003bc2d3400ef0a57003bc028c00ef0055003bc27ac00ef0481003bc033c00ef06f1003bc01dc00ff070b003fc0aa40eb10077861c801de06be00778115801de063e0077818e801de066a0077819b801de0b4200778109801de0ac6007782ec801de06b6007782a7801de03b60077810780ff200ab00a3002ac0d2400ab002b002ac30e400ab035f002ac002c00ab0335002ac0cdc00ab05a1002ac295c00ab091d002ac11dc00ab000d002ac249400ab0971002ac0acc11a9004f80158013e008e004f81a68013e0092004f84a58013e0692004f817e8013e0086004f861c8013e06be004f84ca8013e0016004f819a8013e066e004f82d08013e1996004f815c8013e03de004f85a68013e14ae004f848f8013e009e005581d58015609da00558255801561432005584e28015616ba03648027c30e4009f035f0027c2654009f03450027c179c009f03350027c26fc009f04750027c1684009f03930027c0cdc009f02130027c0ae4009f01ef0027c295c009f09210027c2284009f036f0027c318c009f00a30027c24b4009f0bd10027c0dfc009f09d50027c0764009f04ab0027c346c009f02b701b2401261872004981af80126132a004981a480126068a004982f3801260086004984df80126005600498005801260b42004981c980126098e0049819a80126066e004986658012604560049815c8012603de004985a68012614ae004984b68012604ee004983168012600120049805180126078e004982028012600ba004980248013e155e004f835a8013e056e004f802d8013e12ee05f88024c26fc009302770024c26540093091f0024c218404fd004780218011e1872004781af8011e137e004784ca8011e0056004781158011e00160047818d8011e063a004781148011e0316004780c38011e066a0047819b8011e0426004786658011e169a0047852b8011e0d1e004781a78011e0696004781a38011e0572004783098011e1466004783a48011e06d20047834b8011e07560047827c8011e09f6004782418011e09ce004782558011e0146004784ce8011e06ba0047868b8011e056e0047802d8011e124a004780318011e01c20047862a8011e19ee0c868021c30e40087035f0021c26fc008709950021c00ac0087000b0021c1684008703930021c131c008703350021c0cdc008702130021c332c0087022b0021c08a4008702b90021c295c0087062f0021c14140087052f0021c183c008702510021c184c008709210021c22840087094b0021c138c008700090021c24b40087034d0021c0dfc008703490021c2abc008703450021c1ab400870aff0021c0adc008703c70021c016c0087005d0021c018c008704070021c103c008704110021c005c1195) (ReplayFast.packedGroup 3 0x3d81a6800f608f6003d81a4800f6068a003d82f3800f6001e003d8467800f6007a004f84a58013e009e0055803b8015606de0055823a8015618b60055838c8015601ba040a801ec002c007b0c39001ec0d7c007b0613001ec0d34007b0349001ec010c007b0049001ec0274007b05a1001ec084c007b0561001ec00ac007b0335001ec0cdc007b0ccb001ec08ac007b0229001ec295c007b035d001ec25b4007b003d002ac31cc00ab0aaf002ac037400ab09d1002ac2b4c11a9004980238012600560049861c8012606be004981148012604560049802180126045a00498005801260b42004981c980126098e0049819a80126066e004981098012619960049852b801260a0a004983a9801261836))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc390023c0d7c008f022b0023c002c008f031f0023c0c74008f02290023c061c008f03370023c332c008f01ef0023c295c008f0aaf03a8400f60086003d8024800f6013a003d861c800f606be003d8005800f60b42003d8109800f60ac2003d8023800f60056003d8114800f60456003d8116800f6066a003d819b800f614ae003d8309800f61242) (ReplayFast.packedGroup 0 0x23c00ac008f))))
def a6 : List (Nat × Nat) := [(30,0x1ac01fc08002080c003a011), (33,0x3f810004e02080c003a011), (35,0xed60fe07c810406001d), (36,0x3f810007002080c003a011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4380608010e16c2004384c48010e00ae0043857f8010e0d4e004380ff8010e05620043815b8010e0566004381a28010e008a004381b28010e0706004381c48010e070e004380da81b120073000b001cc30e40073035f001cc0d8c00730579001cc1ebc00730591001cc1eac00730361001cc2d3400730a57001cc1a3c0073034f001cc08ac007303a7001cc00e4008701d30021c2d0c008709890021c0804008701670021c053c00870b250021c0ccc0087005d0021c010c008f03450023c3194008f001101c34010e1872004381af8010e06c20043852b8010e06660043802e8010e16c6004380768010e00c60043810e8010e0016004380e98010e06c6004382bc8010e0f5e004381a88010e06a6004382d18010e0452004380f78010e169a004381a18010e0bce004384e48010e106e004380078010e0b760043826d8010e06de004383288010e0cd2004382598010e00e6004382918010e06f6004385a08010e0936004380d781f2a0073000b001cc30e40073035f001cc0d8c00730579001cc1ebc00730583001cc00e4008703450021c00f4008702010021c2624008701c90021c1a840069003d861c800f606be003d81b0800f60bce003d8536800f6001e003d815c800f603de003d852b800f60666003d8031800f615da003d8625817020073000b001cc30e40073035f001cc0d8c00730579001cc1ebc00730361001cc168c00730591001cc1eac00730b4d001cc295c0073068f001cc0d3c0073034b001cc0ae400730039001ec0804007b0989001ec0724007b06a1001ec00d4007b003d0021c0d6c008703650021c0adc008700570021c18cc008700430023c0e1c008f0667065c4010e01820043861c8010e06be0043852b8010e008a004380088010e0be2004384e78010e014e0bb2801ec0d44007b0353001ec0e4c007b0c39001ec0d7c007b0591001ec0d8c007b0361001ec002c007b0b4d001ec295c007b068f001ec0d3c007b034b001ec0d1c007b02b9001ec12ac007b0b9d001ec0dfc007b00c1001ec2d84007b0057001ec2e24007b02b1001ec0acc007b0045001ec0e24007b0383001ec0e1c007b01410543400e600160039861c800e606be003981b1800e60af2003983d7800e60f56003981b0800e6044a003985a6800e614ae00398347800e6069e00398115800e6066600398659800e600ba00398255800e60072003d81b2800f60d42003d859b800f60fa2003d852d800f6164a003d81c3800f60fda003d8008800f618ca0ba4801cc30e40073035f001cc0d8400730a57001cc0ccc0073005d001cc2d8c007300c1001cc168c00730363001cc00e4007b0c65001ec003c007b008d001ec17c4007b0b71058d400e606a2003981a9800e61872003981af800e603de003985a6800e614ae003984e482c7200570c390015c0d7c0057072f0015c0d64005705910015c15e4005703630015c002c00570b4d0015c295c0057068f0015c0d3c0057034b0015c0d1c005702b90015c05a40057002b001cc18bc00730037001cc323400730abb001cc1f8c00730525001cc1ab4007302b7001cc015c00730633001cc322c0cf500378005800de02d20037861c800de06be003782c8800de0af2003781b1800de154600378338800de03de003785a6800de07ee0037808d800de0842003780f6800de02420037801b800e6041607a28015c002c00570c390015c0d7c005703630015c15e400570a790015c074c005701c90015c1a84005700350015c0d14005702b90015c30e400570b4d0015c295c0057035f0015c1a3c0057034f0015c0d2c0057000b0015c05a4005703630015c1eac005705790015c29e4005701d30015c1644005706710015c2a8c005701ef0015c0fdc0057011b0015c1084005701ed0015c0484005707a30015c082c005700370015c12ac005701c90015c1a84005700350015c0d94005702b70015c015c00570cb90015c00ac00730387001cc163c0073003f001cc0b8c007302ed02cc400de06a2003781a9800de07260037861c800de06be003781b0800de0b460037815c800de14ae003785ce800de0ec2003781bf800de018200378058800de01520037802b800de055605c8801ac30e4006b035f001ac0d84006b02b9001ac295c006b0c95001ac2e94006b0365001ac0adc00ad002b8005800ae1872002b81af800ae06c6002b82bc800ae14f2002b8350800ae0392002b80e9800ae02d2002b82c8800ae0ce2002b83d5800ae06c2002b85a6800ae14ae002b8347800ae069e002b81a5800ae0572002b8199800ae1966002b802e800ae174a002b8255800ae1972002b8632800ae002203868005c2d3400170a570005c30e40017035f0005c1a3c0017034f0005c0d2c0017022b0005c332c0017000b0015c0c74005703210015c00ac006b01fd001ac00cc006b05f5001ac0d14006b0349001ac0d34006b0381001ac184c006b0505001ac1d7c006b06c303ae400ce06be00338115800ce063a0033801c800ce00660035801a800de006e003d8282800f60c26003d81a6800f609ae047a8015c30e40057035f0015c002c005705a10015c0e4c005704c70015c332c0057022b0015c00ac007b003d0021c089c0087086d0021c22e4008709a90432400f60056003d861c800f606be003d8114800f60456003d8005800f6030e003d8109800f61996003d85a6800f614ae003d8347800f6069e003d81a5800f6068e003d815c800f6007a004382fa8010e068a004381a48010e069a004383098010e0e9e004381d58010e0a0a004384058010e0956004381ae8010e008e004384a58010e06ca0043840f8010e056e004381168010e00b6004384ca8010e0206004382958010e09fe065c801ec00ac007b0c39001ec0d7c007b0229001ec08ac007b000b001ec061c007b0ccb001ec0ae4007b0a57001ec010c007b022d001ec0124007b009d001ec00f4009f03ab0027c12ac009f035d0027c252c009f00470027c207c009f03650027c0d34009f02b70027c0d24009f005b0027c017401c5) (ReplayFast.packedGroup 3 0x62f0023c12b4008f0c390023c0d7c008f05790023c160c008f03710023c0d84008f05a30023c166c008f03630023c002c008f0b4d0023c295c008f068f0023c0d3c008f034b0023c0ae4008f01ef0023c0ccc008f0aef0023c0174008f00630023c0d14008f0b630023c1a9c008f000f0023c170c008f05cd0023c1b4c008f040f0023c1ca4008f05f70023c0e14008f00190023c0e24008f05330023c0dcc008f01630023c228c0f41004381a88010e06a6004380158010e0072004383a98010e0c5e004381c98010e00160043861c8010e06be004381b18010e0af2004383d78010e06c2004385a68010e14ae004383478010e069e004381a58010e0572004386598010e173a004381bf8010e0402))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b852b800ae0d1e002b81a7800ae0572002b8015800e60072004380218011e008e00498100801260fc60049835680126056e0049802b801260c660049802e8012615fe0049835380126068a0049800780126008a00498369801261402004981c3801260cce08028023c0d44008f03530023c0e4c008f002b0023c00e4008f0c1b0023c1324008f) (ReplayFast.packedGroup 1 0xae1872002b81af800ae0e5e002b81ac800ae06a2002b81a9800ae06c2002b82d1800ae0b22002b82bc800ae06c6002b8005800ae169a))))
def a7 : List (Nat × Nat) := [(5,0x3f808201d), (21,0x1ac0cba0e406002ec10007002080c003a011), (25,0x1e00e502080e8062011), (26,0x1974ba00fc07c038018008002080c003a011), (27,0x3811ac0cba0e006002ec13e08002080c003a011), (30,0x32e97401c00c004f02000a804101f00c003a011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4983f2801260236004982cc80126028e004981e5801260f46004980e1801260f4200498090801260322004985fa8012607da0049823180f82008f034d0023c0d24008f03450023c30e4008f035f0023c0d84008f02290023c0ae4008f0a570023c0184008f005d0023c0304008f00470024c122c009304630024c0f3400930c730024c20dc009309d50024c0d940093035b0024c301400930b5b0024c1484173d004780338011e00c2004780058011e18720047823d8011e02d2004781a68011e0692004781a28011e06be004781b18011e06c20047815c8011e03de004785a68011e14ae004783388011e1546004781fb8011e0236004782108011e03da004780908011e0bbe0047808f8011e0f46004780f08011e041600478023801261a52004982408012619620049825d801260ada0049801f801260c720049817681662008f00610023c1164008f005d0023c08a4008f04df0023c0dac008f06250023c12e4008f04d90023c1234008f04c10023c1614008f03930023c0a7c008f009b0023c1e2c008f037f0023c0d6c095500398005800e618720039823d800e602d2003981af800e606c6003980d1800e6069a003981a4800e6068a00398115800e604520039815c800e614ae003980c4800e60ce20039801c8011e00ae004781588011e05660047815a8011e08f20047823f8011e0bda004781718011e099e004783718177a00730c39001cc0d7c00730229001cc08ac00730185001cc0d8400730183001cc290c0073034d001cc0d2400730345001cc11ec0073000b001cc0d8c007307ab001cc0ae400730a57001cc01840073005d001cc019c00730c73001cc34a400730481001cc32c4007304bb001cc165c00730011001cc1fbc007305cd001cc16740073047f001cc000c189900358005800d618720035823d800d602d2003581a6800d60692003581a2800d606be003581b1800d60f56003581b0800d605720035852b800d6066600358030800d600ba00358033800d600d20035801a800e614f2003980e4800e60072004786948011e0902004786588011e08ee004780088011e1622004782e68011e0086004782458011e08c6004785cf820320087034d0021c11dc0087000b0021c30e40087047b0021c05a4008703490021c310c187d00398005800e61872003981af800e606c60039823d800e60f560039801a800e614f2003980e4800e614ae00398199800e600ba00398030800e602d2003981a6800e60692003981b0800e604520039815c800e603de003985a6800e609be003982a3800e6118200398668800e60b9a00398624800e60ce200398551800e607ee0039808d800e60842003980f6800e60242003982ef800e6023e003983d1800e603c2003981b5800e60416003980c7800e60c4a00398246800e6187a003982c2800e6053e0039823b800e60f160039864b800e606b604aa801ac295c006b0333001ac019c006b005d001ac0184006b000b001ac30e4006b047b001ac05a4006b035f001ac0d8c006b01a3001ac0d34006b0349001ac0d14006b0361001ac08ac006b0229001ac0ae4006b0189001ac16d4006b030b001ac0614006b0183001ac0c44006b0671001ac290c006b0c73001ac28e4006b0d29001ac2dc4006b0481001ac3134006b04bb001ac0044006b0509001ac1944006b0513001ac17b4006b01e3001ac11fc006b0689001ac046c006b02f701ee400ae1872002b81af800ae06c6002b81b0800ae0016002b85a6800ae14ae002b8347800ae0572002b80f7800ae06a2002b82bc800ae0b36002b82c1800ae06a6002b81c9800ae0056003581c0800d60692003581a2800d600720035801a8010e0c5e004383a98010e04ae0043857f8010e15de004385b08010e0c66004381008010e06fe0043815b8010e0fc60364801ac30e4006b035f001ac0d84006b0b4d001ac295c006b068f001ac0e04006b0349001ac0d14006b05e7001ac003c006b000b001ac0d8c006b0579001ac1ebc006b0583001ac1644006b07ab001ac08ac006b03a7001ac00d4008701d30021c010c008f02010023c256c12b10043861c8010e06be004381b08010e0b46004382c88010e0af2004381158010e14ae004381998010e178a0043802e8010e08fe004383698010e188a0480801ac30e4006b0b4d001ac295c006b035f001ac1a3c006b0381001ac0d24006b0345001ac002c006b0363001ac1ebc006b07ab001ac0d3c006b003d001ac0804006b077d001ac2564006b095b001ac2954006b01c9001a400e61872003985a6800e614ae003981af800e60d1e00398015800e60702003981a4800e6068a003981a8800e606a6003981c9800e60016003981b1800e60af2003983d7800e60f56003981b0800e60072004383178010e0ea60043857f8010e16c2004383198010e06fe004381588010e056e0043823c8010e06ca004380e782f0200730c39001cc2d3400730a57001cc0d7c0073068f001cc0e0400730349001cc0d140073000b001cc0d8c00730579001cc1ebc00730591001cc1eac0073022b001cc0ae4007303a7001cc00e4008701d30021c2f2400870c330021c2f04008705ed0021c1634008702b50021c235c00870c670319400e61872003981af800e60b22003982bc800e606c600398115800e6074e00398338800e6169a0039852b800e60d1e003981c0800e60692003981a2800e60016003983d7800e60f56003980f7800e60072004381008010e1012004381fb8010e0236004382108010e0c4e004380ca8010e0e82004380e48010e0d420034801cc0d2400730345001cc30e40073035f001cc169c00730591001cc15e400730363001cc0d840073000b001cc08ac00730229001cc0ae400730a57001cc0ccc00730cb3001cc01840073005d001cc019400730067001cc01a40073006b001cc2e9400730521001cc2d8c007301c9001cc2f3400730bbd001cc179400730b01001cc2d3c007308c7001cc11dc00730479001cc0d04007307b3001cc31a40073060b001cc0ac40d0d) (ReplayFast.packedGroup 3 0x39823d800e602d2003981a6800e60692003981b1800e60f5600398115800e604520039852b800e60412003980c4800e60b6a003980c2800e60306003984fe800e6110e00398450800e6098600398639800e619b60039824b800e610c20039802e800e608ee00398549800e604c60039801f80cca006b0c39001ac11ec006b035f001ac0d8c006b000b001ac08ac006b0035001cc074c00730453053c400d600160035861c800d608f6003580b4800d606be003581b1800d60346003581a6800d60692003581a2800d60f560035815c800d603de0035852b800d6006a0039801c8011e14f2004780e48011e0d42004780238012600ae004980ff8012605620049815a8012608f2004982f68012605c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3490023c0d14008f03630023c1eac008f02290023c0ae4008f00430023c07ec008f0cdb0023c2bfc008f06a50023c34a4008f0cd70023c2dc4008f04810023c0234008f05f70023c1364008f01330023c22fc008f04e10023c2d5c008f00710023c07d409450039861c800e606be003981b0800e600560039801a800e6174e00398317800e60016) (ReplayFast.packedGroup 1 0x23c295c008f03330023c0304008f00670023c0194008f005d0023c0184008f0c390023c0d7c008f03610023c2e9c008f000b0023c11ec008f01690023c0d34008f))))
def a8 : List (Nat × Nat) := [(21,0xd6065d072030010007002080c003a011), (26,0x1ac0cb80f1072030013e08002080c003a011), (28,0x35803901c00d5060027c10007002080c003a011), (33,0xcb814107203801a80cf057027c10804101f00c003a011), (35,0x19701e00e4070035018009f04202000e004101f00c003a011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3630054c0d84015302290054c2aec015305250054c029c015301ed0054c005c01530b070054c0dac015304790054c04d401530cc50054c1654015305c30054c0884086100a782078029e0a6a05c28040c295c010303330040c018c0103005d0040c18bc01030c390040c0d7c010303610040c003c010302290040c2e9c0103088d0040c1674010304050040c12a40103040f0040c001401030c4b0040c1a941195003981a4800e600160039861c800e606be003981b1800e60f5600398115800e6007200818100802060bf2008182fd802061962008180408029e15ce00a780a0831d201030c390040c002c0103035f0040c0d8c010307ab0040c32c4010304810040c001c010301ef0040c2d3401030b030040c0f6c010303610040c0d14010305e70040c003c0103022b0040c08a4010302b90040c295c010300610040c0174010300630040c019c010309c90040c2304010306230040c1b4c010304950040c34a401030c490040c081c010300850040c078c010306670040c1f0c0103047f0040c283c010302a50040c13ac010302ed0040c2c7c01030a97034a400e61872003981af800e606c2003981a4800e6068a003982f3800e6001e00398005800e606c6003983d5800e6169a0039852b800e60d1e003981a7800e6045600398114800e60572003980f7800e6066600398030800e600ba00398031800e600ca00398033800e600d200398035800e6139200398460800e60b760039803f800e618de0039826f800e6090200398626800e618920039801c80206074e008180e98020616060081852880206188a0081850d82c5200ff0349003fc0d1400ff0d29003fc19a400ff0481003fc0d0400ff05e5003fc1e5400ff0477003fc059c19610039852b800e6066600398031800e600ba003981a4800e6068a0039861c800e606be003981b1800e606c200398115800e6045200398637800e609be00398240800e618920039817f800e60072007f864e801fe00ee007f823f801fe18da05ec801cc30e40073035f001cc0d8c00730361001cc0214188d00358015800d6069a003581a4800d6068a0035861c800d608f600358005800d606be003581b1800d60f560035815c800d614ae003580b4800d6006a0039801c801fe00fe008180408029e157600a783f18029e014e00a9802b802a6056200a9815b802a6056a00a9823c802a6048a00a9809181f92014f000b0053c05a4014f0c390053c0d7c014f03630053c2d34014f0a570053c1a3c014f034f0053c0d2c014f03470053c0184014f005f0053c029c015309f90054c2bfc015306b10054c275c01530c8d0054c0adc0153067b0054c0a7401530a0d0054c1adc09b100a7802f8029e00ba00a780308029e0c5e00a780058029e02d200a7861c8029e06be00a781b18029e034600a781b08029e045200a7815c8029e03de00a7852b8029e09be00a782a38029e118200a782e68029e19a200a786248029e0ea600a783388029e191a00a781b28029e0bda00a7815b8029e053a00a780488029e07be00a780f58029e144600a782018029e053200a783ad8124a012301ed0048c047c0123048d01b5402060016008180b480206068a0081861c8020606be008181b0802060456008181148020605720081852b8020603120081818580206030a008180c18020613fa008180238020614860081802e8020619b60081802b802060b2e0081815a802060f8e05ec803fc00e400ff002b003fc00d400ff000b003fc30e400ff047b003fc05a400ff034d003fc0d2400ff0345003fc0d7c00ff0363003fc0d8400ff0b4d003fc295c00ff068f003fc0d3c00ff034b003fc0d1c00ff0229003fc07bc00ff0333003fc017400ff005f003fc03dc00ff0047003fc2aec00ff07e3003fc01fc010309f90040c2bfc010306b10040c275c01030c8d0040c0adc010302d50040c19ec01030a590040c0a7401030a0d026c401fe14ae007f861c801fe06be007f81b0801fe0666007f802e801fe008e007f802f801fe00c2007f8317801fe0016007f823d801fe02d2007f80f8801fe069a007f81a4801fe068a007f81b1801fe0452007f815c801fe03de007f85a6801fe09a6007f826f801fe0a8e007f82e6801fe19a2007f8624801fe095a007f83a9801fe191a007f81b2801fe0bda007f815b801fe053a007f803b801fe010e007f853b801fe08ee007f803f802060ede00818213802060e2e00818312802060eb60081843d80206057a046a803fc0d3400ff0349003fc0d1400ff05ed003fc30e400ff035f003fc0d8c00ff0671003fc017c00ff005d003fc018400ff000b003fc11ec00ff0169003fc068c00ff0361003fc0ae400ff01ef003fc2d3400ff0a57003fc0b8c00ff0c9b003fc120400ff0c27003fc04cc00ff06dd003fc047c00ff092f05ab401de09820077800283032008f022b0023c08a4008f01850023c060c008f09fd0639400e600560039801a800e600160039861c800e608f6003980b4800e6069a003981a4800e6068a003981af800e606c6003983d5800e605720039852b800e600720047853c8011e008e00778027801de00aa0077802b801de03fe00778158801de05660077815a801de08f20077823f801de0bda00778171801de0252007783f2801de02360148802ac07ec00ab0c39002ac0d7c00ab0361002ac2e9c00ab034d002ac0d2400ab047b002ac08a400ab0a57002ac017400ab0055003bc130400ef0cdb003bc137c00ef000906244015601820055802e801561872005581af8015606c2005585d380156069a005581a480156068a0055823d8015606c6005580058015614ae0055860f8015615fe005583528015619ae0055804680156065a0055867180156015a0055835680156038e05248027c002c009f0c390027c11ec009f01690027c0d34009f035f0027c2a4c0ad90049831281302008f00390023c00ac008f00350023c30e4008f035f0023c0d84008f02290023c295c008f03330023c0174008f00470024c118c009303cd0024c27e418e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x390040c0d7c010303610040c0d24010303450040c179c0103000f0040c295c010303330040c0174010300630040c16ec010300810054c2bfc01530b990054c281419ad0081801580206069a008181a480206068a0081801a802060bce0081861c8020608f60081801c8020606be0081852b8020606c2008181998020600ba00818023802060c9600818040802a6001e00a98114802a6118200a985a6802a603de00a984e4802a600c600a981b1802a6001600a9815c802a618de00a98668802a609be00a98240802a6189200a98054802c602ce00b180b1802c608ee00b1823c802c6198a00b18042802c601160ccc8054c0e4c015304c70054c03dc015300630054c01840153062f0054c0d7c0153) (ReplayFast.packedGroup 2 0x58c0d8c016307ab0058c08ac016308490058c2b94016306670058c02a4016304810058c0fc4016300070058c04a4016302eb0058c271c01630adb0182402a605c600a98099802a60dba00a985ab802a6025a07a08040c00ac0103034d0040c30e40103047b0040c00d40103))))
def a9 : List (Nat × Nat) := [(26,0xd600e4060027c10007002080c003a011), (28,0x35818d01e20e406002ec13c08002080c003a011), (35,0x1ac038a11007803540e004f018008003a011), (36,0xaa8110028013c08a0300100074022006), (39,0xcb80f007203801800ae04f810407e01d), (42,0x358197028210107803b81c00c005f02bc10007002080c003a011), (59,0xaa8110028013c08a0300100074032011), (63,0xc6855509704b02380ff07883b817603e01e00e806002000f8074024011), (64,0xd600e406002000e004101f00c003a011), (72,0x2aa047017609f04d821007802000e8050022004), (83,0x3811abc23c11c03e813c07c02000f807403400e), (84,0x38a0ff072033c17c0bb05b82bc15a084), (88,0x2fc07142580ff07803901c20d406002f81760b7057824010803c01b00c003a011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3630058c0d840163000b0058c08a40163005d0058c2e94016305470058c137c016301c90058c1b64016305cd0618400d600560035861c800d6169a0035852b800d606be00358347800d60102003581c0800d60692003581a2800d610760035823d800d60a0a00358005800d606c6003583d5800d606c200358115800d6045200358199800d6006a00b180588039e00ba00e780318039e00ca00e780cb8039e08a600e7864f8039e0a8e00e784608039e01ce00e982f3803a618de00e98240803a614a200e98228803a6188a00e9823b803a6042a00e9823f803a60d8200e9864e803a6074200e98042803a6002e040e8073c295c01cf0c390073c0d7c01cf03610073c020401cf047b0073c00ac01cf0b4d0073c1a3c01cf03810073c0d2401cf03450073c20ec01cf03330073c017401cf0c9f0073c08ac01cf03630073c002c01cf05050073c02c401cf04530073c068401cf01970073c019401cf00350073c13ec01cf05e50073c0d0401cf03ab0073c12ac01cf04fd0073c1eac01cf02290073c328401cf0bc10073c30cc01cf04790073c11dc01cf0c3b0073c120401cf0c450073c11fc01cf05690073c15ac148d0081801580206075600818255802060a0a0081861c8020606be008181b18020606c200818005802060456008181148020614ae008180408039e040200e780598039e06b600e7806c8039e09da00e7806f8039e01360b9a806fc02b401bf000b006fc089401bf0c39006fc0d7c01bf0229006fc0ae401bf0a57006fc02ec01bf00c1006fc03ec01bf05bd006fc015c01bf02ab006fc0ab401bf0c0f006fc1b8401bf0423006fc0e6401bf041d006fc0b0401bf0007006fc0b3401bf038f006fc03cc07c900d980d08036603a600d9822982622016701c90059c06ec0167044f036c400e6007200b380e9802ca016f000b005bc30e4016f035f005bc08ac016f01ff005bc0adc016f0365005bc1a84016f06ed005bc0f3c016f0657005bc06fc0f8100b381b0802ce007200b380e482e820103002b0040c141401030c390040c0d7c010303630040c0d840103000b0040c08ac010302290040c0ae401030a570040c0ccc0103005d0040c02040167034d0059c0d24016703450059c20ec016705470059c2304016700b10059c074c01670b030059c114c01670a790059c0684016704790059c2624016705e70059c3314016701670059c02140167008b0059c333408ed00b181a2802c6107600b1852b802c6066600b18060802c600ba00b1861c802c606be00b181b0802c6045200b18276802c6013600b1855a802c6193a00b1803b802c617ee00b185cd802c6041a00b1823f802c60bda00b18350802c6064e00b1817d8175a01030a570040c0ccc010300c10040c01a4010300630040c01740103002b0040c1414010304f90040c30e40103035f0040c0d8c010303610040c002c01030b4d0040c1a3c0103034f0040c08ac010302290040c0ae4010300350040c00e4010300470040c068401030b030040c114c010309890040c059c010300810058c0d140163083b0058c179c01630a5d0058c327c016305470058c31bc016305ed0058c2304016304810058c31b40163047f0058c3274016300850058c021c01630cc50058c12a40163040f0058c239c09090081861c8020606be008181b08020600560081828280206006a008180058020606c600818023802060342008183d58020614ae008181998020601820081801c80206045600818229802061312008180b38020616060081859280206043a008180cb8020600d6008180348020600ca008180318020600ba0081827d8020609f2008185a6802060d1e008181a7802060696008181a3802060712008181c380206002200818040802c60cd200b181a0802c60bc200b1800c802c6161200b1805a802c6002604a8800cc20ec00330a57000cc30e40033035f000cc08a400330361000cc0044003308c1000cc0ac40033000b000cc0d8c003307ab000cc2d340033068f000cc0d3c0033034b000cc08ac003300190058c1b4c016303850058c114401630c450058c0854016304f30058c18ec016302a7001d40066107600198008800660ba60019827e8006609f2001981d5800660696001981a380066010a0019839d800660c3a0019834f800660952001982798006617520019800c802c6002600b18636802c6093e00b180378292a01030a570040c0ccc0103005d0040c30e40103035f0040c08a4010303610040c0044010308c10040c00d4010300690040c13ec010303630040c2d340103068f0040c0d3c0103034b0040c0d1c0103022b0040c0ae401030c9f0040c0154010305e70040c1784010303410040c30ec010303850040c3114010303830040c13cc0103073b064e4015600d2005580318015609fa005581d5801560e42005586628015600de005580458185a008f0a570023c0ccc008f00c10023c30e4008f035f0023c0d84008f000b0023c08a4008f08db0023c13b4008f0bf70023c2e6c008f060d0023c141c008f032d0023c083c08d9003981b1800e60f56003981b0800e60456003980d1800e602d20039853c800e611120039822982e82006b000b001ac30e4006b035f001ac08a4006b01d3001ac1a84006b08db05fb400ae1872002b81af800ae06c6002b8005800ae0572002b852b800ae0056003581a6800d608f6003581a4800d6006a0039801c8011e0102004781008011e0bf2004782fd8011e008e0055802b8015603fe0055815b8015605660055823f80156025200558362801560362005580d98015606ca005583d0801560ea60055809b8015609160b568023c00ac008f034d0023c0d24008f03450023c00d4008f05e70023c0204008f00410023c17ec008f05f90023c0804008f0c390023c11ec008f00390023c002c008f035f0023c0d8c008f07ab0023c0d84008f02290023c0ae4008f0b4d0023c295c008f005d0023c019c008f0047002ac1ebc00ab0989002ac0154016300b10059c118c016703cd0059c27e418e5) (ReplayFast.packedGroup 3 0x3585bf800d6174a00358580800d61442003585bd800d60f66003583958136a0057000b0015c30e40057035f0015c0d8c005707ab0015c2d3400570a570015c1a3c0057022b0015c0ae40057002b001ac0eac006b0505001ac12ac006b0081001ac0e04006b00350058c0804016300e70058c015c016300b10074c065c01d301d30074c114c01d3066f0074c163401d30c3304ac4039e069200e781a28039e001600e7861c8039e06be00e781158039e056200e7815b8039e056a00e7823c8039e06ca00e782f68039e0d420b748058c00d4016302010058c00ac01630c390058c2d3401630a570058c0d7c0163068f0058c0204016303810058c0d24016303450058c20ec0163047b0058c14140163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaa3001ac0fdc006b011b001ac00d401d304210074c2ffc01d301210074c177c01d303650074c1e8c01d301b50074c1f2401d3018f03b8402c6013a00b18008802c601b60cce8040c0f04010302e30040c0bb412f5003581a8800d606a60035861c800d606be0035802e800d616c60035804e800d6001600358112800d604520035815c800d614ae) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc39001ac0d7c006b0361001ac0ccc006b00b1001ac32cc006b04ab001ac002c006b0363001ac15e4006b07af001ac1644006b01ef001ac2d34006b01f1001ac19c4006b) (ReplayFast.packedGroup 0 0x1ac295c006b))))))
def a10 : List (Nat × Nat) := [(12,0xd6255509b04b825011e08804001e20e406a03401800bb05b02b810807602080f806e030017807c03a011), (21,0x72030010007002080c003a011), (26,0x1ac0cba101070030017c0bb04f82000e204101f00c003a011), (28,0xd6265d0e285801fe0f1072030017609f040008003a011), (35,0x1ac4cba0e006002ec10004101f00c003a011), (42,0xd625540a0833c18a084027811407c03c01b80c005e02000f807401c004), (64,0xe283fc1ae0be05d82dc13e099), (88,0x1ac0cba1c50a082000e204f017808003a011), (89,0x7f83f41e20e4067831417c0bb), (91,0x1dac1e20ee072037817c0bb02080e403a011), (108,0x7f83c41c80e1067831417c0bb), (111,0x2c20c004001f40e006102080c003a011), (115,0x76b31a03c419e0be02080e403a011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dd0079c06ec01e707eb0079c053401e703b90079c0c4c01e702e501ee4031e187200c781af8031e06c200c781148031e14ae00c782a38031e09be00c7866d8031e0b9a0c488046c30e4011b035f0046c0d8c011b00370046c00ac011b021b0046c00d4011b004f0046c0454011b00670046c0194011b00610046c0d34011b03490046c0d14011b02010046c0d84011b009d0046c002c011b07ab0046c08ac011b02290046c0ae4011b0a570046c0624011b05b50046c0614011b01830046c201c011b0cdb0046c28e4011b0d290046c2884011b04810046c3134011b01390046c19ac011b0b570046c11fc011b01f50046c031c09450037801a800de04020037861c800de06be003781b0800de00560037804e800de043600378005800de06c6003783d5800de169a0037852b800de0d1e003781a7800de0696003781a3800de0572003781a8800de0af2003782c8800de06a6003783d7800de1312003781c9800de006e008d8046803ce00ae00f38155803ce055a00f38158803ce056e00f38159803ce056a00f380798040e068a010381c18040e0712010381718040e0202010381b28040e07ea010382558040e0602010380dd8040e06fe010384a08040e16c2010383328040e0dc609968080c0b8c020306570080c15c4020301bf03d0403ce06a200f381a9803ce187200f381af803ce0b0600f382bc803ce001600f38114803ce057200f3852b803ce192a00f382f3803ce06ca00f38007803ce14da00f380e3803ce0cae00f381ad803ce044200f380e0803ce0aa600f383d1803ce09b600f38105803ce0f1600f3820e803ce0cb200f3807a83042011b0c390046c0d7c011b05910046c0d84011b002b0046c0274011b03630046c2d34011b0a570046c1a3c011b034f0046c08a4011b005d0046c0304011b00e10046c02c4011b0b9d0046c010c011b03450046c0e1c011b06670046c023401e70bdf0079c2ba41005008d861c8023606be008d802e8023616c6008d804e802360452008d852b802361442008d807980236011e008d804682b0201e70a570079c30e401e7035f0079c02c401e7005d0079c027401e706d305bb400de00160037861c800de06be003781b1800de0af2003783d7800de006a00378100800de1312003781a8800de06a6003782c8800de06c200378015800de013a0037815c800de03de003785a6800de14ae0037801b803ce0ce200f38551803ce095600f381fb803ce023600f38210803ce024200f382ef803ce0f4600f380c7803ce019a00f381b2803ce056e00f3802b803ce0c6600f38060803ce01c200f38058803ce008600f3866f803ce19c200f3804582ff2019b01b50066c1f240ee10043861c8010e06be0043802e8010e16c6004380708010e06a2004381a98010e0b4e0043804e8010e0016004381128010e04520043852b8010e174a004386088010e1602004385108010e0f66004381cb82df2006b0c39001ac0d7c006b0361001ac00ac006b009d001ac0d8c006b000b001ac08a4006b0a57001ac0ccc006b005d001ac018c006b00c1001ac0384006b00350021c0d34008703490021c0d14008700430066c05a4019b01670066c058c019b0a9f0066c179c019b04770066c2bf4019b04790066c003c019b05bb0066c2814019b01f50066c27a4019b04f50066c1674019b09d50066c078c15b10043861c8010e06be004380158010e006a004381a68010e019a004383258010e0692004381a28010e14ae004381998010e00d2004380318010e00ba004381b08010e013a004380058010e06c6004383d58010e045200438021803ce0bce00f38007803ce0b7600f38074803ce0cd200f381a0803ce0bca00f38290803ce0f2a00f38446803ce19ae00f3856b8275201d30c390074c0d7c01d303610074c0d2401d303450074c179c01d3000f0074c295c01d30b4d0074c07bc01d303330074c017401d309c90074c027401d302290074c137c01d309e90074c312401d30cdb057e4010e00560043801a8010e069a004380668010e0692004381a28010e14ae004381998010e01c2004380338010e00c20043861c8010e06be004381b08010e013a0043810d8010e06c6004381148010e0572004380748010e1a52004382408010e008600f38245803ce13aa00f38510803ce189200f385bc803ce011e00f38008803ce081200f38384803ce042e04d68021c0bfc0087000b0021c30e40087035f0021c0d8c008707ab0021c07bc00870b4d0021c010c01e706710079c2a8c01e708070079c04e401e703f70079c1afc01e70b570079c046c01e704210079c177c01e7012f0079c1e8401e701bf0079c14cc01e706dd0079c2e5c01e703e30079c0b9c01e707cf01f5403a6005600e9801a803a6069a00e98066803a6069200e9852b803a6066600e9802e803a6187200e981af803a606c200e9804e803a6001600e981b1803a60f5600e98114803a60a8e00e9826f803a60b9a00e98624803a619b600428066c0d24019b03450066c295c019b03330066c0384019b00670066c0174019b00610066c30e4019b035f0066c0d84019b009d0066c0d8c019b022b0066c08a4019b02b90066c16d4019b01850066c060c019b0c730066c28e4019b0d290066c2884019b0c4d0066c2de4019b008f0066c0044019b04090066c1c24019b0217026b400d614ae00358199800d600560035861c800d606be003581b0800d60016003585a6800d60d1e003581a7800d60b0600358058800d6006a00cd80b48033602ce00cd801e80336070e0344801ac295c006b0c39001ac0d7c006b0361001ac00ac006b0333001ac02c4006b0cb3001ac12ac006b000b001ac0d8c006b0579001ac1ebc006b005d001ac2d8c006b0583001ac1644006b00f7001ac0274006b021b001ac1eac006b0b4d001ac1a3c006b034f001ac08a4006b0989001ac00d4019b003d0066c0d14019b03870066c199c019b0bff0066c0d94019b01c70066c195c019b0bab0066c0d6c019b02210066c2f7c019b00cd0074c02b407dd) (ReplayFast.packedGroup 3 0x71802e801c600c20071801b801c6069a007181a4801c6068a0071801a801c604020071861c801c606be007181b0801c600560071804e801c6043600718005801c606c6007183d5801c6045600718114801c60572007180f7801c6169a0071852b801c6009e00718046801c6018e00718694801c609020071817f801c6026600718079801c6091600718231801c6079a00718252801c613aa0071810b801c6144200718219801c608560071851a801c600e208be8079c04cc01e706bf0079c1e8c01e7035f0079c0d8c01e701150079c1eac01e704470079c289c01e702ff0079c068c01e709890079c2a8c01e700a90079c0fdc01e7085b0079c046c01e704210079c033401e705df0079c0fd401e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x350038c080400e30c390038c0d7c00e303610038c00ac00e3009d0038c002c00e303630038c1eac00e302b90038c07bc00e30a570038c018400e3005d0038c019c00e300710046c17e4011b05fb0046c031c011b02e30046c34a4011b04810046c0bfc011b01330046c02a4011b050d0046c2bc4011b02d7021f401c601c200718060801c600ce) (ReplayFast.packedGroup 0 0xe300370038c0d3400e303490038c0d1400e3))))
def a11 : List (Nat × Nat) := [(26,0x1ac01c80e006002ec10004101f00c003a011), (27,0x1ac0cba0e4070030017608002080c003a011), (33,0x1c0cd6065d2e805041c00cf05f02000e204f02080c003a011), (56,0x1ac02820e4070030017608002080c003a011), (99,0x1ac0bf055408803b81800be05d82bc10005002080c003a011), (102,0x10107f83e41bc0da06a031817c0bb04f826412c08e), (116,0x1ac0c68554077030017c0bb04f02000e204101f00c003a011), (121,0x3fc1e00e407003501800be05d82bc15a09f04e024010803a), (128,0x1fe0f907703901bc0be05d82dc152036)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x350046c30e4011b035f0046c0d84011b002b0046c0274011b03630046c002c011b02290046c0ae4011b0a570046c0234011f0abb0047c1f8c011f00e90047c122c011f04630047c0f34011f0c730047c20dc011f035b0047c0d94011f02b70047c0b54011f06cf0047c3124011f053d0047c1dec011f00730047c023c0c9d00e98005803a60fc600e9855d803a6087600e98033803a600ba00e98030803a6069200e981a2803a6013a00e983d5803a6187200e981af803a6045200e9815c803a603de00e9852b803a60ce200e98646803a6087a00e982f6803a600ee00e985a8803a6169e00e98694803a6090200e980748040e0152010383358040e185a04788074c0bfc01d30a570074c30e401d3035f0074c08a401d3009d0074c01dc01d3056d0074c11dc01d302e30074c004401d305090074c160401d305cd0074c161c0c55008d80708023600ce008d80328023600be008d802e8023600c2008d801d80236069a008d81a480236068a008d801b802360016008d861c8023606be008d81b180236006a008d80d08023606c2008d801580236013a008d83d580236169a008d852b802360d1e008d81a7802360456008d8114802360572008d80c4802360b6a008d80c2802360306008d8187802360622008d83388023618e6008d85a7802361a52008d824080236011a00e98099803a6015200e98335803a6144e00e9823c803a6143600e980fa803a6145a00e9809181a22011b02ff0046c0d24011b05970046c11dc011b02e30046c2344011b00db0046c1604011b01cf0046c274408fd003b801b800ee006a003b8015800ee0436003b861c800ee06be003b81b1800ee06c2003b8005800ee169a003b852b800ee0d1e003b81a7800ee0696003b81a3800ee0456003b815c800ee06a2003b82bc800ee0b22003b81a9800ee1092003b855d800ee0fc6003b801d8023600e2008d802b802360556008d8156802360562008d815b80236056a008d85db8023606ca008d81018023615a2008d81828023601ba008d85b180236106e008d85c480236132e008d81a280236008a008d81c480236070e008d833382c7a00e303510038c0d4c00e3009d0038c30e400e3035f0038c08a400e30a570038c017400e300e10038c03b400e30ad10038c2af400e303650038c023c00e300d50038c034400e302b70038c167400e305cd0038c1cc400e308190038c01cc09b5003b801a800ee1872003b81af800ee06c6003b8005800ee0af2003b83f1800ee1576003b81a8800ee06a6003b82c8800ee0056003b81b0800ee169a003b852b800ee0d1e003b81a7800ee0696003b81a3800ee0572003b8338800ee191a003b801d801c600ae0071815b801c6056a007181b2801c615a2007184cb801c601ba0b62801dc30e40077035f001dc0d8c0077000b001dc15e4007707e3001dc2aec00770591001dc0d840077002b001dc027400770b4d001dc295c0077068f001dc0d3c0077005d001dc0384007700b1001dc2b4400770abd001dc2e8c0077035b001dc0d940077008f001dc322c007706d3001dc200c0bd90037801a800de1872003781af800de06c200378015800de013a00378005800de06c6003783d5800de169a0037852b800de0d1e003781a7800de057200378199800de00c20037802e800de00c600378032800de00ce00378034800de00d60037801b800ee069a003b81a4800ee068a003b8046800ee00e2003b8074800ee0bce003b8694800ee001e003b82dd800ee0902003b8334800ee0682003b82f2800ee0542003b8151800ee0f2a003b857e800ee19ae003b8333800ee0152003b8335800ee106e003b823c800ee08fe003b850d800ee0076010383c98040e043a0103828780d92011b00370046c0d34011b03490046c0d14011b0a570046c0ccc011b00f70046c03b4011b00e10046c0174011b0c390046c0d7c011b03610046c00ac011b009d0046c0d8c011b000b0046c08a4011b048b0046c118c011b03cd0046c2584011b0c730046c2aec011b07e30046c20dc011b035b0046c0d94011b02b70046c0b54011b06cf0046c3124011b053d0046c1dec011b00730046c023c0ca1007181a6801c60692007181a2801c61872007181af801c606c200718114801c614ae00718199801c601c2007183a1801c600d200718033801c600ba00718030801c6013a007181b1801c6057200718338801c600e2008d8646802360bda008d803b8023616a2008d858080236169e008d869480236118e008d8638802360902008d83358023608ee008d80088023601b6008d85b9802360f22008d868a802360a2e008d8204802360816008d816480236059e07c48038c30e400e3035f0038c0d8c00e306710038c07c400e303490038c0d1400e30a570038c0ccc00e300670038c017400e300610038c086c00e303610038c08ac00e302290038c0ae400e301ef0038c0c2c00e301850038c060c00e308a10038c31cc00e30b4f0038c34a400e308c70038c120400e3004f0038c11dc00e3066b0038c31ac00e309d3033c4013e14ae004f81998013e06c2004f81148013e139a004f80088013e01b6004f82ae83132006f0a57001bc0ccc006f00ed001bc0384006f005d001bc30e4006f035f001bc0d84006f002b001bc0274006f0363001bc002c006f0229001bc15e4006f0abb001bc1f8c006f0abd001bc2b44006f008f001bc0354006f00d1001bc0d94006f035b001bc1944006f05cd001bc1cc4006f02b7001bc0b54006f04db001bc01cc083100358015800d604360035861c800d606be003581b1800d600160035815c800d603de003585a6800d614ae0035801a800de04020037801b8013e069a004f81a48013e068a004f80388013e00ae004f80ff8013e0562004f81598013e056a004f823c8013e08fe004f82f68013e05c6004f80278023607b6008d82fc802360d8a008d8094802360362008d80d980236180e008d83d080236026e0b568027c0d34009f04790027c0804009f004f0046c1f94011b011b0046c04a40291) (ReplayFast.packedGroup 3 0xc7823f8031e0bda00c780478031e0bf200c782f38031e0d8a00c785c98031e001e00c780d98031e090200c783d08031e000e00c7809b8031e0a3600c780f682cca011f012303f2402360076008d81a6802360692008d81a280236006e008d8005802361872008d81af8023606c6008d801a802360342008d81b0802360056008d804e802360436008d83d5802360456008d815c8023614ae008d80308023600ba008d803380236011a008f84fa8023e0bf2008f82fd8023e0396008f80638023e05c6008f86948023e0902008f817f8023e0266008f80548023e0dba008f82528023e08c603d28046c03dc011b00ed0046c0384011b005d0046c00ec011b034d0046c0d24011b03450046c00dc011b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x378115800de05720037852b800de006e003b801d80236069a008d81a480236068a008d80468031e00ae00c780ff8031e055600c781588031e056600c7815a8031e08f2) (ReplayFast.packedGroup 0 0x35801a800de1872003781af800de06c200378015800de013a003781b1800de0016))))
def a12 : List (Nat × Nat) := [(26,0xd600e406002f817608002080c003a011), (39,0x1ac038a0d506002000e204101f00c005e011), (56,0x6b032e85041f80f806782000e204f02080c003a011), (71,0x1c20c005f02dc13e099)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3585a6800d614ae003581af800d60d1e0035801e800d60702003581a4800d6068a0035841d800d608f600358021800d2007b0025001ec0eac007b04ab001ec13f4007b0c39001ec0d7c007b0361001ec00ac007b009d001ec002c007b0363001ec1eac007b02b9001ec295c007b003d0046c0d34011b03490046c0d14011b083b0046c3274011b047f0046c011c011b03330046c015c011b01ff0046c0ac4011b02b70046c11e4011b03650046c06c4011b01010046c1b14011b01a302fc4011e069a004781a48011e013a0047861c8011e06be004781148011e14ae0047802e8011e00d2004780708011e0a8e004782608011e13d2004783a18011e0da6004780f28011e072e004782408011e08120047817f8011e05c20047810b8011e07a2004782668011e03f2040c801ec0094007b03ab001ec12ac007b0c39001ec0d7c007b0361001ec00ac007b009d001ec002c007b0363001ec1eac007b0b4d001ec295c007b068f001ec0d3c007b034b001ec0ae4007b003d0023c0d14008f00470046c0684011b008d0063c015c018f02b10063c0adc018f02b30063c0e24018f03650063c04040705008d81d5802360956008d827e802360436008d8005802361872008d81af802360452008d80708023600e2008d855d802360fc6008d81ad80236120a03648038c08ac00e302290038c061400e30183056e4011e007a004781a28011e004a004781d58011e0956004780158011e00160047861c8011e06be004781b18011e0f56004781b08011e169a0047852b8011e0d1e004781a78011e0696004781158011e04520047815c8011e03de00478023801c600e2008d802b8023603fe008d8156802360562008d815b802360566008d801d802360712008d81b2802360706008d80d8802360cae008d83f5802360d8a008d80d1802360312008d80c28023603060af48038c009400e304ed0038c30e400e3035f0038c0d8400e3002b0038c027400e3000b0038c0d8c00e307ab0038c08a400e30a570038c030400e30a210038c301400e305770038c141c00e30c310038c2bac16a5003d8012800f60756003d8255800f60016003d861c800f606be003d81b1800f60f56003d815c800f614ae003d841d800f6007a007180d0801c600860071802b801c6056e007181b2801c60c920071832b801c6035a007180df81e82008700250021c0eac008704ab0021c13f400870c390021c0d7c008703610021c00ac0087009d0021c086c008703630021c002c008702290021c295c0087005d0021c137c008705470021c173400870c310021c2aec008707e30021c0d6c0087090501b2400f6004a003d81d5800f60956003d8015800f60016003d861c800f606be003d81b1800f60f56003d81b0800f60456003d8114800f60572003d852b800f6006a003d802b800f6055a003d815b800f606ca003d801d800f60cae003d83d7800f6061a003d80c2800f60306003d8236800f615ba003d807282e82007704ed001dc0eac007704ab001dc0884007701bb001dc2e840077035b001dc03ec007700ad020e400d6004a00358276800d610760035861c800d606be003581b0800d600560035804e800d606c600358005800d604520035852b800d600ba003585d2800d614420035826f800d60a8e00358618800d60ff609ce8012c30e4004b035f0012c0d84004b002b0012c0274004b021b0012c002c004b03630012c1eac004b0b4d0012c295c004b068f0012c08ac004b02b90012c07bc004b0025001ac11ec006b0381001ac15e4006b0591001ac160c006b0349001ac1ebc006b0345001ac0d0c006b0035001dc080400770333001dc01840077005d001dc018c00770067001dc02c400770b63001dc11dc00770d29001dc05b400770481001dc00f4007705e7001dc272400770849001dc003c007705bb001dc136c00770bc5001dc194400770669001dc080c00770545001dc11fc007701e3001dc0dec007702f7001dc04ec007702e1001dc2f540bb50035861c800d6169a0035852b800d606be00358347800d6004a003581c0800d60692003581a2800d608f6003581a8800d606a6003582bc800d60056003581b1800d606c200358005800d605720035801a800ee1576003b83f1800ee00e2003b802b800ee056e003b81b2800ee15a2003b841b800ee01ba0b62801ac30e4006b0b4d001ac295c006b035f001ac1a3c006b0025001ac0e04006b0349001ac0d14006b000b001ac0d8c006b047b001ac15e4006b07af001ac1644006b0361001ac00ac006b009d001ac1eac006b0225001ac0d3c006b022b001ac0ae4006b0c95001ac00d400770333001dc015c007701ff001dc0aa4007702ab001dc0ac4007702b7001dc0acc007702b5001dc11e40077073f001dc0d940077047f001dc17b4007701c7001dc06d400770657001dc0d6c00770037001dc1df4007705e7001dc2e4c00770667001dc111c0077000f001dc1204007701f9001dc154c00770007001dc155409b50037808b800de17ea0037830a800de028e0037818c800de05ce003783d1800de0f92003783cf800de02620762801ac30e4006b035f001ac295c006b00c1001ac010c17390025861c8009606be002581b08009600560025804e800960016002581148009614ae0025801a800960402002580b48009602ce002580b18009606660025802e8009600d200258070800960e860025801b80096069a002581a48009608ee0025857e8009608f2002581a28009600220025806d800960f2200258666800960a2e0025801180096004a003b8580800ee169e003b8460800ee19a6003b8204800ee059e07c4801bc295c006f0333001bc01ac006f0063001bc0174006f0c39001bc0d7c006f0363001bc0d84006f0b4d001bc1a3c006f034f001bc08a4006f02b9001bc07bc006f00b1001bc2d8c006f0387001bc1214006f0345001bc0ac4006f05e7001bc2724006f0609001bc003c006f04db001bc19a4006f055d001bc0d04006f008b001bc1794006f069f001bc21fc14c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc0b0021c327c008702b10021c2a740087047f0021c1204008701e30021c0bdc0087013b02c5400f614ae003d8100800f60666003d8005800f602ce0cea801ac0094006b03ab001ac12ac006b0c39001ac0d7c006b0361001ac00ac006b009d001ac002c006b0363001ac1eac006b0b4d001ac295c006b068f001ac08ac006b0229001ac0ae4006b003d001ac0e04006b0349001ac0d14006b083b001ac00d4008700570021c0aac008702ad0021c0ac4008702b70021c0ad4008704790021c0d94008705ed0021c06c400870b750021c143c008701c70021c13b400870b9b0021c0d6c008700b90021c03ec008707070021c02b4008704df0021c1aac0087041d0021c08840fd500358012800d61872) (ReplayFast.packedGroup 2 0x1ec295c007b0201001ec0ccc007b0063001ec017c007b005d001ec30e4007b035f001ec0d84007b000b001ec2d34007b068f001ec08a4007b003d0021c0e04008703490021c11dc008703450021c05b40087016b0021c20ec008705e70021c11e400870c9d0021c31bc0087))))
def a13 : List (Nat × Nat) := [(18,0x358039018008002080c003a011), (26,0x72030017c08002080c003a011), (27,0x1fe0fb07c83d81a80cf05f02e016e0a904f8264108036), (29,0xd6265d0e283fc1f60e005d82000e804f01e008003a011), (30,0xd6265d07603a01800bf04001b80a004101800b803a011), (35,0xeac70332e15502820bb05482000e204f02080c003a011), (56,0xcba1c50b803fc1aa0bb04001c409e030)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d84ea8023615fe008d80568023603aa008d83d880236129e008d8108802360fc2008d819680236001e008d805d802360172008d84a180236182e008d80468034e140200d3846a8034e0bda00d3802d8034e136e00d3802080e22018f0c390063c0d7c018f01ef0063c0094018f000b0063c0894018f05790063c00bc018f0c950063c2384018f05a30063c08a4018f022b0063c08b4018f003d0063c166c018f03510063c2d34018f0a570063c1a3c018f034f0063c0ae4018f0b630063c130c018f001b0063c0254018f00b90063c03ac018f0b9d0063c18bc018f01d50063c1ec4018f094f0063c0844018f07e10063c1eb4018f008d0063c016c018f0c930063c010c018f00410063c26dc018f01430063c23b4018f03890063c1204018f00070063c16fc018f036f0063c2464018f00c50063c0d94018f06db0063c1f04018f01a70063c04dc0c8100c5826d803160b4600c5816a80316163600c5822b803160e4600c5839980316059608ba8046c002c011b07b10046c0754011b094f0046c30e4011b035f0046c07bc011b02250046c2384011b02fd0046c2d34011b0a570046c1a3c011b034f0046c07fc011b02ab0046c0adc011b0ab70046c14fc011b03650046c286c011b06db01b74010e0016004383d68010e1872004381af8010e05720043852b8010e00b6004386498010e05e60caa8017c00f4005f0c390017c0d7c005f072f0017c160c005f059b0017c169c005f05910017c15e4005f03510017c0d4c005f00250017c002c005f0b4d0017c295c005f068f0017c0d3c005f01ef0017c2654005f09bf0017c246c005f06470017c0df4005f04db0017c26ec005f01d70017c0754005f017f0017c2b94005f00430017c0234005f03450017c0e1c005f00c50017c0034005f04b50017c17c4005f067f0017c263c005f002f027340316169a00c5852b80316187200c581af803160d1e00c581a78031606a200c581be803160b2200c5800580316004a00c582bc80316137600c580bf8031615ca00c581a9803160b4e00c582cd803160b0600c584df8031609b600c5839780316007a00c584ca8031603de00c5848d803160c8e00c580eb8031603aa00c5802180316011a00c581a280316070e00c5805180316001200c581c980316044a00c581a580316080a00c5802b8031601ba00c5807a80316008a00c580588031601ae00c5806980316077e00c5839980316097e00c5835480316015600c584cf8031605aa06c88058c028c01630a570058c1024016309710058c1d5c11b9008d8051802360016008d8012802361376008d80bf8023615ca008d80eb802361872008d81af802360c8e008d84ca802360726008d811280236169a008d852b802360d1e008d81a7802360572008d82f380236011a00b184ea802c6106e00b184c7802c6015600b184cf802c606ca00b18022802c6126600b18065802c605aa00b181c3802c611aa00b1806282842011b0c390046c0d7c011b09950046c179c011b000b0046c0094011b09bb0046c05fc011b0ae50046c05ec011b01810046c075c011b00090046c07bc011b091b0046c2d34011b0a570046c1a3c011b034f0046c0ae4011b07f30046c1014011b00570046c012c011b09a30046c0104011b0c930046c0b8c011b05990046c1e8c011b01c10046c1b2c011b08a30046c23dc011b01f90046c1e84011b01ed0046c1b74011b06e705454015e1872005781af8015e0016005783238015e137e005781148015e05720057852b8015e125a0057844a8015e0956037e8021c0024008703930021c131c0087000b0021c2d3400870a570021c30e40087035f0021c1a3c0087034f0021c0d2c008703470021c0ae4008705250021c1ab400870c1b0021c18bc008709330021c0adc0087037f0021c12bc0087005b0021c02840087002b0021c268c00870a8b0021c1014008702e30021c1b74008700f50021c28f406d9003d861c800f606be003d82c8800f60af2003d8012800f60016003d85a6800f614ae003d8347800f6069e003d81a5800f6068e003d815c800f600c2003d802e800f600ce003d801e8010e16c6004380218015e01620057802b80236068a008d85d78023611d2008d81c38023603ce008d8007802360f2e008d849b802360f72008d83ed802360cd2008d80be802360682008d849a8178200af0043002bc30e400af035f002bc017400af003d002bc2d8c00af00e1002bc15e400af0351002bc0d4c00af0025002bc002c00af0225002bc07bc00af0a57002bc20dc00af08e1002bc088c00af0781002bc2e9400af0abd002bc1ef400af01d7002bc0864129d0043861c8010e06be0043802e8010e007a004385b18010e0b22004382bc8010e004a004385a68010e14ae004383478010e069e004380218015e068a005785d78015e0692005780088015e18ee00578697819da008703510021c0d4c008700250021c002c008702250021c30e40087035f0021c2bfc008708370021c0754008707b10021c25440087094f0021c088c008707bd05d2400f60182003d802e800f600c2003d861c800f606be003d82cd800f60b22003d82bc800f606a2003d81a9800f60726003d8263800f6004a003d8005800f6169a003d852b800f60d1e003d81a7800f60696003d81a3800f60452003d815c800f603de003d84ca800f6137e003d848d800f606fa003d826d800f61376003d8004800f603ae003d80ea800f602fe003d8445800f61772003d8572800f6080a003d8015800f6006a003d81ad800f60956003d8258800f606fe003d862a800f6131e003d85b7800f6003e024a801ac03dc006b0061001ac032c0df1002b81c9800ae1836002b8342800ae0992002b862a80922004b000b0012c30e4004b035f0012c08a4004b0a570012c0d84004b002b0012c0274004b0025001ac0eac006b04fd001ac00d4007b0201001ec0ccc007b00e1001ec1d0c007b0397001ec1024007b040b001ec085c007b0cf1001ec0854007b003d0021c0d340087047b0021c059c08ed) (ReplayFast.packedGroup 3 0xd3802d8034e017600d382f68034e01a600e18093803860bce00e184d180386018e00e1857c80386001200e1805780386160e05848069c17b401a702d50069c075c01a705790069c1ef401a705830069c0d4401a703530069c049401a70be90069c031c01a700090069c02bc01a707850069c161401a702210069c0b0401a70469040e4031e0af200c783de8031e06a200c781158031e09b600c781b78031e08ae00c782888031e043a00c780ce820120177029d065a402361872008d81af80236005e008d82d180236007a008d82bc8023606a2008d81a980236004a008d800580236044a008d85a68023614ae008d834780236069e008d8114802360572008d80f780236192a008d847080236018e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d82bc8023606a2008d81a9802360726008d826380236004a008d800580236169a008d852b802360d1e008d81a7802360572008d80468034e0f7a00d380eb8034e18fe00d384208034e129e00d383dc8034e0f6200d383178034e15fe00d383418034e1a0e00d382928034e0d5a00d3800d8034e002a00d380758034e01ea00d3815b8034e05aa) (ReplayFast.packedGroup 0 0x8d801780236007a008d861c8023606be008d82cd802360b22))))
def a14 : List (Nat × Nat) := [(18,0x39018008002080c003a011), (21,0x1abcba40f00570278120070009004401e004), (23,0x1ac0cba0e405f02ec10004e02080c003a011), (26,0xa082000fa071026808003a00c), (30,0x1ac0cba14107202f817608002080c003a011), (33,0x1740aa814006f83501820ae04001400820380180074022004), (43,0x6ed07e038018208003201500a004e026810407c03000e804401c004), (70,0x3581974ba00e405f02ec10007002080c003a011), (88,0xd5e5fa2e885c01f00c104001c40dc04d02080c002200e), (93,0xd6065d0e285f02f011c08c02000fa07901e008003a019), (98,0x6b032e87142f01600a7038019c08003e81e40bc04f02600e006002d010004401c00c), (99,0x358197438a17808003fc1c20be05d828013208003c81d0098038)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8610001c1674000706d30001c30c400070003046e402f6187200bd81af802f6045200bd8115802f6030a00bd80c1802f6146600bd801e802f6068a00bd8012802f6005e00bd8005802f6044a00bd82fe802f60a0a00bd827d802f609f200bd85a6802f614ae00bd8347802f6069e00bd81a5802f6068e00bd84ca802f6137e00bd8423802f6198600bd8618802f601b200bd81c3802f609da00bd862a802f6131e00bd8430802f6134600bd810882d2a007b000b001ec00bc007b0505001ec1ec4007b0025001ec0894007b05fd001ec0eac007b04ab001ec2d34007b0a57001ec30e4007b035f001ec1a3c007b034f001ec08a4007b01ef001ec20ec007b003d005ec2384017b0a99005ec253c017b0223005ec0844017b07bd005ec1f84017b07ad005ec13b4017b008d005ec236c017b0b9b005ec02f4018b00b90062c2d94018b0c610062c01dc018b00410062c17b4018b09b701c44023616ce008d83a380236078e0860801ec00bc007b083b001ec0094007b02fd001ec002c007b0c39001ec0d7c007b022b001ec08a4007b02b9001ec2d34007b0a57001ec0c34007b0185001ec060c007b030f001ec28cc007b0593001ec00f4011b04c30046c3294011b00b90046c2e84011b05dd0046c179c011b00730046c17b4011b00890046c0ad40e290089804b8022601320c308039c0bcc00e703390039c049c00e7014505ec400f60452003d8115800f6030a003d80c1800f61466003d841d800f6132a003d84df800f6108e003d82f3800f61862003d806c800f6078e003d8538800f610c204ec8017c0094005f000b0017c30e4005f035f0017c295c005f05790017c00bc007b003d0039c022400e700dd0039c01cc011b07bd0046c075c011b08410046c253c011b07810046c0864157900738044801ce01ea0073806e801ce01720073803980236007a008d810d80236005e008d861c8023606be008d82c8802360af2008d8012802360016008d811280236169a008d852b802360d1e008d81a7802360572008d80f780236173a008d82558023611c2008d8111802360f02008d855e8023606ca008d85308023601aa008d80688023611d2008d841c81cca011300730044c0d140113003d0044c30e40113035f0044c00bc011305a30044c1644011305790044c0d44011303530044c00940113000b0044c089401130b4d0044c295c0113068f0044c0d3c0113034b0044c0ae401130baf0044c079c011300110044c23a4011303870044c1de4011307b90044c1f64011303830044c2bdc01130003026d401ce007a0073861c801ce06be00738017801ce0b46007382c8801ce0af200738012801ce001600738112801ce0452007380f7801ce14ae00738044801ce0f7a007380eb801ce18fe00738420801ce129e007383c0801ce04320073855e801ce01ba00738078801ce1922007382ce801ce0b9a00738470801ce06ca0073826d801ce00e606608044c30e40113035f0044c168c011305a70044c15e40113000b0044c0894011301ef0044c295c01130c950044c2384011302230044c1e04011303650044c0adc011302d50044c0224011b00b90046c0374011b00eb0046c03d4011b0b9d0046c2af4011b0c2f0046c1b3c011b00d10046c1cc4011b044d03144022605aa0089815b802261872008981af802260b460089852b80226182200898056802260c360089826d802260012008982e6802260dd20089804481592007b002f001ec00f4011b0c390046c0d7c011b072f0046c15e4011b03510046c0d4c011b03930046c131c011b00250046c002c011b0b4d0046c295c011b068f0046c0d3c011b034b0046c0d1c011b02b90046c0234018b03450062c0314018f07bd0063c075c018f08410063c253c018f07b90063c1ec4018f03870063c306c018f06830063c1ab4018f05250063c0044018f02b70063c0b54018f0baf0063c016c018f001b0063c0054018f00eb0063c03d4018f003f0063c163c018f00450063c02ec018f02e30063c0384018f05270063c049c018f0af90063c031c01d306dd0074c28f406d900e181718038605d200e184bd803860f4600e180e080386024208f68062c0234018b0c390062c0d7c018b05790062c0d44018b03530062c0094018b000b0062c0894018b01ef0062c295c018b00c50070c038401d307530074c1a0c01d30223047040386004a00e1817a8038614ae00e184c380386043e00e181a280386187200e181af80386045200e1811580386005e00e1811680386007a00e182c8803860af200e1800580386044a00e185a6803860d1e00e181a780386069600e1815c8038603de00e18647803860f6200e1863b8038611c200e185f8803860e7e00e1847a80386175e00e1815880386005a00e1802d8038601a600e1801f80386028600e184768038611d200e1847c80386000e00e182df80386070600e183228038609b600e1830c80386000600e180fc823f2018b008d0062c30e4018b035f0062c00bc018b05a30062c1cbc018b05830062c1644018b05790062c0d44018b03530062c0e4c018b04c70062c0094018b000b0062c0894018b0b4d0062c295c018b068f0062c0d3c018b02b90062c07bc018b00c50070c1d4c01c30c1b0070c18bc01c306ad0070c238401c304c90070c2e7401c3037f0070c125c01c300b90070c03ec01c30b610070c02b401c3071b0070c341c01c3090f0070c003c01c300110070c0db401c306a70070c22ac01c306770070c06ac126900c581a280316004a00c5861c8031606be00c5811480316045600c5801780316045a00c5801e803160b2200c582bc80316001600c5811280316169a00c5852b803160d1e00c581a780316057200c580f78031603aa00c58647803160f6200c5863b8031611c200c581b280316129e00c585d780316056e00c58108803160f5a00c5804a80316017200c580758031600b600c580698031603f600c5847580316000e00c582df8031201a70b4d0069c295c01a7068f0069c0d3c01a7058f0069c0ba41955) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe981b2803a6104a00e98413803a60bfe00e981c1803a60abe00e9825380e22018f0c390063c0d7c018f02290063c08ac018f022d0063c0eac018f03770063c13f4018f000b0063c2d34018f0a570063c1a3c018f034f0063c0adc018f02d50063c115c018f021d0063c0f64018f03e90063c0844018f051d0063c15fc018f060b047440316187200c581af80316011200c5811480316045600c580c180316030a00c585a68031614ae00c5834780316069e00c581a5803160da600c582e680316194a00c5846e80316186200c582a5828da00070c390001c0d7c000700890001c082400070b4d0001c295c0007068f0001c0d3c0007034b0001c08a4000704ed0001c2e6c000705070001c02e40007) (ReplayFast.packedGroup 2 0x31e169a00c7852b8031e187200c781af8031e0d1e00c781a78031e004a00c781158031e045200c780c48031e068a00c7863b8031e001600c781128031e075600c782558031e061e00c781868031e133600c781858031e041200c783d88031e09fa00c781a58031e018e))))
def a15 : List (Nat × Nat) := [(1,0xd6265d2e883f01c00d5060820009e041018007402200e), (23,0xd6065d07202f817608002080c003a011), (30,0x1974ba00e405f02ec10007002080c003a011), (57,0x1c507883841aa0c105f02f0132090), (68,0xcba1c506a814409e011), (70,0x65d2aa071419c0c104001840bc04e018007c03a011), (94,0x32e83901aa0be05d82000e004e02080c003a011), (98,0x32e97442200d5060827809e041018007402200e), (99,0x6b12e885f02f014e09404001e20e406a82f8176080032014009e04902080c003a011), (105,0x5f90e2837c1a80c1057027808203f), (112,0x1c507f83501820be05d82dc13e036)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4db0060c2d3401830a570060c1a3c018300030060c0e04018303490060c0d1401830c950060c00940183000b0060c0754018305a30060c166c018305910060c15e40183034f0060c0ae4018303650060c0adc018300c10065c088c01970ba50065c016c019700c70065c179c019709590065c1df401970c5b0065c0ba4019701430065c03ac019700f505dd4031e001600c7861c8031e06be00c785908308a018303650060c0adc0183000b0060c1ec4018300250060c075401830c390060c2d3401830a570060c0d7c0183068f0060c0e04018303490060c0d14018302250060c08ac018302b90060c0d6c018309570060c2da4018308730060c2f5c01830a030060c316c018304810060c006c0183005d0060c00b401830d290060c016c018300430060c255412b10099861c8026606be009982c8802660af2009981aa80266169a0099852b802660d1e00998001802660702009981a480266068a009981a88026606a600998012802660016009981128026604560099815c80266132a009984df802660c8e009981be802660bce0099826d8026606d2009983d5802660f5e0099810280266007e009983a98026604da0099812b8026615fe009984ab80266056e009982f2802660446009984998026606820099812d802660fa6009983b38026608ee009985da8016a007f07af001fc1eac007f01d5001fc0e9c007f03d7001fc1d0410e1002f861c800be06be002f84df800be09b6002f8102800be0016002f82bc800be06a2002f81be800be0f5e002f83d5800be169a002f852b800be0d1e002f81c0800be0692002f81a2800be132a002f82f3800be0c8e002f82c8800be06a6002f81c9800be004a002f8115800be0572002f8103800be0142002f83f4800be04ce002f8134800be06fe002f8333800be03aa002f83fe800be110a002f815b800be0956002f83b3800be18a6002f85958016a000700250001c002c000702250001c2d3400070a570001c30e40007035f0001c1a3c0007034f0001c08a4000702b90001c07bc0007002f0001c0eac000704fd0001c12ac00070003001fc086c007f0099001fc2384007f0223001fc1e04007f0365001fc0adc007f00c1001fc0274007f0905001fc016c007f00c3001fc1ef4007f01d7001fc253c007f0219001fc1ee4007f055b001fc0374007f00f1001fc03f4007f00e3001fc241c007f0387001fc163c007f083d001fc00fc018f02e90063c0b8c018f09750063c2424018f05b90063c0384018f0a8d0063c166408e500c381d58030e095600c381b28030e056e00c381118030e187200c381af8030e045200c3815c8030e14ae00c382768030e173600c380568030e01ca00c380778030e01f600c38487822720183002f0060c000c01830a570060c009401830c390060c0d7c018301ef0060c002c018302250060c0eac018304ab0060c0264018308e10060c088c018307810060c0d94018302b70060c0b540183003d0060c086c018304fd0060c2d340183068f0060c0d3c018302290060c0ae4018309950060c26fc01830b670060c315c018309bb0060c075c0183017f0060c0604018304ed0060c264401830ae50060c02b40183089f0060c0304018700c30063c0d14018f03870063c22b4018f039b0063c156c018f00e50063c03f4018f056f0063c2c64018f04290063c20cc018f02bf024f4030e169a00c3852b8030e187200c381af8030e0d1e00c381a78030e107600c382f38030e017e00c3802280e1a018303ab0060c12ac018303650060c0adc018302230060c30e40183035f0060c08a4018302b90060c0374018300eb0060c03d40183090f044e402fe14ae00bf805e802fe176207f2805ec07bc017b0a57005ec1014017b09e302ce402660436009981d58026609560099827e80266004a0099800580266044a009985a68026614ae0099861c8026606be0099834780266069e009981a580266068e009981158026604520099810480266061a009980c28026603060099818780266170e0099856280266133600998449802660b260099815b8026605aa0099801e802661862009984df802660e220099804c802f6018600bd8116802f6072e00bd8276802f6122a00bd828a802f603ae00bd85f3802f609be00bd809382ea2007b021b001ec30e4007b035f001ec08a4007b0a57001ec0024007b00af001ec1b3c007b04e7001ec032c007b00a3001ec03f4007b00f9001ec03fc007b0417001ec0b441139000380178000e0756000382558000e09f60003827c8000e004a000380058000e044a000385a68000e14ae0003861c8000e06be000383478000e069e000381148000e03de000382828000e0bfa000383d88000e007a000381a28000e000600bd8470802f6153200bd84a7802f6044600bd8108802f60f7a00bd83d6802f609da00bd805e802fe11b600bf85cd802fe018200bf805c802fe017e00c7807d8031e018e00e98003803a60da600e982a8803a6098200e98007803a618ee00e98231828da018f000b0063c1eb4018f03450063c2d34018f0a570063c30e4018f035f0063c1a3c018f034f0063c0d2c018f022b0063c0ae4018f03850063c2374018f08ed0063c0acc018f00d3002d402f6004a00bd8005802f6169a00bd852b802f6187200bd81af802f60d1e00bd81a7802f6069600bd81a3802f60c8e00bd859c802f616ce00bd83a3802f606ca00bd81e6802f610c200bd8499802f618aa08e88001c00f4000703450001c00940007002f0001c002c000702250001c17f4000705050001c0eac000704ab0001c0bf400070b4d0001c295c00070c390001c0d7c0007068f0001c0d3c0007034b0001c0d1c0007022b0001c08a4000701ef0001c06240007030d0001c0614000701830001c0c3c0007099b0001c224c000705930001c02f4000700890001c31dc000700030063c1774018f00730063c0314018f00270063c0254018f00eb0063c03d4018f00c70074c30c401d305bf0074c154c01d308e90074c0aac01d306430074c01141249) (ReplayFast.packedGroup 3 0xa570065c0d7c0197068f0065c0e04019703490065c0d140197000b0065c07bc019709c90065c173401970c150065c004408ed00c1861c80306169a00c1852b8030606be00c1834780306000600c181c080306069200c181a280306192a00c18005803060f6200c180128030603aa00c182d1803060b3600c182bc8030606a200c181a980306044a00c1815c8030609b600c181b780306018200cb810f8032e05ea00cb837f8032e0cda00cb85f88032e0d2600cb836d8032e131a00cb862d8032e174a00cb823f8032e003600cb80138032e056600cb83c78032e00b600cb85cf8032e008200cb84ac8032e192600cb859e8032e0b3200cb8173818fa018303510060c0dbc01830c390060c0d7c0183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e70021c002c008701d50021c166c008705790021c0ae40087005b0021c010c01d30c930074c010401d30b6b04ac40396001600e583d88039603aa00e5861c80396169a00e5852b8039606be00e5834780396070200e581a480396068a00e5811280396045200e5815c8039603e200e585f880396018e00e584398225201970c390065c2d340197) (ReplayFast.packedGroup 1 0x870c390021c2d3400870a570021c0d7c0087068f0021c0e04008703490021c0d140087))))
def a16 : List (Nat × Nat) := [(1,0x65d07202f817608002080c003a011), (23,0x6b032e83901c00ba04001c00a204e02080c003a011), (30,0xd620fc07c039010007d03a01c409a04101c00c003a011), (31,0x7f83c41c80d406783301920c506082f810804e), (33,0x1ac0cba5540a003f41e20df06082f817409e04001800a004101c00c003a011), (76,0x1ac0cba0e405f02000e004e02080c003a011), (94,0xbf055408803040a0041018007402200e), (95,0x2fc1740aa811006a033c1820be05d828010805002080c003a011), (96,0x6b032e83c41c80e005f020009e04c02080c003a011), (97,0x35883e01e00e407002000fa050027810406001d), (99,0x1ac01e20e406a030417c0ba04f810407e01d), (101,0x11007203501820be05d021009e04d02080c003a011), (114,0x3b59ac01e20e406a030417c0ba04f814009a041018007402200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2780138024e0f7a009383168024e015e009384ad8024e078e009384ac8024e1a320093803e8225a00f3022b003cc114c108d004381128010e0bfa004382828010e06be004384df8010e0456004381148010e09da0043800f8010e004e004383168010e00da004380048010e0142004380558010e078e0043841f81272004f07b10013c26fc004f022b0013c2d9c004f0c570013c1ebc004f03a70013c1e64004f07410013c2704004f087101824007e06be001f81158007e0452001f80c28007e0306001f83558007e14e2001f85198007e078e0860800ac30e4002b0b4d000ac295c002b035f000ac1a3c002b0003000ac0e04002b0349000ac0d44002b0353000ac0094002b000b000ac0ae4002b0579000ac1644002b0015000fc007c004f00430013c009c00f300cb003cc017400f3002d003cc037400f300790049c3094012702a90049c0acc0127080f046a401e61872007981af801e6045200798115801e6045a0079810d801e6169a0079852b801e60d1e007981c0801e6069200798005801e6024a0079860a801e617da0079823b801e601b60079822e801e60efe08d48013c010c004f00250013c30e4004f035f0013c08a4004f022b0013c007c004f022d0013c0054004f021b0013c1644004f05790013c2d34004f0a570013c1a3c004f00030013c0e04004f03490013c0d14004f03510013c002c004f02b90013c136c004f036f0013c24f4004f00790013c009c012703650049c179c01270c5b0049c0174012702b70612401e61872007981af801e60b46007982d3801e6068a007981a8801e606a600798114801e609aa0079841b801e613660079806e82d8a00870c390021c0d7c0087001f0021c168c008700150021c086c0087059b0021c1644008705790021c2d3400870a570021c1a3c008700030021c0e04008703490021c0d14008703510021c0d4c008700250021c0ae400870c950021c010c00f304db003cc002400f300cb003cc006c00f300b9003cc037400f3088b003cc2e7400f30655003cc148400f305e5003cc0d0400f30669003cc0a0400f304c3003cc249400f300790049c179c01270ae10049c1a8c01270ae90049c1ccc012707b30049c2354012700d50393401e61872007981af801e60b22007982bc801e6169a0079852b801e60d1e007981c0801e6069200798005801e60f5a0079860a801e61846007983fb801e608ee007981b2801e601b600798527801e60b9608d48021c30e400870b4d0021c295c0087035f0021c1a3c008700030021c0e04008703490021c0d140087001f0021c3254008705a30021c00540087021b0021c166c008705910021c15e4008700250021c002c0087034f0021c0ae4008702030021c009c008705e70021c29b40087000f0021c316c008700210021c02e4008700dd0021c232400870b9d0021c1484008705e50021c0d04008706690021c0a0400870c930021c346c008702f30021c25640087077d0021c1ee400870043003cc256c00f30999003cc0d9400f3077b003cc2ff400f300d105244010e04060043810d8010e044a004380e88010e039a004384538010e06ca0043855e8010e0c360043806882922004f0c390013c2d34004f0a570013c0d7c004f068f0013c0e04004f03490013c0d14004f00250013c002c004f0c150013c11dc004f00db0013c009c0087058d0021c11e4008702b106844009e0f5a002783fb8009e06ca0027830f8009e01ba002782848009e17d205ec800fc0054003f0c39000fc0d7c003f0583000fc166c003f05a7000fc15e4003f0003000fc0d44003f0353000fc0094003f000b000fc295c003f09bf000fc191c003f037d000fc136c003f07ab000fc028c003f001f0013c24b4004f00270021c348c008701d70021c2fcc008701e70021c19bc0087076d04924009e0146002780048009e1872002781af8009e0016002783238009e169a0027852b8009e0d1e002781c08009e0692002781a28009e05720027800e8009e080a0027802e8009e067e0027815b809a2003f000b000fc0d44003f037d000fc1eac003f0c39000fc0d7c003f0995000fc15e4003f0b4d000fc295c003f068f000fc0d3c003f09b9000fc2564003f077d000fc05fc1759001d800480076132a001d82f380076078e001d84ea80076131e001d805580076003e001d800e81a6a002b0c39000ac0d7c002b059b000ac15e4002b0355000ac2d34002b0a57000ac1a3c002b0003000ac0e04002b0349000ac0d14002b0351000ac0d4c002b0025000ac002c002b022b000ac08a4002b02b9000ac0264002b022d000ac168c002b0027000ac1d4c002b062f000ac2bfc002b0b61000ac0a04002b0b63000ac130c002b0267000ac3464002b001b000ac0174002b00150021c1ef4008701d70021c3094008701250021c308c00870bfb0021c010c00f3029d003cc32bc00f30a0d003cc235400f30369003cc001c00f305ad003cc083c0801004381af8010e17d202428013c0094004f0c390013c0d7c004f02290013c08ac004f022d0013c15e4004f0b4d0013c295c004f068f0013c000c004f03810013c0d24004f000b0013c0754004f07b10013c009c008707bd0021c31e40087095b0021c031c12b10027861c8009e06be002782d18009e004a002781148009e0456002781168009e0b36002782c88009e0af2002785a68009e14ae002783478009e0006002781c08009e0692002781a28009e06a2002781a98009e05720027864a8009e0182002780048009e01960027800d8009e00ba002780138010e012a0043805c8010e01ea004384458010e173a004382908010e0bca004381a08010e0cd2004382618010e01ca004382f38010e14da004385708010e0d46004383d98010e0086007981ad801e60a7e0079837c801e60b7e00798155801e6055e00798262801e600f20093846a8024e0aea00928021c002c008707b10021c0094008701d50021c30e40087035f0021c15e4008700030021c088c008706ef0021c010c01d301ff0074c0adc1319) (ReplayFast.packedGroup 3 0x6d81af801b60016006d8323801b606ca006d815b801b6169a006d852b801b60d1e006d8001801b60702006d81a4801b6068a006d84ca801b60bce006d84df801b61076006d8012801b6069e006d8115801b60452006d8276801b61322006d800f801b61a36006d84ac801b60efa006d8021801b616ce006d8046801b600da083e8021c2574008707b90021c26e40087017f03a64009e002a002781d58009e09560027861c8009e06be002780058009e0c8e002781b28009e056e002785a68009e14ae002783478009e0006002781c08009e0692002781a28009e132a002782f38009e1076002780128009e044a002781148009e0a0a002782fe8009e0f62002780218009e1102002781ad8009e00f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x250013c002c004f02b90013c2654004f09bf0013c191c004f03650013c0adc004f0027001ec01b4007b01d7001ec2204007b035b001ec0b54007b003d0046c1aac011b0b670046c1eac011b09b90046c19bc011b07990046c1e24011b04790046c0884011b00ed0046c03dc011b03c303cd401b6004e006d800a801b60756006d8255801b61872) (ReplayFast.packedGroup 1 0x13c0054004f03ab0013c12ac004f04fd0013c30e4004f0b4d0013c295c004f035f0013c1a3c004f00030013c0e04004f))))
def a17 : List (Nat × Nat) := [(10,0x6b032e839017c08002080c003a011), (14,0x6af2e807141c0080028013809a02000e804401e004), (15,0x65d2aa03801aa0ba040018409003a018007c03a011), (19,0x65d07202f810004e02080c003a011), (33,0x3fc1c80d4067830417c0b7057827808203f), (60,0x197438a0ff07883841aa04e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bf002bc11ec00af0025002bc089400af022b002bc08a400af02b9002bc07bc00af0a57002bc081c00af00a3002bc029400af0993002bc349c00af0c49002bc1a8c00af09d5002bc0e4c00af07ab002bc1ebc00af07b3002bc1fd400af037f002bc1fe400af01e7002bc0f1400af04ab002bc11dc00af05f9002bc28bc00af08e1002bc0adc00af02d5002bc016c00af005d002bc01a400af00ed002bc03dc00af08c1002bc314400af042f002bc00f400af04f7002bc14ec00af078b044b400f60d9a003d806b8106a004f00150013c086c004f0c390013c0d7c004f00030013c11ec004f00250013c002c004f01ef0013c2654004f091b0013c26fc004f034d0013c0d24004f03450013c08ac004f02290013c2d34004f0a570013c0824004f01890013c16d4004f01850013c060c004f0c4d0013c0f24004f03930013c2284004f08210013c0eb4004f001d0013c1eac004f00570013c17ec004f05f90013c0b8c004f0a870013c23b4004f07d70462400560006001581a6800560692001581a2800561872001581af80056132a001582f3800560016001583238005608f6001580128005603de0015848d8005614ae0015800a8009e004e003d801e801b600da007d803e8024e0bf6009382fc8024e12d6009380218024e050e0093849980a2200fb0345003ec30e400fb035f003ec265400fb05e7003ec002c00fb0647003ec263c00fb06a5003ec0a3400fb02b7068d401b6069a006d81a4801b6068a006d861c801b606be006d84ca801b60bce006d8005801b60c8e006d84df801b608f6006d8012801b609b2006d8693801b61512006d83a9801b615fe006d84dd801b606ca006d80bf801b6056e006d8572801b60bf20d1a801ec000c007b0c39001ec0d7c007b047b001ec0094007b000b001ec07bc007b0995001ec246c007b0015001ec009c007b062f001ec191c007b034d001ec08a4007b0b4d001ec295c007b0207001ec00f400db02050036c01ec00db007d0036c028400db07690036c0dfc00db028f0036c0a3400db03930036c26d4112d003d8317800f60692003d81a2800f61872003d81af800f6132a003d82f3800f60016003d8323800f603de003d848d800f6137e003d8112800f60456003d8114800f60572003d852b800f609b2003d8693800f61512003d81c9800f60ea6003d857f800f60f56003d83d7800f606fe003d8470800f606ca003d83fc800f60fea003d8056800f6056e003d823b800f60bf2003d80f3800f616ba003d8030800f601da003d807b800f6085a003d859f800f618a2003d8110800f60a6e003d83f5800f6043a082e8013c000c004f034d0013c0d24004f03450013c30e4004f035f0013c2654004f05e70013c002c004f06470013c11ec004f00250013c07bc004f091b0013c26fc004f022b0013c295c004f01d50013c1ec4004f0a990013c253c004f047d0013c0df4004f0d270013c24c4004f02110013c0e4c004f097f0013c11d4004f03ad0013c18b4004f0c7b0013c2184004f02830013c0a14004f09330013c1204004f08ed0013c21d4004f05f90013c081c00ad001581a6800560692001581a2800561872001581af80056132a001582f380056137e0015811580056045200158104800560312001582da80056030a001580c180056189a001581c98005610420015845080056002a002783178009e15fe002784438009e11a6002781e382182002b0c39000ac0d7c002b03ad000ac0d34002b0349000ac0d14002b0995000ac179c002b000b000ac191c002b09bf000ac11ec002b0025000ac08a4002b0a57000ac31ec002b0c4f000ac17e4002b098f000ac015c002b03a5000ac09ec002b007b000ac01f4112d000380128000e169a0003852b8000e1872000381af8000e0d1e000381158000e045200038001800560702001581a480056002a002781d58009e09fa002782558009e004e003d8116800f6007a006d80368024e0a0a009383b28024e01c60093806e8024e0e86009381cb8024e0816009382048024e042a0093810b8024e011a009381b28024e17f6009384918024e0f02009380d281112011b08110046c172c11a9006d8005801b6004a006d861c801b6169a006d852b801b606be006d8347801b60006006d81c0801b60692006d800a801b6004e006d801e801b600da008d83de8023603ae008d81d5802360956008d81a2802361076008d8112802360452008d815c802360f62008d81ec8023607ae008d84ad802360e7e008d810e8023608f2008d815b80236011a009382f38024e12b2009380078024e00b60093802e8024e00c6009380768024e193e009384608024e08ca07208046c0094011b000b0046c075c011b0c390046c2d34011b0a570046c0d7c011b068f0046c0e04011b03490046c08ac011b02b90046c07c4011b01250046c0234012702070049c066c01270c7d0049c0664012700e30049c0ea4012702d90049c01740127096f0049c25740b19008d83de802361416008d81fd802360626008d818b81e8a00db0c390036c2d3400db0a570036c0d7c00db068f0036c0e0400db03490036c00f400db03450036c20ec00db04fd0036c0eac00db022b0036c08a400db01850036c060c00db00890036c1abc00db00e30036c037400db006d0046c1414011b0ac50046c0e5c1549006d861c801b6169a006d852b801b606be006d8347801b60702006d81a4801b6068a006d82ee801b60bce006d8114801b60456006d80c2801b60306006d8519801b6069e006d8046801b61a36006d803681df2011b000b0046c0894011b0c390046c0d7c011b01ff0046c0adc011b02b30046c2cd408fd006d861c801b6169a006d852b801b606be006d8347801b60702006d81a4801b6068a006d82ee801b60bce006d8005801b603ae006d815c801b61a36006d8649801b612b2006d822482f8a007b0c39001ec0d7c007b022b001ec08a4007b0a57001ec13b4007b08db001ec038c007b00b9001ec2e84007b0c05001ec141c007b0b19001ec0bd41429) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x35802d800d6006a0680803ec015c00fb0027003ec000c00fb034d003ec0d2400fb0345003ec30e400fb035f003ec265400fb05e7003ec26fc00fb0025003ec11ec00fb02fd003ec002c00fb04d9003ec349c00fb0c49003ec26ec00fb017f003ec2b9400fb0477003ec003400fb006d003ec0aa400fb02ab003ec0ac400fb02b3003ec11e400fb08d5003ec0b8c00fb0c5f0369401b6001a006d81a2801b60016006d8112801b61872006d81af801b60572006d80f7801b614ae006d868d801b600b6006d841b801b600c2006d8034801b611c2006d831e82e7a00af0027002bc005400af0003002bc0d3400af0349002bc0d1400af0c39002bc0d7c00af0995002bc179c00af000b002bc191c00af) (ReplayFast.packedGroup 2 0x1ac015c006b0015001ac000c006b034d001ac0d24006b0345001ac30e4006b035f001ac2654006b05e7001ac002c006b0647001ac11ec006b0025001ac07bc006b091b001ac01f4006b03ad001ac263c006b046f001ac0d64006b079d001ac00d4012702b70049c0acc012703670049c1bc411a900358004800d605720035852b800d61a36))))
def a18 : List (Nat × Nat) := [(1,0x32e839017c08002080c003a011), (10,0x1ac01c80e005f02000e004e02080c003a011), (19,0x1ac01c80e006a82f810004e02080c003a011), (26,0x1ac01c80e005f020009c04101f00c003a011), (30,0x5e025c07d03c81c40ce03e01c00c005e00e), (43,0x1ac01c80e005f02000a204e02080c003a011), (54,0x6af2fc03801a80c105f02ec10005002080f8070030017807c03a011), (70,0x35897e02e00c104001e40e206e0320140082030)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d8007801b600f6006d8036801f60552007d8155801f60562007d8159801f608f2007d846a801f605c6007d862f81b4a00db00030036c0d3400db03490036c0d1400db00570036c179c00db000f0036c30e400db047b0036c009400db000b0036c0d7c00db022b0036c0ae400db0a570036c016c00db0d190036c018400db005d0036c019c00db0d290036c316c00db04810036c136400db006d003ec11dc00fb07b90476401ee002a007b8007801ee003a007b8001801ee069a007b81a4801ee068a007b861c801ee08f6007b8012801ee0016007b81af801ee0456007b8114801ee0572007b852b801ee040e007b82db801ee0136007b85d3801ee1882007b84ea801ee03aa007b83d8801ee0ffe007b8013801ee08fe007b8108801ee0566007b802d801ee00ba007b8460801ee18a2007b8585801ee08ee007b84768120200af0003002bc0d3400af0349002bc0d1400af0c39002bc11ec00af0025002bc002c00af035f002bc08a400af02b9002bc07bc00af0a57002bc1eb400af0027002bc2e9c00af0043002bc0ac400af005b002bc018400af005d002bc019c00af0069002bc2d9400af0d29002bc120400af08d5002bc1dd400af0a41002bc13d400af0477002bc117c00af0b91002bc0b4c0a9100438070811e2006b0011001ac3414006b00db06844009e03aa002783d88253a003b0025000ec30e4003b035f000ec08a4003b022b000ec0054003b022d000ec000c003b034d000ec0d24003b0345000ec11ec003b000b000ec0894003b02b9000ec07bc003b0b4d000ec295c003b0307000ec0c24003b05b5000ec0c34003b030f000ec0c44003b0393000ec164c003b04c7000ec0074004f0027001ac3134006b00350021c179c0087038b0021c17ec008705f90021c27240087000f0021c0cbc008707b90021c25ac0087002d0021c16fc008701f30021c24440087080f0021c23bc0a490035861c800d606be00358115800d6062200358114800d6030600358185800d60312003581a4800d6068a00358005800d6169a0035852b800d603e20035801a8010e0f72004385208010e1316004382408010e08fe004384948259a006b0c39001ac0d7c006b022b001ac0c44006b030b001ac0d24006b0345001ac295c006b0477001ac15b4006b0011001ac1804006b0829001ac17b4006b029d04164009e00960027861c8009e06be002781148009e0456002780c28009e0306002785218009e1142002781888009e061e002780c48009e069a002781a48009e068a0027823d8009e00160027815c8009e14ae00278013800d60bce003582fd800d60bf200358020800d618b600358197800d60f7200358476800d612d60035800d800d6005a00358221800d61a520035814a8324a004f0c390013c0d7c004f022b0013c0c44004f02290013c060c004f030b0013c0624004f03490013c0d14004f000b0013c2d34004f0a570013c07c4004f0027001ac1ee4006b0a41001ac262c006b0481001ac11fc006b070504b34009e00960027861c8009e06be002781158009e0622002781858009e0692002781a28009e08ee002782b68009e0022002783008009e1052002782f68009e053a082a800ec002c003b0c39000ec11ec003b0025000ec0d7c003b022b000ec0c34003b030f000ec164c003b0229000ec0614003b0183000ec290c003b0311000ec0c2c003b05b5000ec0d34003b0349000ec0d14003b0a57000ec009c003b05e7000ec003c003b001d001ac0ca4006b092b001ac2494006b027d001ac0aac0aa5001d8104800761872001d81af800760b6a001d81a6800760692001d81a2800760456001d8185800760622001d811480076030a001d80c1800761486001d80058007608f6001d801280076061a001d8187800760b26001d8013800760bce001d853f80076001e001d81848007614ae001d86268007618b6001d800e800d60042003580ff800d6056200358466811e2004f034d0013c0d24004f03450013c30e4004f047b0013c0094004f035f0013c08a4004f02b90013c07bc004f0a570013c009c006b005b001ac0184006b005d001ac019c006b0069001ac2d94006b0bdb001ac34a4006b035b001ac1204006b0b9f001ac2904006b0b11023b4009e0692002781a28009e05620027815a8009e08f200278300817b2003b0345000ec30e4003b035f000ec08a4003b02b9000ec07bc003b0a57000ec016c003b0061000ec0174003b0065000ec019c003b0b65000ec34a4003b080d000ec2354003b078f05cf400560006001581a6800560692001581a28005618720015823d80056004a001580058005606be00158114800560572001580f78005614ae001584ca80056137e0015848d800560c8e001582f380056002a001d80eb80076003a002783de8009e1532002784a78009e08fa002781be8009e1a4e0027810c8009e0f72002783d88009e08ea002780048009e08ce002782fc8009e001a00278013800d6112a00358492800d60ea60035815b800d609ce028a8013c002c004f01d70013c30e4004f035f0013c08a4004f01ef0013c295c004f02070013c01ec004f0461043e400760016001d80eb800761872001d81af800760c8e001d84ca80076069a001d81a480076068a001d823d800760456001d81148007603de001d85a68007614ae001d818380076030a001d80c1800761042001d83d58007601b2001d80d08007614de001d82ea8007607b2001d84888007608f2001d8220800760776001d80bc80076024e001d8512800760562001d81928007610f2001d83b98007603c603f2800ac000c002b034d000ac0d24002b0345000ac30e4002b035f000ac2654002b05e7000ac11ec002b0025000ac002c002b02b9000ac295c002b0015000ec009c003b0057000ec00d4003b004b000ec17ec003b05f9000ec0104003b095d000ec25ac003b0043000ec001c003b047d000ec349c003b062d000ec033c003b001d003ec24e400fb0405003ec11fc00fb001b003ec00b400fb08ff003ec34a41925) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d861c8007608f6001d817e800760016001d81af800760572001d852b80076003a0035801a8010600960041802b801060bce004182fd801060bf20041800780106008200458022801b605d2006d8171801b6156e006d83dc801b612ba006d84b5801b616da006d8013801b6000e006d80bf801b6174e006d8202801b60fce006d800d801b6005a006d8694801b61952006d823f801b60e8a006d847f801b60d8a006d818a801b605be03a2802bc002c00af0c39002bc0d7c00af07ad002bc010c00af03c1002bc15b400af07b9002bc257400af094f002bc05fc111d0035800e800d6002a00358001800d6069a003581a4800d6068a0035861c800d608f600358012800d60016003581af800d60572003580f7800d6169a0035852b800d600ae0035804b800d6006a006d82f3801b61226006d84e4801b6001e006d800d801b600ba006d8492801b61256006d846b801b60556006d8158801b6056e006d82f6801b60a7e006d823c801b60526006d84db81fda006b0015001ac025c006b0c39001ac0d7c006b062d001ac0ca4006b0003001ac0d34006b0349001ac0d14006b047b001ac0094006b000b001ac0ae4006b0a57001ac1eb4006b0043001ac009c006b02b1001ac00d400db005b0036c249400db04770036c018400db00670036c130c00db0a410036c34a409010057800e8015e002a005780018015e069a005781a48015e068a005780128015e18720057823d8015e05fa0057802b801b60bce) (ReplayFast.packedGroup 0 0x1d800a800760006001d81a6800760692001d81a280076004a))))
def a19 : List (Nat × Nat) := [(10,0x6b007202f810004e02080c003a011), (14,0x6b0072038017c08002080c003a011), (19,0x7f83c41c80de06a030417c0bb), (33,0x6340e283fc1a80c105f02ec13e036), (43,0xc680e406a030417c0bb04f810407e01d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4701824005e1872001781af8005e0016001783238005e004a001780018005e02ea001780ab8005e02ba001785a68005e14ae001783478005e0702001781a48005e068a001782f38005e02b60017823b8005e001a001781008005e0572001780ac8005e08f2001781588005e00b6001780318005e0b76001780348005e0c7a001782f28005e0682001783348005e1a360017800a8005e040e0017802e8005e0452001784608005e00ce001780328005e08f6001780bb8005e02e2001780b98005e0456001784c88005e005e001786408005e0a0a001786038005e0f62001783ff8005e17ba0017823f8005e161a0480800ac081c002b047b000ac0d7c002b022b000ac08a4002b0185000ac060c002b0089000ac2a84002b03b5000ac26fc003d000380128000e0016000381128000e1872000381af8000e04520003815c8000e03de0003852b8000e0006001581a68005608f6001581a480056002a001781d58005e09560017800b8011611c20045811180116008a004b80148012e03ae004b83de8012e004e004b84a78012e0a0a004b83418012e0f72004b804e8012e113e004b802b817e2008b0c390022c0d7c008b01ef0022c000c008b047b0022c0094008b000b0022c0894008b00150022c0eac008b04ab0022c005c008b08e10022c0d34008b03490022c0d14008b02fd0022c08ac008b02b90022c2654008b06470022c179c008b03650022c0114009705fb0025c17e4009702e90025c2adc009707b90025c257400970b6d0025c23b4009701d70025c05fc009705fd0025c1204009704ed0025c1f6c009700070025c20e4009701e70025c03d40a310045800a80116075600458255801161872004581af801160016004583238011606ca0045815b801160006004581a6801160692004581a280116132a004582f38011603de0045823d80116004a0045811280116002e00458470801161076004581148011605720045852b8011600b60045868d8011600c20045807b80116040e0045837e80116003a004582768011603ae0045855f801161532004580938245a003b0063000ec0184003b02b7000ec30e4003b035f000ec08a4003b0a57000ec1bd4003b042d000ec20fc003b03c7028f4005e002a001780018005e069a001781a48005e068a001780128005e18720017823d8005e05fa001780058005e06be001781158005e0452001780f78005e0312001781868005e061e001781888005e0b260017800e8005e002e004580148011603ae004582ee801160bce004582fd801160bf2004581748011605c6004583dc8011611da00458429801160e4a004580e2822da00530c390014c0d7c005302290014c295c005304ed0014c026c005300e30014c02e417350017861c8005e06be001781148005e0456001780c18005e030a001781858005e061a001781a48005e068a0017841d8005e05fa0017815c8005e169a0017852b8005e006a001780718005e0a8e001781038005e01360017804e8005e12c6001784608005e09da001780398005e0bba001781958005e0bda001782f38005e04220017815a8005e053a0017846b8005e15060017800b81c72003b000b000ec0894003b0015000ec0eac003b04ab000ec30e4003b035f000ec08ac003b030f000ec000c003b047b000ec0094003b030d000ec266c003b0311000ec08a4003b0185000ec0624003b034d000ec0d24003b0a57000ec2654003b0647000ec0d94003b001d0014c17ec005305f90014c0cbc005307b90014c23b4005306990014c1204005308b50014c24cc1219001d800a800760756001d8255800761872001d81af800760016001d83238007606ca001d815b800760006001d81a6800760692001d81a280076132a001d82f380076137e001d8112800760456001d81878007608f6001d801280076061a001d84cd800760452001d80c180076030a001d80c4800760412001d841d800760572001d85a68007614ae001d802d800761a36001d80308007601ee001d8103800760dfa001d8139800761132001d8276800760792001d821680076107e001d863d80076189e001d8628811da002b0c39000ac000c002b047b000ac0d34002b0025000ac002c002b035f000ac0054003b001d0014c075c005300450014c1ef4005308410014c009c0053094f0014c0864005307b90014c00a40097005702fc400a608ee00298008800a614ae00298341800a60692002981a2800a605fa00298005800a61872002981af800a604520029801a800a60b9a00298460800a600460029823c800a6008600298174800a605c6002982f3800a615220029862d800a609b2002981c9800a6098e002980148012e056e004b81598012e0d5a004b846a8012e013a06d28014c11dc005300110014c295c005300350014c173400530c390014c0d7c005303490014c0d140053000b0014c08a4005308c10014c008c005300430014c179c00530c5b0014c1364005304790014c0ae4005301ef0014c016c00530d090014c2ab400530c510014c18bc005301f70014c1dd4005305c30014c235400530af90014c0af400530007043e4008e0022002381a28008e05720023852b8008e05620023802d8008e00c2002380338008e00d20023828b8008e0a920023820d8008e11aa00238011800a61a520029801480e82008b00250022c002c008b001d0022c075c008b00150022c000c008b034d0022c0d24008b03450022c30e4008b047b0022c0bf4008b035f0022c08ac008b02290022c0ae4008b0a570022c0614008b01830022c0c3c008b03110022c1774008b08a10022c290c008b05e70022c0104008b001b0022c00b4008b00350022c012c008b05fb0022c17e4008b032f0022c25ac008b06990022c34a4008b033d064940106068a004182f3801061872004181af8010603de004185a68010614ae0041862d8010613920c4c801ac0bf4006b0349001ac0ae4006b0a57001ac0174006b005b001ac0aa4006b02ab001ac0ac4006b02b3001ac11e4006b08d5001ac0b8c18bd) (ReplayFast.packedGroup 3 0xd80068005600ba001580318005600d200158460800560b760015831e800560bca001581a0800560cd20015868d80056002a001780118005e01060cc4800ac30e4002b000b000ac0094002b0003000ac05d4002b0157000ac0574002b0b4d000ac295c002b035f000ac1a3c002b0381000ac0d24002b0345000ac179c002b015b000ac11dc002b000d000ac0804002b02b9000ac0564002b0479000ac0ac4002b005b000ac018c002b05bb000ac01a4002b063d000ac1794002b0341000ac19a4002b0d1b000ac0054002f0207000bc017c002f07bf000bc05dc002f0171000bc05bc002f022b000bc07bc002f0647000bc005c003f0881000fc282c003f0a91000fc0834003f0a3b000fc2d24003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3490006c11e4001b03450006c16cc001b005d0006c31cc001b068b0006c2754001b010b01ad4000e0016000385a68000e14ae0003861c8000e06be000383478000e04520003815c8000e004a00038001800360402000d80ad8003602ba000d80ac8003602ae000d81c0800360692000d823b8003608f2000d81a2800360562000d82f38003600b6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x22b0006c0c3c001b000b0006c0c2c001b05b50006c0e4c001b0be10006c17fc001b02290006c060c001b01850006c21dc001b02b90006c295c001b05790006c0d34001b) (ReplayFast.packedGroup 0 0x6c089c001b0c390006c0d7c001b))))))
def a20 : List (Nat × Nat) := [(1,0x1c808002080c003a011), (6,0x1ac01f80e006a830010204101f00c003a011), (14,0x35895502820d403e81e40c204101f007c03a011), (20,0x1ac4bf00fc070030410004f02080c003a011), (26,0x18d02220c105f02ec10004101f00c003a011), (32,0x1ac0bf011006a830413c04f02080c003a011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b82798006e188a03848004c018c0013022b0004c08a4001301ef0004c20ec001305e70004c2b8c00a90007800f8001e1872000781af8001e00060007843b8001e0016000781138001e001a000781b18001e14f20007852d8001e1532000781008001e02ce000780128001e069a000781a88001e0f5e000785a68001e14ae000783478001e069e000781158001e0572000782c88001e0b36000782d18001e1092000780178001e068a000782f38001e001e000785e28001e08fe000780228001e00360007802e8001e0042000780188001e0b660007802c8001e0b76000782428001e05560007815a8001e0c7a000783758001e0bda000782f28001e149a000781a08001e023a000783348001e07f2000785348001e041e000782008001e03ca000780048001e000e004b81b78012e0902004b80c98012e05fe004b81708012e026a03d08022c00bc008b0c390022c0d7c008b00030022c21dc008b000b0022c089c008b000d0022c0d8c008b0a790022c296c008b0a990022c0804008b01670022c0094008b034d0022c0d14008b05e70022c003c008b0bc50022c11fc008b001f0022c08ac008b05910022c2124008b05a30022c0d44008b03530022c1eac008b07af0022c2c94008b0a570022c1b4c008b05cd0022c2d8c008b04810022c0dbc008b0c450022c14cc008b0beb0022c06b40f41002f861c800be06be002f8001800be10ee002f8005800be044e002f8006800be06c6002f853c800be14b6002f854c800be0402002f80b3800be004a002f81a6800be0b46002f81a8800be14ae002f83d7800be0c96002f83d5800be03de002f8503800be098e002f8592800be169a002f8347800be069e002f81a5800be0572002f81c3800be0712002f8008800be0562002f82d9800be178a002f8302800be00ba002f8034800be0da6002f82e6800be16c6002f8202800be06de002f800a800be03ca002f81c2800be0706002f8632800be0a66002f8530800be0f42002f828b800be035a002f80fc800be18420776800fc30e4003f035f000fc000c003f0877000fc002c003f0227000fc0034003f0363000fc29e4003f0a5b000fc2a64003f0201000fc059c003f0025000fc0d34003f07ab000fc1ebc003f0b25000fc008c003d0025861c8009606be002581b18009604520025815c8009614ae002581a48009608f20025823b80096068a00258158800960b6600258008800960bce0025830280096002a0025802e8009611820025866280096010a00258045833320047000b0011c30e40047035f0011c08ac004703ab0011c21a4004704ed0011c12ac004701110011c042c0047062f0011c1fb406b5001f81a88007e06a6001f80058007e1872001f81af8007e06c6001f80018007e044e001f80068007e1532001f80b38007e0402001f852d8007e14f2001f83d58007e10ee001f85a68007e14ae001f83478007e069e001f81158007e0572001f80f78007e0b22001f82cd8007e0b06001f800f8008e068a002382f38008e001e0023853f8008e178a0023823f8008e00460025802e80096004200258016800960062002582d9800961036002582dd800960952002582078009614e6002582428009611ce002582f68009614c2002581d380096075e0025863680096042e002582a181202004703450011c0d44004703530011c30e40047035f0011c000c004708770011c236c00470a570011c1b4c004705cd0011c2d8c00470c110011c12040047036f0011c0444004707b5057f4007e1872001f81af8007e0006001f843b8007e11b6001f81a88007e044e001f80058007e06c6001f80068007e1532001f852b8007e0f5e001f83258007e0f56001f80f78007e02ce001f85038007e0402001f852d8007e14f2001f85a68007e0d1e001f81a78007e0696001f815c8007e070e001f81c48007e0022001f81588007e0b66001f85e28007e0c0a001f802e8007e0da6001f82e68007e16c6001f81b78007e002a001f81c28007e0706001f86328007e0a66001f853e81e82002b0a57000ac1794002b05e7000ac0d04002b06070334400360016000d861c8003606be000d81b1800360f56000d80018003610ee000d811380036169a000d852b800360d1e000d8115800360452000d818580036030a000d80c180036061e000d80068005608f6001581c0800560af200158519800560692001581a28005610760015826180056194a0015802e80056002a001f81008007e003e00238229830da003f0201000fc0eac003f04ab000fc089c003f000b000fc2d34003f0a57000fc30e4003f035f000fc1a3c003f022b000fc08a4003f03b5000fc21a4003f0111000fc042c003f05ff000fc18bc003f035b000fc2564003f01a3060c400561872001581af800560af2001581d58005609560015811580056061e0015800580056044a0015815c8005614ae001582d98005600b20015823c80056056e0015859d80d92001b0c390006c0d7c001b022b0006c0c3c001b02290006c060c001b01850006c0c34001b03630006c000c001b08770006c089c001b000b0006c0ae4001b0a570006c10e4001b00150006c0804001b01690006c059c001b01630006c0034003f0453000fc2f2c003f0579000fc0d34003f0349000fc11e4003f0477000fc0d14003f02b1000fc16cc003f0011000fc1814003f05e7000fc1794003f005d000fc181c003f0341000fc19a418e50015861c8005606be0015811580056061e001580058005600060015811380056061a0015821c800560b6a001581c980056098e001581858005606c6001583d580056002a001f85f08007e001a001f82ff8007e002e001f80d18007e0bf6001f81a68007e0af2001f81d58007e09da001f82558007e0216035a800bc0f64002f03d7000bc06b4002f01bf03d0400560016001583d580056044e0015861c8005606be001581158005601b2001580d0800560eee001581ec8005607ae001580d680056037e07a08006c0034002b03ab000ac13b4002b04ab000ac042c06b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x983d5800260f5e0009859280026043a000980a780026169a0009852b800260d1e000981a7800260696000981a380026045600098114800260572000981c380026071200098008800260b660009802e8002600c6000980328002600d2000980358002611820009800480066005e00198334800660682001982f080066002600198584800660c06001984248006600de0019800c801161496004585e5801160a0a004583f880116021a03648009c02d4002700130254400be10ee002f8008800be0456002f8114800be193e002f8424800be000a002f800d81d92000b04050002c1674000b09e90002c0014005f08cb02d44006e10ee001b81138006e0696001b81158006e010e001b839d8006e14c6) (ReplayFast.packedGroup 2 0xb006b0002c003c000b08c10002c3314000b0085000240026000e000981d5800260956000982e98002609fa0009827d8002609f20009800f800261872000981af8002600060009843b8002600160009811380026001a000981b18002614f20009852d800261532000981008002602ce0009801280026069a))))
def a21 : List (Nat × Nat) := [(2,0x2aa05042200cf05b01d809e04501f00f006e030010007c03a011), (3,0x35803901800bb02080c003a011), (4,0x2fc83901800bb02080c003a011), (6,0x3901aa0c002080c003a011), (9,0x8f015c09e03e01b808003e011), (10,0x1740aaa0c004f013c08203e01e00e0060022), (11,0x8003fc1f20ee072037817c0bb), (13,0x32e98d8ba25540e284b81e20ee06a034019e0ae04202040a203e01b80c005e00e), (15,0x7203801800bb02080c003a011), (17,0x1ac41ee0e005d820408201d), (18,0x18d01800b6057027809e04101f00c003a011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f80038007e0002001f841d8007e08f6001f864f8007e0016001f83d58007e0f5e001f80078007e044e001f81158007e0572001f800f800b60bce002d8010800b608f2002d8012800b60b66002d8528800b600c6002d86378120200430c390010c0d7c004303630010c08ac004308490010c002c004303ab0010c12ac004300190010c1ebc004307ab0010c089c004303c10010c2db4004306210010c052c00430a5d0010c17b400430bc70010c21bc004301b70010c06e4004309db0010c1e84004307a30010c0c140043018d0010c06740043011903314007e1872001f81af8007e06c6001f80018007e0016001f83d58007e001a001f83d78007e000a001f823d8007e169a001f852b8007e0d1e001f81c08007e000e001f80008007e001e001f81158007e10ee001f81a48007e068a001f841d8007e193e001f84248007e0756001f82558007e044e001f815c8007e1782001f86508007e1866001f802c8007e00c2001f802f8007e00ca001f80348007e003e002182f68008616be002185e1821ba003f0477000fc11e4003f0c9f000fc08a4003f0547000fc0d24003f022b000fc01dc003f0b13000fc021c003f0009000fc298c0901001983d7800660f5600198113800660dda0b228007c0eac001f04ab0007c0d24001f03450007c20ec001f0c390007c0d7c001f03630007c21dc001f02270007c002c001f02b90007c295c001f08db0007c21a4001f04ed0007c0444001f010b0007c1414001f035b0007c003c0033005d000cc16cc00330479000cc1aec0c41000f81148003e0a8e000f826f8003e1716000f82e68003e0e3e047e8003c30e4000f047b0003c0d44000f03530003c0e4c000f04c70003c002c000f07af0003c1eac000f02270003c2d34000f0a570003c0d7c000f068f0003c0804000f06d90003c19bc000f06ed0003c2564000f058d0003c1ddc000f0be10003c065c18650001861c80006000a0001823d8000606be000182c1800060b36000182c880006169a0001852b800060d1e000181c0800060692000181a28000606a2000181a9800060016000181b180006001a000183d7800060f56000180018000610ee000181138000604560001815c80006000e000182f380006001e000185e28000608fe000180008006600ba0019801080066005a00198018800660b660019802c800661036001982dd8006608f2001980ff80066056e0019815a800660cde001985b6800660bda001980a58006608ee0019831e800660bca001981a0800660cd2001980088006617a60019853080066149a001984de80066023a001982e1800660956001983178006606ca00198084800660b9e035a8008c0e9c002303af0008c0024002302170008c150c09010001861c80006169a0001852b8000606be0001834780006000a000181c0800060692000180018000610ee0001823d80006068a00018003800060bce0001800780006178a0001823f800060b46000182c88000606a2000181a980006072600018263800060016000181b180006001a000183d7800060f5600018113800060456000180f78000616c6000184e4800060da6000182ce80006106e0001826d8000606de00018240800060002001182f6800460012001185e98004617d60011857f800460212001181ad800460f760c348004c0e9c18890007861c8001e06be000780028001e08f6000782c88001e169a0007852b8001e0d1e000781c08001e0692000781a28001e0016000781b18001e001a000783d78001e0f56000780018001e10ee000781138001e0456000781148001e0572000785e08001e08f2000781588001e0b660007802e8001e16c600078003800261822000985e480026109200098619800260bda0009823b80026053a00098284800260022000984808136a000f03510003c0d4c000f08370003c30e4000f035f0003c1644000f02270003c002c000f022b0003c0ae4000f0a570003c0444000f010b0003c043c000f0c130003c2bfc000f035b0003c0d94000f0bbf02f64001600160005861c8001606be000581b180016001a000583d7800160f56000580018001610ee0005811380016169a0005852b800160d1e000581a78001604560005815c8001603de0005853c8001614b60005854c800160402000580b380016164a0005801280016069a0005800f80016000e000581d58001609560005800480016068a000582f38001614ba000582f680016000a0019802e8006600420019802c8006615c60019815b800661436001984248006606ca001980cf80066035a001980d7800660936001983d0800660f46001983e5800660f5200198182800661796001980d48006602260019859782cc2000b00090002c0d14000b0c390002c0d7c000b000b0002c0d8c000b00030002c089c000b000d0002c2a64000b01670002c001c000b0a790002c0804000b0a5d0002c17b4000b083b0002c0eac000b04ab0002c007c000b08770002c296c000b00250002c0d34000b07ab0002c1ebc000b0b250002c2d34000b0a570002c1a3c000b034f0002c08ac000b02b90002c327c000b08490002c001400330059000cc0adc00330a1b000cc0d940033019f000cc06b4003301af000cc126c003307a1000cc1e8c003307cb000cc1ea400330305000cc2f2c003301a9000cc044c00330b2f0598400161872000581af8001606c60005800f800160456000580068001614ae000580018001610ee00058003800160012000581a28001610760005800580016044e0005853c8001614b60005854c800160402000580b380016004a000581a680016193e00058424800160bce000583d5800160f5e0005859280016043a000585a6800160d1e000581a78001604520005815c8001600c6000580348001618de0005824080016000a00198242800660032002f83b2800be14c20ccc800cc003c003308c1000cc0d140033083b000cc13f4003303ab000cc311400330451000cc11fc00330323000cc193400330b8b000cc157c00330085000cc01bc0a3d) (ReplayFast.packedGroup 1 0x7e10ee001f85a68007e0d1e001f80028007e0702001f81a48007e068a001f81b18007e001a))
def a22 : List (Nat × Nat) := [(0,0x358039018004101f00c003a011), (2,0x3901800bb02080c003a011), (3,0x72035019e0ba040810407e01d), (4,0x2000f107703901a80cf06282b4152084), (7,0x6b132e98d01dc0e006f030010204101f00c003a011), (8,0x17e025810007883b81c80d40678314152084018009003a011), (12,0x3b583fc1c80d406782f8102041), (15,0xe284401e20e4060020408203a018008003a011), (16,0x1ac4ba00f107203841a80c005b827810808102080f806001d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1691 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1691 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1691 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1691 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1691 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1691 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1691 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1691 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1691 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1691 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1691 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1691 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1691 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1691 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1691 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1691 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1691 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1691 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1691 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1691 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1691 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1691 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1691 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1691 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1691 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1691 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1691 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1691 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1691 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1691 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1691 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1691 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1691 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1691 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1691 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1691 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1691 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1691 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1691 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1691 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1691 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1691 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1691 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1691 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1691 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1691 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1691 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1691 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1691 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1691 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1691 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1691 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1691 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1691 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1691 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1691 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1691 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1691 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1691 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1691 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1691 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1691 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1691 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1691 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1691 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1691 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1691 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1691 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1691 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1691 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1691 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1691 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1691 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1691 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1691 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1691 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1691 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1691 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1691 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1691 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1691 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1691 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1691 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1691 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1691 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1691 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1691 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1691 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1691 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1691 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1691 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1691 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1691 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1691 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1691 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1691 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1691 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1691 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1691 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1691 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1691 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1691 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1691 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1691 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1691 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1691 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1691 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1691 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1691 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1691 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1691 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1691 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1691 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1691 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1691 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1691 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1691 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1691 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1691 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1691 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1691 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1691 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1691 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1691 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1691 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1691 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1691 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1691 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1691 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1691 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1691 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1691 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1691 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1691 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1691 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1691 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1691 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1691 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1691 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1691 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1691 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1691 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1691 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1691 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1691 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1691 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1691 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1691 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1691 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1691 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1691 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1691 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1691 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1691 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1691 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1691 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1691 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1691 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1691 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1691 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1691 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1691 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1691 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1691 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1691 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1691 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1691 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1691 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1691 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1691 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1691 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 3, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1691 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10947) : outRef i%2≠0 → outRef i/2<1691 ∧ newAt (outRef i/2)=i := by
  by_cases he0_86 : i<5504
  · by_cases he0_43 : i<2752
    · by_cases he0_21 : i<1344
      · by_cases he0_10 : i<640
        · by_cases he0_5 : i<320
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
        · by_cases he10_15 : i<960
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
              · by_cases he13_14 : i<896
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
          · by_cases he15_18 : i<1152
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · by_cases he16_17 : i<1088
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
            · by_cases he18_19 : i<1216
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
      · by_cases he21_32 : i<2048
        · by_cases he21_26 : i<1664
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
          · by_cases he26_29 : i<1856
            · by_cases he26_27 : i<1728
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
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · by_cases he30_31 : i<1984
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
        · by_cases he32_37 : i<2368
          · by_cases he32_34 : i<2176
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · by_cases he35_36 : i<2304
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
          · by_cases he37_40 : i<2560
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · by_cases he38_39 : i<2496
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
                · have h := routePg39 ⟨i-2496,by omega⟩
                  rw [show 2496+(i-2496)=i by omega] at h
                  exact h
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · by_cases he41_42 : i<2688
                · have h := routePg41 ⟨i-2624,by omega⟩
                  rw [show 2624+(i-2624)=i by omega] at h
                  exact h
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
    · by_cases he43_64 : i<4096
      · by_cases he43_53 : i<3392
        · by_cases he43_48 : i<3072
          · by_cases he43_45 : i<2880
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · by_cases he46_47 : i<3008
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
                · have h := routePg47 ⟨i-3008,by omega⟩
                  rw [show 3008+(i-3008)=i by omega] at h
                  exact h
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
        · by_cases he53_58 : i<3712
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · by_cases he56_57 : i<3648
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
          · by_cases he58_61 : i<3904
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · by_cases he59_60 : i<3840
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · by_cases he62_63 : i<4032
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
      · by_cases he64_75 : i<4800
        · by_cases he64_69 : i<4416
          · by_cases he64_66 : i<4224
            · by_cases he64_65 : i<4160
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · by_cases he67_68 : i<4352
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
          · by_cases he69_72 : i<4608
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · by_cases he70_71 : i<4544
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · by_cases he73_74 : i<4736
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
        · by_cases he75_80 : i<5120
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · by_cases he78_79 : i<5056
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
          · by_cases he80_83 : i<5312
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · by_cases he81_82 : i<5248
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · by_cases he84_85 : i<5440
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
  · by_cases he86_129 : i<8256
    · by_cases he86_107 : i<6848
      · by_cases he86_96 : i<6144
        · by_cases he86_91 : i<5824
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · by_cases he89_90 : i<5760
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · by_cases he94_95 : i<6080
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
        · by_cases he96_101 : i<6464
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · by_cases he99_100 : i<6400
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
          · by_cases he101_104 : i<6656
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · by_cases he102_103 : i<6592
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
      · by_cases he107_118 : i<7552
        · by_cases he107_112 : i<7168
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
          · by_cases he112_115 : i<7360
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · by_cases he113_114 : i<7296
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · by_cases he116_117 : i<7488
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
        · by_cases he118_123 : i<7872
          · by_cases he118_120 : i<7680
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · by_cases he121_122 : i<7808
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
          · by_cases he123_126 : i<8064
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · by_cases he124_125 : i<8000
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · by_cases he127_128 : i<8192
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
    · by_cases he129_150 : i<9600
      · by_cases he129_139 : i<8896
        · by_cases he129_134 : i<8576
          · by_cases he129_131 : i<8384
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · by_cases he132_133 : i<8512
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
          · by_cases he134_136 : i<8704
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · by_cases he137_138 : i<8832
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
        · by_cases he139_144 : i<9216
          · by_cases he139_141 : i<9024
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
          · by_cases he144_147 : i<9408
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
      · by_cases he150_161 : i<10304
        · by_cases he150_155 : i<9920
          · by_cases he150_152 : i<9728
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · by_cases he153_154 : i<9856
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
          · by_cases he155_158 : i<10112
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · by_cases he156_157 : i<10048
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · by_cases he159_160 : i<10240
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
        · by_cases he161_166 : i<10624
          · by_cases he161_163 : i<10432
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · by_cases he164_165 : i<10560
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
          · by_cases he166_169 : i<10816
            · by_cases he166_167 : i<10688
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
              · by_cases he167_168 : i<10752
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
            · by_cases he169_170 : i<10880
              · have h := routePg169 ⟨i-10816,by omega⟩
                rw [show 10816+(i-10816)=i by omega] at h
                exact h
              · by_cases he170_171 : i<10944
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10947 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10947 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10947 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10947 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10947 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10947 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10947 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10947 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10947 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10947 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10947 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10947 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10947 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10947 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10947 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10947 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10947 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10947 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10947 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10947 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10947 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10947 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10947 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10947 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10947 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10947 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 27, newAt (1664+i.val)<10947 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1691) : newAt i<10947 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
