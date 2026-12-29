import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x905a4098fe64208fe11a710250fd0d650f943dc35743da41f8fdcfbf3f001f707d4fb907d0fb707cc6a71c18aae1d3cade3216413901a3f68fd4cca2474bb60d1cbb20d183452ebc3448fd0b2707a4993079c1e6261c98526101e314e452d14945240c5c1290ff03f70c3c30d0b081bd else (if page < 2 then 0x33ccd0257a4b662d595a12d78b605678843565c84758da4268ff963c147963555495b4102c36356d436056c02d954b952c5498204555554f904817805dd53a54d0ddc379924b3764deb4948ddb4e61247910a423906147d4380bbf440a441908a40a254c9694ee480e41e516590de421 else 0x523548e5be94a091b644790d2429907240f90053c64f213c74f596dc4f696de91a6463916a452913244690f643390a241b903a400499527e599166046d91c757d91ba57c178e470d5f45efd0bc43415aa5e310cb569d7a8912e44590f2432909e41a90363ff3b4ce015938cf533ecd03)) else (if page < 5 then (if page < 4 then 0x6a31de97799de56a25b127219b167051c927221c846df5c1b7059c246735c1d7061c1767219c76719b726dc1b6f6db5b6c6dadb1c6c61b266c79b1a6c659b96999a6369897565d5d75891ca47191be46c915644f912643690ae41e9046403543e47091ba454912243590aa41d9042402 else 0x7f5dfdf85cdfd37f9a1797f561d67f7616f7b8d444515544552a94b0529d4a94dcd36b4db53e44f8d3e27545d577581c2b8451bb16ec1baf8461bae8459b2d8215aa86a9a08a6a920876a8e08673a1d1378c1ccf7365d077869def7bf1efe6e75eff7bedb977bdde8277c1de46a41a8d) else (if page < 6 then 0x88121fb880e38f8f5218d855634f83f603c8daa03f8dadff98e9df917e7df908d263467b19ed67b163247b4e3878c75d808c55d8175f63178cf1c7e58a561f586966f70be2ee70b22ec8badbb86ede32e6ed632c8cadb326cc62ea8b9e2e18b81aad8c163016aae2fe551154c552d54a else 0x4b412306fe4a48b7552561cd869610183e608d81f5f557cb5f117ba5ebd7985dad7065bf56f15b7d6c45a6d5f7547941a4cb53184a191d04434fcd3e08ef53874d082f1cb6b268892c219c54d103c3640b7420505ee3bb8ef63bf8fa62a28eaa3de8fae25989622638e923dd8f5e1fc))) else (if page < 10 then (if page < 8 then 0x67a19e776c9b9e6e11b736dc5b6e6a39a1667a59ce6705a6b670d9b45b0581c56f0fcb556cfca55657a95504f8054fcbc52f0d6f756e09a0267d6d854e55380458cef46b4ce7518d1a92d450b32ced3942d150ac24acf8124809255064f7c505d3273ddc16b3dd416a3dd091e0534919 else (if page < 9 then 0x883cb8d8d363272df494981dd2398c592383a78f983a652e572f23e6848e1228bee2fa8be63d28f1a3c37c41f0d7c3df0e8e7ddfe77f23888c19dc08bde2f68bd63898dd19ab7e0a14b7da623a7dce1457ab20ef7a5a1d17a8e0e87685dc376e9dbe81addbd88a1dbc81a61bd6856061 else 0x4fa919276185f087114b3504e22e46c1bee57c649e3181c6d0099bdf4641a044bf92734b054c75965169462d29543f8ebd6d28011006890f4e25227457504d317ca685e216b95ef4055564983c88dd45f873938f61958599266498925a493924a491924248d00b1ad30571c6b804a20d)) else (if page < 12 then (if page < 11 then 0x77782638a9dbcf8aa22ab89f1ca077fda3866d5af18b69b5e8439cb38269cb76c0dc11889e22388816fe7bc22988eba27b7835e0c6b282955b89f1a7125ab20f81b0a6b2dad86ac60288885ad072762998a6dc4f7119c5c61d9a5a81060a76fcd89884b23a56191a2d887d6500e893d5 else 0x894134e0be220588b21ca694db487bd1b466919a458dca25e29b86c132e0b0f33a48e3231940d4b508e133b03373d75a5b5c2d50753483953a716810f3c3cd0a3141153f14ff11cc47111f04da4b916854be12e74ba447013e037123242590e5039b6b1d9d16b55d956f29fa58591faa) else (if page < 13 then 0x3e664a619493225a85e7a588e1ff80a4940524a02b76756aa32d5050478d59358c55dd457d04f5bd538b48a56a73fc55c20cfa26024bc3a04fd1bcc676da2f6a48f4f25314c031f8f8d520516c0e8c28f526cf3a04f4fb143a8f6a25e4bab37b917153a60f880b54986bc9ea871bdb85 else 0x23e8b44398847a3d88b4e51501737c09666639964367f9d84776833c6b097fd4ad1cc03e797713838c7f0abe49f3cd88c23a494905e908dd533548246a8fc63f141a569f110618b97501cc604c20a92b13f552b05df929109d99ec209d3762a8808c0e3a2e301e408b78b59af051032d)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x115d62b4aa4e773f3db8d686a09f5dd92564bac4770f4cb9613f507b2028f7f08251811df876725710db32a8c7c42382754f79a5f53403240cf53fa23493c352288df83a5d027a41a964df99c533f8b706ba61460599a941638576279006b4fb49031ae916a3d4022f4ecc36a12b03ab else (if page < 16 then 0x37e0c79122936e11ec27466c04335b200365aa22a58c314cf2d6a20b87f862f29a8d9131848703c20f09342c8e24b8d8180f422246f61c12544d0a573082311169ddf7bc5ab8752829433d8b5d500d1072ae895718f9a328f3638150183b7152d79a2d94ad4145c4fc37f5bf054a4093 else 0xd09b3c43841e23b64ee97399d8d32f94757b91d83622e36e0131b0f0128edf70f16e06379a3e636d8e061e53ad06015377735ddd6b69abd6284094537d4f34aad4518a693f56bf0cf84b29dd9894d7a03e0dd5f247d3ec7ba0ee63b71c5a5a090b75b394c477555a33a741798f01665)) else (if page < 19 then (if page < 18 then 0x5e1129e5b15996155c4df4a958364c54b5b6bd61014c59d09624995c6dd854e128805803d076057ac4931224ad14ff4b410f118874ea18a963e52ee7a841928a4e2920ef58b24598b792de214437309443e3da7b6abe1106e495ec2a311b27c99d9a7e79cc13b59e2667600611260ec6 else 0x657960666663bc8d15d107e69be6758dbe776463be814ded57d4e37063259468d5a1528d5e3628629ff68db63c13d961fd841d32e89f8a9373c500c502c81a5370fd97469b545cfdd5610404758f8dcd87b11f49525978365812ae0438ece6a3d18a2f623907bb499c7318b4c4f4d51d) else (if page < 20 then 0x2391bd95eb43e250397402c0d47250f017426584aa0ab92f76f51bda38221295e5d64724ccbc66b3d98964419b212d57b2922d6a52afcad9015c47468f18b976780c47385c34023979467e931a0241cff3b5d96e3f4d8c065856078a3162064d5d20734628b797628821b9e5858718d0 else 0x6a88aff69e8eca5464ecb6b71daf6c35d6408d0eee3bc42933b78ee13bccee06ccc15661893d005f5a1e00b60f739ca32058752942704eed4f3a323807d4125e76331877a1f98c7c0bb02562e265d9cdb7c2de9e01f18a84639b49743d608778cb2067813f35445a3054f623e37cd53e))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x3818da645e0b9b2af95a073e4b9773e1ceb03edee6643599a1305d593a2dd3c4b452c074d982703f04ce8a24e71749d2d887c9963391e23c41d212a65b59987fa8491380dd6175484f98765cfe4afd44162b1e416a5dbbb0435d8f0219a0e5e19ce07979a83518a2fc3b3095a012c929 else 0x8085a0b2beddc572fd89c04f8ed52aedcbd7641d8a73407b27b4a1f64ce42eb7a94e8d6491e1f4261a066d400b0892ccb232bd43955b95764b10eb851a946b67e4cb085dca6732b88107f084e185d8ead7a0cb923f603e70ba02e70bc5911533128b61801126c55b1463f9fa732fc0da) else (if page < 24 then 0x20454e249dc5050d394e37164ccf41fc04429c5974423c50668fd3b446692ea1b8004132b47ff1d61621875de554bd527f26095184ad4dc62e4445c8d561d8675d2ec4c5e0f461f929a63cc4f1876cc9b7f88f4c7971d503b2590b61fde1e19110d265bd5050cb1cd2379570c81ee1da else 0x7fa56281a503a784f980464952d0860068f4611b3f582e2a0474e2664a8e17136dce4f881d923094df652090f427c952c67dbc48d85f1f7263940f0018c81e206125111098be2c6c10c14201113d492d353ad2a63210e6f2c2e0bf4e954e165f8ddd4b5c0d8624dca31bbd39645bd2e2)) else (if page < 27 then (if page < 26 then 0x44cd34447b0d5640a49c32f789e23490c2d47d4d60451914144e8a49302d20235b957c30f95c1508934a47ecd6840bd033162c61317e45ea169860d181c5cd15cd5721770a0e34ccfef350111e30690062868f9b3b50d0a73f0c7705806cc7290e6e5c358661e38d9c355cd6f7a6d990 else 0x3f525c496d8c32f6d8b071044907ea13bb3bc93ba6184ea239d407151fc4a165546ce37d8df7665598764c992e1d0193d64a84c41e187a139cc7aa2725338174062a8a985e6170817c316c62b48952263170d8f29945435165224412e3538aba2ad8abd633516945b309112c4780d4d) else (if page < 28 then 0x3bd0df45435fae03a00e068252f42a00a8d37d5005038ccac03d577b461c0ba4b80e2b16b85fb462577a1a65f565b0dd247489bbf47456e62a48e1c4b34add4aa977938d800100d4812146922258bcc6c0345a003d38e3038e40b602fd2a1132929633c405112cdf4d8a2951a3b34956 else 0x92b11cd328cb372b08c0d2d19768473d1ce2bdd1cc5d651a546bd18638b0eef37c0e3d467d1b80d480e72a20ee33b900d371f0d07323510f)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x54fd8a77498cea61000bc63a4e7946edfbc469d19a54bd1b73c0dfb0343c09364d4bb8380dd11013130f59b1968687479239645f84fb07bd1ef1ef968894263bacada71f51b04cc0b42023451a46d51dc030d2f61cf55482bf8f1217dd1b41d047442dc0e5a46e97b71d008de4c8d201 else (if page < 2 then 0x93d5955598187f5ed96416fe987e7ba083d39ac80d4ba4e0e16f5d38237ce7b20f8e7c725c5f645424f51260d047e510b77479e264b544114b053ef93d52f54b6e4f593d5f9233ac84793d400013512694de993f7ce91e41be84813c1c0dc37f1936387c967611c8406884efc774d32f else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d554b124ccca44f5d4539b4d1634800ea93d4ae12bd64f55eeccc7348ca994d98aab50944ce1b6884520d085420ce4f52a71e89)) else (if page < 5 then (if page < 4 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d4cd393d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5) else (if page < 6 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5))) else (if page < 10 then (if page < 8 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else (if page < 9 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5)) else (if page < 12 then (if page < 11 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5) else (if page < 13 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else (if page < 16 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5)) else (if page < 19 then (if page < 18 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f55c6a4f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5) else (if page < 20 then 0x93d64f593d64f593d64f593d64f593d64f593d4c9293d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f533164f593d64f593d64f5))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5) else (if page < 24 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d4ca593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5)) else (if page < 27 then (if page < 26 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5038e4f593d64f593d64f593d64f593d64f593d64f5 else 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5) else (if page < 28 then 0x93d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5 else 0x24f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f5)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x12f08ecbc2332f088cb423f2d088f103680c405bb405a02b006eb01d80bc057ac05a02b005eb01d80b4057ac05e02d015de02d015802fb01780b40572908fca4223f80dc05e027ce037017809f7017809c00f9c052027003e701b80a404fb80a404e007ce02f014809ef014809c00f84042019008e101080740238404201d00ce1010807c0238404201f00ce1010807c03b1f08ec7c2331f088c74223840ba02100edd010807402b6c07601f00df601f00d802ed80ec03a01bb601d00d802fb00e806c017d807c03a01bf807403600b8c844708164042019ae03700b801eb80dc03e017ae01f00b801f700f805c00f5c06e01900bd700f806402fb807c032017f806402e0079e02f00f803e780bc02200f9e01f008803ef00f804401f7804401e00bb403a00d002cd016804401b6807402200d9a02d006802e6807401a00b920190088026480a4012007,0xa4d0a370a210a0b09f509df09b109830955092708f908cb089e0871085b0845081807ea07bd078f07610734070606d906ab067d064f062105f305c505af05990583056d053f051104e304b60488045a042d040003d403be039003620334030602d902ab027d0250022401f601c8019a016d0140011300e500b8008a005c002e0000) else (if page < 2 then (0x1740b604d00ee102e816c03b840ba05b026f90308164033840b204900cf90308164093840b205500ce102c815c033840b2057024f10288134023c40a204d024f1028813c023c40c2051027d3c23f4f088f1037814409f4e03701780a004f025011801d9e05f028813ef814409e047cf028813c09734096045006eb027812c017ac0b604f025cf026812c0176c09e04d025d90248114013a40b2049022d9028812408b64092047022e7027811c00f9c0ae04f023d7027812408f4508de2819408a005c502a811400b8a06502a8117140aa04d022ff01f80bc03ffc07e03700fff01f80dc05ff80dc05e01ffe03f01d807ff80fc07602ffc07602f00fff01f80ec06ff80ec06e02f9d84be7611f9d8477f81ec07e03b9d02e80f403e01e00ec06402abb03d80ec037ec07e03b015cdc25f3708fcdc2333605b00f8070037019009802d3605b01d807c03801b80c802d6e07701f80df880c405a011e203101680a7880c405e02d9784b65e11f,0xb550b270af90acb0a9d0a6f0a410a1309e509b70989095b092d08ff08e908d308a50841081207e407b507870759072b06fd06cf06a106730645061705e905bb058d05770548051904ea04bb048d045f0431040403d603a8037b034d0320030a02f402de02b0024c021d01ef01d901c301ad014900e500b60088005a002c00160000) else (0xf606b02d80efe81ec0b603bfa07b035816ff81f40f603bbc85c6f212fbc84a6f211fbc8476f2119bc8447b819c0ae037fe07702b80dfc81dc0ae037f207703380dfc81dc0ce057fe07903b80dff81e40ee057b88586e214fb88526e213bb884dee212fb884b6e2129b8847ee211db88466e2111e206f02780bff81c40de02ffe071037813f881bc0d604fe206d02680b7e81c40da02dfa0710368137881b40ca02de206d0328137e81c40da065e206d03580b7881b40d604dfa07103681af881a4092029f207103480a7c81c40d2049f20710348197881a40ce029e20690338127c81c40d2067b084dec212fb084b6c2129b0847ec211db08466c2111c205d02c8087f817c09e01ffe06102f813fe817409a01dc205d02a8077e81740b601d,0x8f808ca089c086e0840082a081407fe07e807d207bc07a60778074a071c06ee06c006920664064e06380622060c05f605e005ca05b4059e05880572055c052e050004d204a404760448041a03ec03be039003620334030602d802aa027c024e022001f201c401ae01980182016c01560140012a011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x2dc13e097043eb82dc132097d704f826412f6e09f04c825e7c132097043d8824411a089b1050824411f6209104782268412208f046e782bc13e08fcf057824411f9e09f048823f3c12208f045d882b412208da104e824411b9a0ad04e82373415a08d042e682b412208dcd04e824411b5a09d04882373412208d042d6824411a0859d048823410b9a0ad046822f3413a08d045d6827411a08bcd04882341175a091046822e7412208d045d882a4122089a104c8244113920a904c822724152091044e48264122089a904c8244113320910448216a4132089043d4824411208799048822410f020790388186040fa071030c081fc0e2061bf85f6fe179bf85c6fe161bf84eefe137bf84befe129bf847efe11dbf8466fe111fe07b03b80fefa179be85c6fa13bbe84befa129be847efa11dbe8466fa111,0x9b209830954092508f608c708980869083a080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a051b04ec04bd048e045f0430040103d203a303740345031602e702b80289025a022b01fc01e601d001ba01a4018e01780162014c01360120010a00f400c600b0009a0084006e00580042002c00160000) else (0x1fe0bf057827ffc17e0b704fff82fc16e0afbf05b82bc13ffe0bf05d827ffc17e0bb057df82ec15e09fff05f82ec16f7e0bb05b827efc1760b7057fd02f81780bb05902a81357c0bc05d82c815409a01d7d02f81780bb05902a8075f40bc05d82c815409a01d7d82ec13603bfb05d82ac077760ab04d80eefc17609b01dfb02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806dee0b704b80defc16e09701bdc82dc12e037b105682a4123620af0548246c415e0ad048f682c415a08db105782b4157d60af055822eec15e0ab045f582b415608beb05d82b4157760ad055822fac15e0ad055f482c4152089b105782a414fce0b7053821edc15e0a7043f382dc1520a7b7054829c10fce0af054829ebc1520a7043db82bc1520a7e10508264123c20a104e82478414209d04cd08274132091a104f82641234209f04e82468413e09d04cdf828413e097bf050827c1377e0bb04f826f6c17609b045ed82ec13e09bdb05d82741377609d04d822eec13e09d04df08364142099bf05b827c12f4209f04c825f5c16e097043eb827c12e087,0xcd10ca20c730c440c150be60bb70b880b590b2a0afb0aa50a4f09f909a309740945091608e70891083b07e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x1fe0f707382dfe41ee0d705bfc83dc1ce0b7ff07c83dc1affe0f907b839ffc1de0cf057fe83b419a0adfd07683ac19bf20e906482a6020e10688286020e106c8346020e106e8286020e106e8347fc1be0cf04fc041fa0e106efe837419a09dfd070837413bc20dd0668277f41c20dd066f083741b60cdf906c8324133f20e106c8267841b20c904cfc83841b20c9e106c835c133f20e106c835f841b20d7064f0834419a091e10688334193c20d106782474419e0c9048f0834419e0c9e1068833c19bdc0de068033c1940c60477703781a00cf065031809ddc0de068033c19408e0277703781a00cf063023809dde0cf047813fb419a0c5046f6834419a0c5cd065831411bda0cd06583177419a0cb062f5833c19608bdb067832c117d60db067832f3c19a0cb045f5833c19a0cbdb0678334197d20c90628227641920c5044f483641920c5d9068832418bd20c90638317641920c7062eb833c18e087e706b833c18fce0d7064831f3c1920c7043eb833c1920c7e5062821408bca0d506281175419a0c5022ea832418a045,0xc610c320c030bd40ba50b760b470b180ae90aba0a8a0a5a0a2a09fa09cb099b096c093d090e08df08b008810852082307f407c5079607670738070906da06ab067c064d05f705a1054b04f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x8a00d002c50048016c00fc58e07c506271408901040ff81ffec0f7f2079f703bfa81d7bc0dfda06deb035f481a79c0cfca065e1030ee81776c0b7b2059d702bea8157440a39a04dbf01fdc80e6cc06762031af017d680b6ac0574e027a5012d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c3801e1400b0107e83e41c30107f83e41c30107f83f41c30107f83f41f3fe0fb07b82fe020fd0768376020fd07a83b6020ff07e83effc1f60db05dfe83ec1b60bbfd07d83ac177fe0fd07d836ffc1fa0fb075c041f20f5074ff83dc1ae0b7,0x6e806c706a60695067d06670651063b0626061105fc05e705d205bd05a80593057e05690554053f052a0515050004eb04d604c104ac04970482046d04580443042e0419040403ef03da03c503b0039b03860371035c03470332031d030802f302de02c9029902690239020901da01aa017a014a011b00ec00bd008e005f002f0000)))) else (if page < 10 then (if page < 8 then (0x4e825410b32095042ce826412b9609b045e5823c1179608d045d582341173608d045d3825c10f8a0a5042e2825410b8a08d042e2822410b160878b042c38217c81d40abf40f2075f606b025f7033809fb819c08fa40ce027d2067023f7034819fa819408bb40ca025d2065022fb02d806ee816c037ec0ba05bba05b025df02b805ec815c02fdc0b2057ba055022d902a81168806402a01300900450027d01e8077e80f405be80b403bf407a03bf407602df203900cf901c80a790148067c80e406fc80dc033c80dc053d402bd404b28057d00af501cf2025f4073d80dc0679405a025b404a005ca029012d2025002da029012d500e80572015002f4032015,0x7f307d107af078d076b07490727070506e306c1069f067d065b06390624060f05fa05d905b80597057605550534051304f204d104b0048f046e044d042c040b03ea03c903a803870366030f02ee02cd02ad028c026c024b022a020a01e901c901a901950181016e015b014701340121010100e000c0009f007f005f003e001f0000) else (if page < 9 then (0x10007c83d81ca0c505c4e80f403e01e00ec05401ae2839419bc507283263c05902b80f804001f00d4780bc05b01f00ec04001f00b7a83a01600a90535c0100071036018409e030017f1419a0c9b802000e2068030813c06002fb002000c205e02e01400412e03700f806002f015009ac006102f01700b00500105c010007103601a00a0030a9050026412c094048fe83e41ebde0eb055f683ac157ea0e5062f6839418bd20e5062f5839fac1cbce0e5fb06d826f6c19609bdf06d826f741b609bfb06e836fdc1ae097d906b825fdc1b20d7d906b831f5418a095f506a8317741aa0c5d906a83176c1afae0d5e406a03301900c50427e82f413bfa0bd056de82b413bfa0bd05dde82ec13b7a0bb056fc82e4133f20b9054dc82a4133f20b905bdc82dc133720b7054fa02f01700b20520253d412b4a095bd04ade8296e412b7a0b9b304ad98296ec16e0b3ad0528216b41520a5,0xa950a4b09f409d109ae095708f308b70853083007cc0775071e06c706700627060505e305c1059f057d055b05460531051c04fa04d804b6049404720450042e040c03ea03c803a603840362034d033802ef02cd02ab0289026702450223020101df01bd019b01790157010e00f900e400cf00ba00a50090007b0066004400220000) else (0x71416e037b801c40d6068028013c06002dd805c028013209604a5b024006c010e202cf8a0bb01dde010007d03c81d80d0038ff077039c1bc0d705f02ebab1c0c0e206d033011405bea0dc0500274119c50328137811ac6d30270039da0eb05802bc14c08eaa800a0030013701780a004e82681197004001c40dc04f02680c005bb80bc0500274134085f007403001700ae05602a414c0a401875638181c40de064017dc010007103701a009a030be02000fa0740360170079d58e06071037819009f2c038819407602f016f5638185c01c808003881b80a004901800b6000fa07a03a01c40dc06c03400f0061d58e5a0cd05e02b414808c01d80bc057c00d006002c013c09c0488238118020da05d027813608ae406a033019004401200500180097701100480140060025e40e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028b5057f04e0072d415fc130018e5870307201936d1ac41a8054eac72d07501aaaa022810800a00268832e8320091dac1f0078e202eb8803ae202db88036ed60fe03f76b07e01f3571a1f44197f4319771b17ef1a17e6fd174efc1746d315feaa02181080060025c027c13a09904b02223804501e008003a01a002f702ec1600af053023bf81f80f007083781b80d00600282000f9072836018a0b8,0xf470f240ec00e770e480e320e0f0db80d620d090ccd0caa0c920c6d0c240bf20ba90b450afc0a7f0a3309dc0985093908ef086207e5076506e806ac063d05f3059c056a0538050604d404a20470043e040c03da039b03690344032e0318030202ec02c702a2028a0272025a0242022a021201fa01e201a3015a010300ba004a0000))) else (if page < 12 then (if page < 11 then (0xf606f03601ae0c604b4600b002000c80580110107e03e01e00e00606e02f014009d04a0232020fe07c03c01c00c08083f81f80f80780302000fd07a03b01b80bce0060028413c09804870030014209e04e0262b813c090047822810d880a404a0230110085e805c02c01520a40447603701a00cd06503132815409a0470230117f40ee07603ac1940aaf006002c41580a80487803001620ae05602a3c01800b105702b0121d00d00648318188088ec06e034019a0ca0464001f20f607a03a01710007c83d81e80d805c7c83d81e80e806c02e2f808003e81e80d805cfa06f03701b60ca04d7f83e81ec0ee06f02fa000ff07d03d81dc0defd07d03d01d80dc05e7c03641ac0d40640263801b20d606a0320131700a004c82581280889401a00600290130022f008003c81d80d0058fc06e83681a80cc04e6f02f813e09a04b023b4016009104702301112c03600c005a02a0067403601a00c906302236017009904b0250111b00b8050026412c088d0050024411c08c0447083781b80d80680282000f907a03a01b00b8d805c028013209404460028413c09c04c0242000ff07b03b81bc0be8003fc1f40ee06f02fb7817c0a004f825811dbc0a004f826812c08ede05f028013e09a0476402a012008904302131814c096047022010fd00b805802a414c0a4f807803a41cc0e40547602f015a0aa05202333015809c0468228109e00ed07503901980ac8003f41f40ec06e76b08003e81ec0ee06f01fb8a0c9042c001fe0f907a039c1b00b8d620d5030817c09f1c01d807c03a0190065e010007903a01c40ce037,0x124011f711ad1163111a10d01086103c0ff30faa0f610f180ecf0e860e3d0df40dab0d620d190cd00c870c3d0bf30baa0b600b170ace0a840a3b09f209a90960091608cc0883083a07f107a7075e071506cc0683063a05f005a7055e051404ca0481043803ef03a6035d031402cb0282023901f001b3015a013700e000a100570000) else (0x8003fc1fa0f406682eeec07e03b81980ac0368d016807401c00d802bfc1fa0f907402de000fd07d03b0173fc0f7073035816dcc0b6057029c10db40ba04e026c115b40ba04f0270137b409e04e026c115ac0b604f025c10dac0b604c025c10df80f807a83901a90007f83f41e80dc05dc780bc03e01b808003e01a00cc780fe04f01f008003e01a008d80100071030817809a02000ed8010006102f013c09202000cce817407f02d80f807603200ec600d204902280e004001900a460092038010006402c014bc02000f207603881940717004001c40d806802780c23006102b80dc04001900a5f010007d03a016c07601d8e017007802000e80500172c03881b007602f01680933c1920a604b0238110087bf02000fe07a03b01b80bd7e04001fc0f407603700faf808003e81e80e806c01e4700b803c00e806802800cb002000c205e02c01400416004001840bc05c02c01425806c01e00b40540240064b007803001680a804800c9401a007003001480900117804001e40ec07403400e2fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c01f00d005801d1e02f008003e01a00b003a3c05e01f008003e0160074b80dc03001780a804c00eb801c40dc06c03401400617004001c40dc06c0340142e008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c00c8c016007002000c80580291801c008003201600a00223803c01000740340140064700b803c010007402800cb705782a41480910446803141400910470216e014009d04c8258111b80bc0500274134094dc05002741340940466002fc1740b6057027bf81800bf05d02d815dfc0c005f82e816c09e,0x145c141213c8137e1342130512c9128d1251121511d9119d1161112510db107710130faf0f4b0ee70e830e2c0dd50d7e0d270cd00c790c220bcc0b750b1e0ac70a700a1909c2096b091408bd0866080f07b80761070a06b3065c060505ae0557050004a9045203fb03a4034d02f6029f024801ff01b6016d012400db009200490000)) else (if page < 13 then (0x4b809e03e01d80c005e02d01376a381c780bc04f01f008003e016008ce817407f02e816c07c03c01d80cb5881680ac054e106f037019e0c90500267fc1bc0d0067832815e0910277f83f41f20d805bff83841b80d806802823c05e01f00ec04001f00e805af808003f81f40d805c01dfe83841bc0d80680283841b60bb0500274129ac41ae05a02a6b10b0035010006102a013c09a02000edf8074039c1700b705802b40518d816c0ae01b00bb2f8320091a2419c04ed120cc0265f805600b2fc02a0051b6c1b405ac680b601b63405700bb5883581a805602a5fa05602a0058028d0e0ce0660138099c401800bc05202000f8064017fe0fd07c83701771802c00dc04001d00c805a3803c01000740340190065e010007903b015408a038e105e02741340940465d827c13a091042f1419a085ee06f034019e0ca04b821e5007103380dc0600290124780fe05b01d808003e016be02000fa06c03081540791c03e815407602000f80765007103280e00600290135f010007d036016c09a03bb802000e204f02680bc05b1c02e00f003e01d00c80325003701800b40520260045f010007d03a01c40d603b94012407003001480980491c01e008003a01a0088016f207603701a00ce0460134b40f406e03601ac09402a9481d00d806803281100497103b01780b0057023005afa07a02f01700b604a00d5f80fe07d038813c07601fb801fc0fa07102800bc05b7e03f81d80e206102780fa000f907a03601920a9f907083781b80d00505f00fe07d0388194077ce0c905b82a41480888003fc1f20d505b8267b817c0af05502a411d760a004e825012208b,0x12bb1257123f11db116a113810e2107f10430ffa0f960f3f0ef60ead0e7b0dfb0d950d560d310d0c0ce70cc20c9d0c780c530c2e0bef0bb00b710b0d0ad10a7a0a2309cc09830947092408ce0877082007c90772071b06c4066d061605bf0568051104ba0463040c03b5035e030702b00259020201b8016f012500dc009200490000) else (0x2000fa07402d80ec04001d00a7d03c81c40dc05002480c0033fc0ec071030816009e03e0104780bc03b010007c02c00e9601c40d603b01800b40497804001f40f205701b80676c17c0bc05d82c815403a9601b008a03c01800b400b740ae05602ac137d58e2e0ea07301c40de04fdc06602f01580a004e8250120084d6206102f815009fe80bc05c02c815a099042f101f2091f906f035c19e0c905b825a3803b016808003a019005ec02e013a09904882235883c00e17004001c40dc0670308124061b80bc04e82681280919701c40d603e01d80c005e026d6206a03301935881fc0be05400fc7c10007d036017007602000f8076aa00a403200a004f57358eb1011eb1009d8010007103081700b604f01075638185f010007d03881980b803beac70303e81c40da0668003081780ae05001b8080032014be01f40f407403601840797c04001f40e205b02680eef807f03e818409a03b016e3405702a006e027c6c5d105702a006e027aa811c01d80b405602000e806800db00b70500264122087c680ae05600ec0575f8120010d620e00305540880140092030016808003e011cd05e02c015a0aa0525c010007f03881b009e030008dc010007d03881940a004901863406682ec05c02c01475638185c00fe07d03881900a004901875638181fc0e206f0327f03e81c40ca05002480ec0611802b812406e02000c8023601920b804c825810b7004001fc0e206b02680c0023f20e705f02ec16e09601b4700fa05b01d808003a019aa804f008803c00955022005002781140600200088033880e406a03301900c5eac7032aa04b80dc06401f00c005e02d0070012aa00bc02200f0026d83341760a004e8267880e406a032018a08488013c08a030016808002200588014009e030016808002200b,0x1472140f13ad134b12f4129d124611f01199115d1104109410550fff0fdc0f860f2f0ee60ec10e5d0e140db00d7e0d3f0cce0c8f0c770c5f0c470be30b700b240ab40a5d0a0609af0970092408b108680829080407df076c072306bf065b060f058f054304e1048a044103dd0387033002f1027e0234019a015b011200c800640000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x8801c409a02f016808002200eee07303781ac0d0067832819004eb802000e206e03281140616004001840bc05502280831a02d815c0a8013ed83341780a004e82501178a0b805b02c015c0a9042c001f20f407803601900c505c02a3ab1c0c1cc0e40330193ab1c0c2fc08003f81d80c805e01d80bfab1c0c2e00e403e81e40e206e02800c37017807c030017809804001f00b003a000e206e036014007803001680900196e08003f81ac07803b01b80c005e01a8003e81c40dc05001f00ec05e02d00755404001c40ca05001e00e005a029be04b010007d030813406002d008df01780ad05502300fa07a02e0096800ec06002d012004401c00b0045f025808003e81ac076030016d54088013c092030016808002355022005002780b4052020008f1010007903a019c07c02900b4b80e206701f00dc06002f0155f023808003e816c07602000ec001f40d805501d808003e01dbb03f81e40e203b01b80bc053c40be81a00600290100064011d00d805b82a414009904400df3c1920b70578258110087be01fc0fa07403881ac0791c01d808003a014008802e3804d01d808003a019005de00f207403881840920388c016006e02000f80640297804001f40f205802b80def808003e81b00c205b01dc600b005701b8080032014f6077039c19e0c905b82a7f419a0a004e8268123c407c832415a0a904cec032416e0a004c821fe41ae0bb05b827c06d760a004f8274118085be02000fa07a02a80763807d02a808003a01af906482a414c0a40447f83ac19e0cd05d82b65803001680a803a005b7054828013a099043dd204e0240038010ba4098048006002174813c09800f006358955023c0d402f015007c02000f807401c004eac7030be05e00fa07903b01c4076038e806801e00e0064030014809804801496047006002d015008003a01a008df025808003e81e80e203b01780b6000fa07903380dc0600290124400e2061018008002200e0045f80fe07903881b80bc03e01bc400e2061018007c02200e0064780bc03e01d808003e01d0074001f40c205e028007403200c,0x17e0177c170c16b5165e161f15c91573150214b6143613b6133a12bd124011c3115010df106e0fff0f9b0f350ecf0e6b0e070da30d400cdd0c790c160bc00b690b120abb0a640a0d09b6095f090808b20869081f07d6078d074406fa06b00667061e05d4058b054c050d04ce043403b4033802c7025601f3018f012b00c700630000) else (if page < 16 then (0xe200fc03f1c02a811407602000f80763c05e01b80bc04001f00c803bd817c0b7053025806dabc23c0e006a015009e03e010007c02c00ee205e40d00300148080032008e203901a80cc06282122006102480c003201100765f0e28156b012006c02800c005c012004d620f803081680b2054e203fc17f97c38a0cc06475638185f010007d03d01d00e206601e7030bc03f01f00f003901240330007c83941ae0c505c4001fe0f907a036016f740120010ba009800c5d004f007ae80270039fc0fc07c8300023740b4e022ba45a90115d22d3827804401e8003e81e40ae03701000640297004001c40dc06502800c35881ce000e206e028013407803001680900190007e83e41ec0d805c6e02f013e09d04c8233f41d80db068033c19a08cc680b605701fc07f7004001e40e206e02800c0053fa0cd0500274128091bc03e01c008003e01900b005001c00888018409a030016808002200ef907b03781ae0cf064825bf41f40de06d833c19a09ad006782bc15a0910460223fc19e0bb05782a414c091fa07103701a00a003001480980117c04001f40e806c0268076c008003081780b805000cde010007d03c81a00ae038be02000fa07403881ac07802b8003081780a004d01680740333605b01d807c037013005bf81e40e204901b8080032014008e5f0e282172f87141cb97c38a0d5bc02000fa07903401600711c02e008003a01a006714180051007e5f0e281975881e40b405900cc600f205501b808003e019d6212e03d81dc0dc06401f00c005e00ee206502780f807602f016803b58817c0a804f00fdd82c015a0aa05202332f8314098048022d5402780bc01e004,0x12f412d1127a121611cd114010dc1092103b10160fb40f680f450f130e930e2d0de30d990d740d4f0d2a0d050cc90ca40c7f0c400bdd0b860b6e0af10aa70a5e0a0809c90965091c08a0083c07e60790073a06e40675061e05c70570050c04a9045203e303be03990374031d02d302a3027e023f01e80168010600c7007e003f0000) else (0x2740ba01f00ec06402d00d002fb81d40b005782b014c08e0454e817407f03e80f80760320154600c2049010006402c007ba009e048018404374013c0980480086000f90780354140099048ec03241520a004c82535885801f008003081780a002000ee5f0e285f810007f02780f8077c5075836c1780bb05902a813597c38a0d106782473c1920ad05002741220880427d837c1ac0d4ba009801b808802e00a002648244114089afc03700c805c014004ba009c04c0184043a00ad054828012208edb60da02be7827c11e084cd056823410d9e09104782133c15e08f042450218109ac42fc08003f81b80c805e02a00f806f97c38a005cbe0c5038814409e045f606f035c19e0c904c825bfc1ce0de06c035c18c096d8050026412c088f0068030015c0a8050024411c088ee06f035c1a00cf06502a813408e046021358974013c084027803c009ac42fc0e406a02000fe079032015009e03ed6217e06a02000fe07903701900bc05401f75638185c010007d038819009e0490187e836c17c0bb059027c075fe0fa07c83b81bc0bebc02000f206502c0114071ce0c905c02c015e0a904458010006102f01600a001d8003c81d80e206c034016009e030e284001f20f407382dc164096ff07c83d81dc0e106782ef2f87140d4066bf45d105602a004bfe0cf05f02c015e0aa048dd204f027013001e00af56381847c0fa07903b01c4076038e203e815e0ad04d5d204f0270130090010dd204f0270130061010ef02dc14009f04d023b5885801ba0d604e82000bc0580286b103881a80d2045014e5f0e281680ad7c04001f40e206502e00f38a0f605c02dc1640a604b6b106b03500f2059024eb10b003e010006102f01680a0020e2813400bac43880ff07e8387ab1c0c38a0ae04281c40de04f,0x146a140613a3133f12e812a9126a121311ca115710f1108d104e0feb0fbc0f630f340ee80ea90e600e3b0e0c0ddd0dae0d7f0d5d0cdd0cb80c6c0c160bc00b840b140a8a0a3109a409170897084107f807a1074b06f40684062005ca05980559050304b70444040703bb036f032602b30267023501de0187013b00c800a500660000))) else (if page < 19 then (if page < 18 then (0x35887102e207d03c81c40c90007f03d01c40dc06c02f014007c030cba1c507281579019e0be05b82c015e084ba409c04c024002a010b603b01b807c03801b80c806002f013003ae0080038819409e04501876b08003b81c80de06a02f80fc078e2833413e091018e5d0e283581a806102c8130033d00b00548298111f20f607a03a01b00a9f006002b81580a8018e6827c13a091c8054029c1300890426a033c1760b7050027c109bc0d6050027c13a098047022ed4155412001200863405d02b00dc03e01d80c806002f00d003aaa01780b803e01e007c03a0190070030009ac4aa811e042015009e03e01b808003e0048003f81b80c205902b813c07c01f008f5638185f01c808003e81980c805b026ee030817806e03001780a403e0190076e02f00dc06002f014808003e0190074001fc0f204f01b80bc04001f00cfd03c81d80e206e034013c09a038fa07403881840bc05c02780b40330006102a814008a03c0100074019a00b704e826412208e0440212fc08003f81c40ae04f01f00df6c1a00cd04e826412208e0426783341960c50500264122084cbe1c50b801fc0fa07102800c3fc1fa0f9072036c1800b604cd5409601b0076030016803000d0007f83f41dc0e406f035017d0007f83e41dc0e406f035017d0006102d814007801f00e8033781b60cd04f827413208e0426781fc0fa07102780ec05e02de202000fe04f017808003e01a8003f81d809e02f010007c035c507f83ac17c0bb05902b65c07102780dc05e02900fc780fe06101d807c03a0168003c81d80ca030014809ae013e09d04c824410f9e0cd0500244116088ff07e83ac19e0cd0556d833414009d04c822ef808003e81ac0b604d8e017007601f00e8066f807d03c818409a02dd506282ec14009f04efe836c14009f04e8252000ff07e83d01b609ddc056828013a094048e002781300900308087f41b609f04e8266dc13e09904882165c072037019007c03701800bc05a01200700123c05e01b808003e01a00776b0e203f81f8020,0x171e16c51648161615c0157414ea1493142013e3137d134112f812af1280123711e1117e113f10b210250f980f1b0e9b0e1f0da30d330cc40c550be50b820b1e0abb0a5809f2098f092908c5086107fe079b073806d40671061a05c3056c051604cd0484043b03f203a8035e031402cb0282023801ef01a6016a012e0096003f0000) else (0x1a80cf05f02dc14009f0427703901bc0d4067832412208402772033c17c0bb05802bc109c407e83e41c3c20dd06b03375819a0bb0500274123c20dd06b0277701ac0bb0500274119c405782b4123c20d605d828013a08cf906d035016e0a004c8253880ff07c8387981c80cd05d82c015a0a4f906d03641330007083781a80d0064828013bfe0e106f8353b81c80be05802bc15208e0426a033c17c0a004f8274109c20df06a033fb41cc0cd056ff837c1a80cfff077839019fde0e406782bf7c1a80cf04fed03581a9d40e60725d2096027012006c02680f006002d0127f83e41e80e806c02dfe41d40e9054f10067fa0fa07a03b01c20bcd621c404001f40f201f00e80678419e0b0056826412397838814006002a0060028d6217804001f40f206802e81680717004001fc0e206502800bc023c401ee340e200b8058028e203f41c20bc0568274123c407e83241600ad054822b5887101f207c03071015a0a9048dd208f027813809001f00ec040016008003a3c03e01d808003e01d00b003b5887101fc0fc07c03c38809d04c8247681b20c904ceb03341760ad05002778181f40f606603200ef58871025e07d03c81c40c9fe0d406782dc14009f0425c010007903881b809e0490186b12aa04b80dc06402780f806e0300178013801980c806002e813003a010f402c0152097043f5638185c01c808003881b809e04901800b6e8035019e0be050021003c01c8003e41ec0e806c7f83e81dc0de06e03501940be05b826ae8027813003700bf08324132096048de010007f03c815406e019d6217807c02000e8071035019006fc407f030013c03f,0x12b1125b11eb11951165113610ed10be107510450ffc0fa60f760f200ef10e8d0e5e0dfb0da50d760d470d180ce90cba0c8b0c690c470bc70b7e0b4f0b390af00a8a0a4109e80975091108fb08bc0865080e07cf079f071206ae06620632060305ba056e051504bf045b03ce036b032f02a2023c01ff01820143010700b0003d0000)) else (if page < 20 then (0x11802b811c07002000c8053e41a80bc05b828013a0990467102f00fd072037019a08003c81c40cf2c03600ec06002f0168033ab1c0c2f00ff07b839016e08003c81c40cc038d621c407f81f00c17e015008003c812406002000cdf810007f035817809e03e01ddf02f01760b2056827411603acba1c50bf03f810006e02f00f806e005e205e025008003c81c4052017d5e11e070015009e03e01d808003e01d007554022805c014009d621c403e81e40e206e03280c37017609d04d0264119b80bb050027413208cb002000c205c02c014003f0007e83d01e00e406e03301780accba1c506603200cbac40fe05f02a013e3005502280e004001900b5d004f02700b601bf807003501900b80500264128088f6074039019e0bf05782b4156084e406a034419e0c50488213901c20d4068833c18a084e204b823c07b01800bc04001f0076b103c81c40d4069d625d02aaeb1070836419205602a6b108e01840b203b00e8067588710230055010007c03355023c03e01d808003e016008802c0091e03080f803e01a00b003b1413a091046821b781a80be050027c13a08e0426f836c1780a004e8252e804b80e406e032013c07c03701800bc05a0120027203501a00cf06282c0140099048f203501a00c505802801320910475a8048013c05e01200780132e871410a065f906c0314140099042eb109b02d80b405902280f8070037019554027807c01e004fd07083781ae0d004c8246e9027813809003080879019e0bb05802bc13e084c6c5d1072033c17c08e04200b8058028de06a02f81760a004f8238109a80cf05f02ec14009f0427f83901a80cf064824410804eff07e83e41c80d406782fbb81c80de06a034019e0cd047013b5019e0be050027c132084f907083581a80cf04e8247501760b704e8264123fe0fa07b03901a80cf05f6002f816e0a004f8267fc1f20e4070835019e0bee203e41c20c0008f101c209d04cf703901bc0d4068033c19208e02777039017c0bb05802bc11c084,0x16d5167e161b159d154614ac146d140713a3134012c0125c11cf1190112a10e1109810410fd00f910f520efb0ebc0e4c0ddc0d860d300cbf0c800c5b0c0f0bb60b5d0add0a860a4a09e7099e08f70887081707be078c074306c30684062e05e2058c050c04a9045303f0039a032a02d4027e023501df01960140010300d300630000) else (0x3880e706b82f81700a6043f1010007902480a4040019b70500264128091043f082b413c09504880a4043c406002b813c03ffd07082b413c0910148087880fd06c02b414009e04e0264111c407e82b413c09c04c825c12b320910450226000fd07083341600ad048ee03400f806002f014809801c008e10568278130091010f1415a091010f903881b80c205001800a404c008d625d22aa8270130061010dd004f02700c2021ba009e04e026004374013c09803080878a0cf0668280132091046022a3004501b808003e019002f6b07e83d81dc0e106f02ec0fd74023009e04e02600b0037cba1c5066032000bd00c505c02c0152085aa8099048822400c004f907b03d01b00c9054eaf0b003f810006102e014009e0450104001fe0f9074035c193fe0e406a034019e0c9047013a000fa07403881b00d005c02800f006174038809100e0062e807101c2090010f6b0bc03f81f008003a016006fc20da06c8326000ff07083601a00c505076b0e205e01fa0e104001e40e806801c65d0e2833019006a0337141fa0f9075836c197c508003f41f20e706b82ec16f0007e83e41b00d705bc001f20e706b8326aa044009e04d01800b40400110026362aa02b813c04f0078012000f907a039c1c00cf0638316000f907203841a80cf0628280109800be05b827c132091dd06b0314137e00cc05c82b8133ac4ba012e04f01b80c803701800bc01c004d0058027413209104702135885c0100071032013c09a030016ee82e813809b04572035019e0c5058028013a091e4070835019e0cd057821009d8e0b604c025f58858010007f03d81840bc05001000673c18a0b0050024410b7804001e40d005502280e31a02d813c07f01ff141aa085cba0cc06403140aa0458003fc1dc0e406f035017c0bbcbc0c005b01fc07e01fd6207d03081740ac045,0x14fa14a3144c140313ad1370131a12a91245121611bf1150110710d71068100f0fd00f910f520eee0e970e310dd80d990d500d040cbb0c3b0bf10b8e0b110ad20a930a2d09fe09a7092708db0891082d07e307a6073306da0676060505bc058d055104c4046e03fb03bf035c02f902ca024a020101aa016b014800fc0098004c0000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x32e87141fc05f027807f2e974038a11e04e021409e03e010007f5885e02580f804001e40e206403081680a803b01c00dc06002de205c027408003881ac0d003e018006b5884701c005602a00ec03a019bc02000f2076038815c093c20da06482dc1320919d01ac0b603e01e00ec05e01afd070833c1920b704c82479418a0af0548264123d58e0655409701b80c803e01800bc05201f00271417c0bc05d82dc15409ae406782f815e0ad0488213fc1c80cf05d82c015e084e284781c00d505c026411004f01f008003e00ee506282dc15e0a9048e5d2e807142c00f80700278130080030814009e020e406a033c18a0af0568280123d58e0665d0b8033019008003e81c40c804f0185c010007d03881b809e04d01872035019e0c505782a4140091ed60e106f034014007c03c756381955025c06e03200f806002f016807c009ac4ba011e04f02600a804f01f00ec04000eff07e83901c20d406782fb58858010006102c014009e0450107703501a00cf06282f814009f048e5d0e285c01f00d504001c40dc04f0184001fe0f9072831416ffe0d406782ec14009f0426b12e8047823009e04c021009e04501f00e006e0208003fc1c80d406782f8177d58e0617007202000e2064028013c06002d014f142000fd07a03c01c80d505e02b39019e0b705802bc13e084ff072033c16e0b00578212000ff072035019e0bb04fe5d2e8071423c09c02f00f804001f00c803b2e87141c005f027807f901a00cf06282f815e0ad048e282ec16e0ad05482472e955038a12e03700f806e03001780b401d0007f83901a80cf05d82dffc1fa0e10678264123ac42e008003c81c40dc04f02680c3841bc0d606a02f81760b705882b81580a004e8244075dc0e406b82f81760af054828013209404702138419a0ad04e8267681a80c9050026410fe00d006002b81580a004882381195502740ba04f827413608401f00ec06402d0027c83241520a004c8253ab1c0cc6855409702d815c06e03200f806000e0026e03141780a004e82175887102820ff07081c40c9aa0c50548280132091d806a82dc14009f04cd4828013e09904a021f8185f01f808003c81b00cc06401e00ef880e807203601a80d0066032418d9783880c005600b0043dac38813607f03e007c02600b57e01b807c02e00a0025d00e203840aa015,0x1a861a3a19ba18ec186e180817b11768170416ae166515cb1574151e14c8143013e7134012dd124311df117c112310890ffc0fa60f330ec30e430df90da30cfc0ca50c0b0b9a0b440aee0a970a0a09be095b09120885082e07e5077206c1062a05ee05a50535049b045203ab0362030902c00277022e01ae013d00f1008b003f0000) else (0x7e83841ae0d006783241418a0bc05d028013c09d042c001e40920300148080033b00c90548274132096e106482e0132094048ec027c13209104502123803b00f8074022005c004e0260120061010c700c204d0168074033b00a90500264128091d706482dc14009904a7c835c14009f04c8252ec16e09d04c8246e807101c2021008c001f20f606a8266000ff07d03b81a80cf05bf141c80de06a034019e0be05d82dc15e09d04200e806d974aa81c5088022809e04c01800b40400110057b03781ae0cf06482dc13397438a16007002000c205502780835019e0be04f8274132084c005f02dc13e09d04ceb10bc04a016e08003c81a806e030014fe03e01c80bc05c02c815a09d04d0217a019a0c906282dc1520a404555408f0178076037010007c0220048003fc1fa0e506282ef5885801fe0e005d82000e204f022808003bac42c010107f8380100050027811404001dfd07c839019e0bb05b82bc10803acba1c5042813009197438a0d50260122e008003c81c40ce05002780c3b587101c207801070331b17e42fc0e407003501a00cf057828013e08404001c80c805402780f8077c0cc6c5f90bf03901c00bf057827c100072032015009e03e01df141f00e005c0280132085b002000c2055027811404001de284001fe0fd077037816e0afd625d22aa8260031ac42c00fc07002000a004f022808003bac425c066032013c07c03b01800bc0239e0c505b82c015e0a904fcb80e204f01f00c005e0260074001fe0e406f035016e0afd621c407c8180041d40c905b82a414c0a404cce80d605b01f00f007602d00d6362e8871005c02c0144b00e206b01d80c005a00caa8110038812406002f010007402200aaa811e08e00f8076037010007c03a01100555405d828013a091042006402a00ae203fc1dc0d4068033c19a09104276b0be03f01f008003d01700798d8ba212e05702b015004f01f00ec06e030cba1c508003e41e80d505b81fb5897e825c0ac05402780c804f01f00c005e004ff07203501a00cf064831416c09e04c024411c089ff07203501a00cf064831412c0910470226000e4070835019e0c504e82441090007b03b81bc0c005f82d815c09ed6216007c038010005e028008003b55038a0be05d82dc15a08400f8074036004,0x19ef1999194318ed18a4185b181217c8177f173516ec16a3165a161e15df15a2154b149913ff13a9133612e012971217119a113710c4107a0fed0f600ef00eb10e720e0e0dcf0ccd0bff0ba80b440ae00aa10a2109a1094b08e70890085107fb0797074b06f4067405e705740503049d041003aa0310026c01e201710100008d0000)) else (if page < 24 then (0xeac7030b801f40f207102680c005e011d6217e06a02000fe07d032015009e03ed621c40bf04b816e08003f81c40c802feac70309701c40c803b01b80c005e00edc04f01f00ec06002f016808003a00bd6217e04001fc0fa06402a013c07dc507f834019e0cd05d82dc13208e8003881b809e04d01800b404801dd6217004001c40dc05002280b4053550230029010007c0320140050012aa046007e038014807c03a01b00cff83b81bc0d0065031817e09f04275638184a00f207103780dc05e029d6212e078019007603701800bc01dfe0d606a033c1760b604f823810dac42e207f03c81c40dc06101f00df5885c010007903881b80a0030016f5638185c00fe07903881b00a00308003e81d00d804d01d807c03a011aa8148034016009e0490088028009ac42c0080030813c0920450100076000fa07102780f807602f0168046aa04400c204901800b403e011ff07203501a00cf066823809dfe0e7072035019e0c705d82de000f9070835019e0c504e82672f87142e008003e81c40c8030cba1c506a033c12207103780bf2e974038a09c00f806c032017c6c5f907f03001740ae04f00fe000f207603881b80c20490184001fc0ec04f01800bc04c01f9d02e807803b01b80bc05a01a8003881b809a02d010004401dfe0fd07c83b81d60d706a033ffc1ce0e406d835019e0bb05bf141780b80500274132091042eb10e201f40f20710370140061c507803301900c005702b0063fe0fd07c83b81bc0d706282a7681a80cf04f82741320860427f03b01c40d806102780f8061c506a82f01580a004e8240109fc0f207101f00dc05e0290077e83e41c20de06802ec16f60040018409e04d00f8076000ff07703901a80b704fca00f207101b80bc052024d406782ec15e0a004f82673c18a0b705782b4152091e1056827812207c01480879019e0be05782a4122084fd067827c13a09904302138a0ff06782bc13e09d04cd540e205fc03e01d00a0046f008003e81e40ec071014f703901760b0057827c109c40bf01fc0f207103580fa2005001780b4040011005ea83141780b804e82641233605b01e40ae03b01b807f81871023e07f03c81c40bdc506b82f81700b7059029bfc1d60e406b833c1760b7,0x196c18ec186c17ec176c16f0167d160c159c152914b6144313d3136012ed127d120a1197112410b410410fce0f5e0ef80e950e320dce0d680d020c9c0c360bd30b700b0c0aa90a4609e3097f091908b5085207ef078d072906c70671061a05c3056c051604c0046a041403be0367030e02b70261020a01b3015d010600ad00560000) else (0xfd06b035019e0cd05d827eaa833818004eaa8071028013c07c02f01680a8040019008c001840aa05001e008003a0190067101fa0e4067833415e0adc6c5d10e202b412207f03c81c78a0e406a02f813e09d04c82134485c019808003c81c40c804f0184001fe0fa06a033c17c0af94046016e07701b80c005202000c80475885c0100079038814009e04501800b6b814e09e048023c115dc0e706f035c1a00cf06302b813c090043013bfc1fa0f907603a01b00bfeac7030e285c01fe0f9072033c17c0bb04001c40a004f01800bbfc1fa0f907602efab1c0c2e008003881a00a004f02280c38a0fd07c83d01c80cf05d82dc15fac438817e08f02000fe054010007f5887102fc17807f03901c208003880f8070020ff07e83e41b80d806282f0171a80cf05b82bc13e09d04c8212aa04400a004f02280c00400110047a039019e0be05d82e016e0b205782b413b7004001e40e206c02480c0023d58e0655409604a00e206601e00ec07003001680a4049fe0cf06282ec14009f04ef5638185c01c808003e81e40e206a028013c061c407e833415a09dd6211e02a013c07c03b010007c03200e8003fc1c80d406782ec15f0007f03f41aa0c505d0277f41b60cc05e02b014009d04a024010955023c05e02780ec06e02000f80138198d8ba212e05702b00e406402780f806e0300090038009740aa81c408f0470230110070827407c038018004781839010007f03901c40c805e028013c07c02f008f030e205f82f012e07f02000f207101f00e005f74038a110066032018004f018008003a0110077141fe0e406a034019e0bb05b82b413a08e0426b132e85801980c804001fc0c2054028008003355025c072037019009e03e01b80c005e02d0025f825c0bb05b82000fe06e01d80dc06002f007756381955025c06402780f80760300178012f012805b82000f207403400dc06002901275638185c01c807d03c81c40d406602780c32e87142fc0cc06402000fe07d037013c07d9742e00cc06402000f2071037013c08a030eac6b10e205f82f007f03c81c404001f00ee5f0b003140fe07d03081500a004f02280832f858018a08003f81840a004f0228080033fe0fd07b83901c20d405d82c015a0a9d6217e07202000fe06402a013c07c037d6217e06a02000fe079032015009e03ee283e41c80cf05f02ec16e0af05302135885f81a808003f81e40c8054017807f2e87142e008504001e40e206e02780c2aa047810806102780f807601f00c8013901a80cf06603141400910460228109fe0fd07c83c019e0c504f8274132090ba0161028013c08a030016808003a011e0617e04001fc0dc06402f00f8076037eac7030b802000e2066032014005e02de0617003f81e40e407103501900a0030,0x1f541efe1ecc1e3f1dcf1d781d121cae1c3b1be41b661ae61a9d1a0619b018e218a6182617b5174216a8164515e2156f14e5148113cd137712dd12a0122011c9117210f510820fc10f1a0e730dd90d3f0ca70c0d0b730adb0a4e09c3093608a9081c078f0702067505f8057804f8047a03fa037a02fa027d02000180010000800000))) else (if page < 27 then (if page < 26 then (0xc005d02b007402cc005d02d8074036c005d02b807402ec005d027807401ec806002a0090028c004e0260038018c004f027003c01cc004f026003c018c0054027805001ec005d027007401cc806002b809002ec8060027809001ece06002b009c02ccc06002b009802cc806002b009002cce060026009c018c0056027005801cce06002b809c02ece060027809c01ece064030009c048ce060027009c01cce0660138099980c005d0130075980c005b013006d980c0057013005d980c004f013003d980c005401300519c0c005401380518009c04800700219c0c00480138021800ba04800e8021800ae04800b80218009e0480078021980c00480130021900c00480120021800a804800a0021800980480060021980c80600130091800ac04800b0021800ac04c00b0031800ac04f00b003d800ac05400b0051800ae04f00b803d800ae05600b8059800ae04e00b8039800ae05400b8051800ae04c00b8031d58e065540e284b81800ba05602a007c03001780b404d7401760b704f0244108061010f0830013c09804880b004201e8003f41c20d00678264123ac4ba01c404001f40e805602a00bc04001f00ec7007602d010007c03a005afc1c40bc80f806002f010007c03a011cbe1c507e832416e0ac0500274132090cbe16007c031410007f03c81840a80500278114041ac4cbc1c506a830014009f04e826410007f03e81e40bd7e438a17e06002e816c08003feb132f955038a14e08802100fe05e028013c060020008d8023c08003f81840b605002780bc04001fbf20fe07e83501800ae050027813a09903f80fc03d7e42fc0fe07e83501800ae050027813a09904001fc0f206402f015009e01ee203f41e80e406782e015e0ad04cf101fa0e406782bc15a084,0x142013e413a8136c133012f412b8127c1240120411c8118c1150111410d8109c106010240fe80fac0f700f340f050ec90e8d0e510e150dd90d9d0d610d250ce90cad0c710c350bf90bbd0b810b450b090acd0a910a550a1909dd09a1096509290875080f07ac075506bb066405e4056404bd040903a302ef026401bd00c800570000) else (0x1ac4ba011e04f026010805402780f80760200027f030016c09e01f80bf2f07141c20c004881fc07e02fe283e41dc0e406a034017c0bb05b827c11c084ba00a10488078039c507f83b81c80e006a03401980be05d82dc1380990470213b81ae0d006783281700a004c825011dabccbe5540e283801a808003081780b003e010007c03200e8003fc1ec0ee06f030016c0ae04f634057027807e037e00600278138098010ff030015c09e01f80df2e87142000f906a82dc0fdac42c00cc064030010007d03081780a0020d6265f0b0031410007d03081780a00450106b108f03801a80c004c02100a804f01f00dc04001f00700131b02d815c07f01f80eee80f406e01f00ec06002f015006801dc507203841a80d005d82dc15e09d0427141aa0c004200f806e030010007c03a011fe06002e816c09e01f807f2f03001740b601f807f9019e0bb05b82c015e084ee072033c16e0b005782a8109dc0e407083501a00cf06282ec13a0990427703901c20dd06a034019e0c5056828013a0990426b108f015009e03b01b808003e011e284001c80e106f03501400990427141f00e006a03341760a90500274132084d625f908f03001740b602a013c04001f00765d2e807142c20e004f00f806002f01000475897e02200ac054014009e020008eb10b003e010007d030814009e04501065e0e283fc18009f03080fc042011ba01c507f82bc13e01c00c7141fe0d4068033417c0bb05b82a413208401d00db2f071018002e0160042aa8300120010aaa1c506a8303880c005701e005c010e2030015c0ad01700a0021c5072830000b9783880c004e00732f0300120010aaa0c005700bad3830015c02eaaa0c004e0072aa830013c01eaaa0c004c00630013c09002780bc01f980c806002e8075c506603201800ae0177141980c806002a0051c506763706065e31a83032e03038a04ec6a0c005d00eb2f030017403ac005b027006c01cc005b02b006c02cc005b02b806c02ec005b027806c01e,0x16b5161b15d2156c14d4149513d613591298122711e8119f115610fd10700fe30f220ed60e590ddb0d500cfa0cae0c580bf50b6b0ac70a5409e3095808cb083e07cb074b06d8067f05da058e055c052a04e004890459041a03e803b603840352032002ee02a50269021f01d501bf01a70182016a0154012200f000b40078003c0000)) else (if page < 28 then (0x5d008003e41c20de0680278138021bf20fd07c83841bc0d006001fc07e01fd6265f2fc87142fc0fd07c83841bc0d006002000fe03ecbe1c507f83f41f20e4070835013dac4bf21c509704001fe0e406a030017e0b704f019007c03000f00135897e423c0ff06a030017e09802a013c04001f00e80132e974038a11e07f83e41c20d40680278138085eac70332e87142e00e504001f40e20640186b12fc84781fe0c005f815009e02000f80740337e41fe0c005f82bc09e01f00e80672f03f41d60c003f80fc03f8d01c80cf05f024410802e0146b12e8047813c098042015009e03e0100074009c5060027813008003e81e40d805501e008003bac4aa811e04201fc0a804f01b808003e004eac7032fd17441fa0f907203841bc0d006481c40d2064d6265f0b8039018a080038819009e04501800b72f95502200c5027811406002d0100044009ac438a0f907203841a80a004e82100fa07103701b00a80500186b12fc955023c11008003fc18009e04c024007c03001680835897e4aa81c508f04001fe0c004f026012003e0100042fc87141bc0d0060027813a09003f80fc021ac4cbe17c096031410007d03c81c40d204501800b7ab1c0ccbe5fa2e883fc1c80cf05b81e40e2069032554088014009e04501800b4040019008f141fe0fd070835014009de285e01980c005b02000fe07902af141fe0f90708274123fe0fd07083781a009d048f141f00e106f03581a809d04c0244119ac43880c0016eb107c01840b4059d621c40bc02000fe079038807c03a019d621c40b883e41e007f032007fab1c0c2e008003881b00c806102780c35887102f208003f81e404001f00cdc010007903881b009a049018756381997c1fe0ee072033c16e0a903c81c40d2064d621c40bf03901c208003f81c40c80380178083c418155029c1100660320180084037017809e045018008002200e0068024009c507f03941800bf050027c13a09902f00c005e011e284b81ca0c005f827c0dc030017803b880c0057027813809804800bbb81ce0de06b834019e0cc0275540e205e40e805e02780e005202000f8076aa047c06002d014808003e01d00c8013880f4056826410b1f05b019c07c03b01b80c0052024e283001740ae054027813009001f00c005c020ba25540e283001580a804e026012006101d80dc060020aa805002780ec06e03001680a404001100255409604a007603701800b40520110026b12e807141c00c005d02d81580a804f026012005e01f00c3589974ba01c50700278138098048017807c030010003ae883141800ba05b02b81580a8027811407c030d620d7030817408a01dafc55405b01d80bc04f01f00dc04c02000f8028009ac0b604f01f00ec05a02000f803a000fd06d82ec14009d8003fc1f20ee072035019e0befe06002e816c09e01ff141dc0e406a034013e09104200c40436c08003f81d80dc05e01f00dc04c016,0x2107209420141f601eed1e121d5e1cc41c371b9d1b2a1ad11a6b19d1193918ac17f8175e16d116031542148e1401135a12b3123311dc116b112110cb104d101b0fdc0f5c0ef60e760e030d9f0cf80c5e0c490b610abc0a3e09da097708ea086a082d07bc0724067005e3056304a203ee03540308026101f201a8014400fb007d0000) else (0x1ac438a16007203801b60c005802bc13208e04202000c205e02b815009e03e010007c03bac41c80d406002bc13c098048820005bac4ba20e406002a010002d01000775895502e012c09402000e205002280f005a02900ceb132e87142c00d404001840bc0500260074033ac41c80c0057824405a01cd626af07202fc1740b6057827c10006e03201840bc054028013c07803b01b80675887141e00e406a82b013a081030eb109603541800b704e826412202dd620e406a830015e09e04c024410002dd6265d0e2835410007103080b405202000ceb10b0030013c098042820005bdac1dc0e406a02bc13e08103881875883901800bf05782a013e09804000c005bac4cbc0c005d02d815009804001fc07c02deac7032fc05c01c80d4068033c18a09d0488230112080038818409e04501800b758997c18a07903881900c2054027811406002d0107203801a80cf062830016009e04c024404397c38a17e04001fc07601fd6265f0b003140f207103201840a804f02280c0041ac4cba5d00e283e013c098038818406002dd620c003000b6740ba01f00ec06402d00e802f58974023c09e04c02100a804f01f00740099781800ba02780dc03e01d00cf142fc0de06a030017c09f04e024010808003f8086e907142000e4070835013c09c04802100437e8ba257e2aa02d815003e01d80dc06002d0100074032004cbe1c508003f41f20e407083781a00b70477142000ff07e83e41c80e106a030013c09800edf908003fc1c80de06a033c1800bf05b81b809e030016807c03b9782000ff072035019e0c005f82dc15802b,0x124d113110b1103e0f970efd0ea40da20d2f0cbc0c3c0baf0b490ad60a4909bc08ba081307890730068905fc05ca056604d9047303ce0341028001f3015b008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1824 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9388 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000100000000000000000000000000000011080000010001800002004011000000024090800040000001a0000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9389 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9389 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9389 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9389 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9389 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9389 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9389 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9389 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9389 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9389 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9389 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9389 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9389 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9389 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9389 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9389 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9389 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9389 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9389 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9389 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9389 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9389 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9389 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9389 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9389 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9389 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9389 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9389 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 32, refAt (1792+i.val)<9389 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1824) : refAt i<9389 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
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
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
    · by_cases he21_25 : i<1600
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9389, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1824) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9389, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1824
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b101f6c0cd407db0dc301f6c343407db0db101f6c1b7407db0e1501f6c039c07db037701f6c0dd407db06cd01f6c13a407db0d0f01f6c217407db07db01f6c0e0407db0b6f01f6c38e407db034901f6c344407db025901f6c124c07db09ad01f6c0fb40b1f03e702c7c2d0c0b1f065502c7c134c0b1f058f02ecc24440bb3065102ecc01d40bb303a302ecc17640b490349868680d2606ee034981ba80d260932034983c880d261bbe034984778196204b30e35012cc0d0c04b30e15012cc370c04b30d15012cc343404b304e9012cc19f404b30db1012cc1b7404b30d0f012cc344404b30de9012cc0d2c04b3027f012cc09cc04b30279012cc127c04b30d09012cc194404b3013f012cc041c04b309c3012cc1b8404b309ed012cc217c0c85022984e3808a6019a0229871a808a61b8602298686808a61b620229836e808a61c2a02298073808a61a2a022981bb808a60d9a02298274808a61a1e0229808d808a6043e022985cf808a615ae0229811480966141e0259831c809660a12025983ce80966135a0259844380966068a0259868b809661a360259868880966157e025981c3809660ca2025980a680966029e0259831a809660dee06d48114c370c04530d150114c0ddc045300cd0114c087c04530ad70114c2e7c04530e350114c0ec4045301eb0114c343404530db10114c1b7404530e150114c039c045303750114c13a40453067d0114c273c045309930114c26c40453034b0114c09fc045302790114c0d140453049f0114c04fc045301070114c20b4045303b90114c04a4045307910114c377c045301a70114c21340453086d067e404a61b8601298686804a61c2a01298083804a61b620129836e804a6027e01298073804a606ea01298274804a61a2201298684804a6092601298328804a60caa012981d0804a617de012983b0804a6034e0c04808dc0cd40237035b008dc34340237085d008dc1f6c02370b59008dc1ba402370663071b403361b8600cd8686803361b6200cd836e803361c2a00cd8073803361a2a00cd81bb8033606ea00cd8274803360cfa00cd8366803361a2600cd824a803361c7a00cd83bc80336091e00cd8249803361a2200cd83c8803360f3a00cd826980336019a011b80ad8046e0236012985f7804a61bbe0129825c804a6068a0129803a804a617320129820f804a60376012982d2804a60696012981b0804a611d6012982b4804a6067a01298114804a6045a01298209804a6097e012983b7804a6023e012981e8804a6023a0129832e804a60f4201298254804a605ae01298197814ca019b0e150066c370c019b0d0d0066c1de4019b048f0066c124c019b0d110066c1fbc019b06e90066c38d4019b0db10066c1b74019b00e70066c0ddc019b03750066c20b4019b00cd0094c198c02530bd703c1403360d9a00cd86d8803360dba00cd8274803361b8600cd8686803360ef200cd824780336092600cd8688803360f2200cd8269803361a2a00cd8434803360fde00cd83ce80336093200cd871e803361c6a00cd84a98033603d600cd870a8033601ce00cd81bb8033606ea00cd81a0803360cfa00cd868980336092a00cd819c80336008e00cd856b80336136200cd867780336104600cd81a28033617de00cd85f880336029a00cd83c1803360cb200cd809480336019a025980778096601ea0259845f809660b6e025982a0809660c9a02598254809660692025981d080966067a025986b9809661a02025982048096603fa0259817e809620ef30e3d03bcc38d40ef3033503bcc370c0ef30d0d03bcc36c40ef306dd03bcc38540ef300e703bcc0ddc0ef3037503bcc1b340ef304e903bcc343c0ef30a6103bcc1f640ef307790463c231c14a306390528c142414a309ad0528c345c14a304d30528c093414a3041f0528c29441c7f0361071fc2e941c7f015b071fc317c1c7f007502d242e961a1a0ba581ba82e96174a0e3f85eb82d0a118f0e350463c38f4118f07790463c370c118f0e150463c0d6c118f0d0f0463c3434118f07d90463c2acc118f03350463c2984118f0d150463c254c118f01eb0463c0ddc118f03750463c36c4118f06dd0463c231c1c7f0655071fc124c1c7f0d11071fc1e441c7f07ef071fc212c1c7f083d071fc22941c7f0113071fc056c1c7f0c97071fc377c1c7f034b071fc0d141c7f08f9071fc26041a8908a585d28229617ae078283bcc370c0ef30d0d03bcc36c40ef306dd03bcc38540ef300e703bcc0dd40ef306cd03bcc13a40ef3008703bcc1de4114b015b0452c23cc157d077986e181de61c2a077981ad81de61a1e0779868681de60fb20779855981de6066a0779853081de61b620779836e81de601ce077981bb81de606ea0779827481de60cfa0779841681de6165e077985d281de61606077983bc8229617ae08a582358229606aa08a58258822960f0608a581ac8229601fa08a58688822960cee08a5832982296077e08a581de82296141608a5868482296114a0e3f824f838fe0ce208ba8452c22941c7f00ad071fc066c0c1d0a0b86868282e06ea0a0b80738282e06b60a0b85978282e08c20a0b868a8282e09d20a0b833e8282e16920a0b862e8282e08520a0b81858282e093e0a0b82a48282e14160e3f81b282eb2118f0dc30463c3454118f03770463c273c118f0e150463c0d6c118f0d0f0463c3434118f07d90463c2acc118f0e350463c0cd4118f0a610463c271c118f0e3d0463c0ec4118f01eb0463c36c4118f06dd0463c039c118f03750463c13a4118f067d0463c125c118f049b0463c0934118f0b990463c1324118f034b0463c0c9c118f08c7071fc22cc1c7f04b1071fc19dc1c7f0653071fc38fc1c8301110720c044c1c8301a50720c27a41c830c970720c212c1c830d110720c230c1a110c9783ec8325e138e0c97841e81c5213d309e9064bc325c134d08c381a58230e1a2a08c386868230e04da08c385728230e0ca208c384618127a1c7f0dc3071fc38541c7f035b071fc343c1c7f0d0d071fc2acc1c7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe7008ac3454022b0377008ac0dd4022b06cd008ac13a4022b0d0f008ac08a4022b0111008ac043c022b01a5008ac056c022b011501f6c045c07db03ed02c7c087c0b1f0ad702c7c163c0bb3063902ecc14240bb309ad02ecc345c0bb304d305f74163e1b86058f868a8163e06ee058f80668163e0452058f80888163e021e058f80d28163e02b6058f808a8163e022e058f81f68163e043e058f856b8163e173e058f84e38163e1c6a058f81d88163e03d6058f86868163e06ea058f82748163e0cfa058f86d88163e0dba058f84e78163e1326058f84d88163e0696058f813f8163e04f2058f81a28163e093e058f84798163e1bbe012881f6c1b2c07db07d301f6c123407db09c701f6c38d407db) (ReplayFast.packedGroup 2 0x7db0dc301f6c345407db011501f6c123c07db049301f6c344407db086901f6c1e7407db00cd01f6c254c07db037701f6c0ce407db0d8301f6c2b5c07db0e250565408a617ae0229833181e0a022b00cd008ac370c022b0d0d008ac36c4022b06dd008ac3854022b))))
def a0 : List (Nat × Nat) := [(102,0x6b107203501800af04f024410002d), (138,0x6b12e803901a80c0057824410002d), (141,0x1ac4cba5d00e285801a809804001840a001d), (148,0x3589978aa80c005d02d815008003f80f807802d), (276,0x358997c2c00d406282000c2054027811404001d), (300,0x6b132f15f82fc11c08c03901800af04f824410808001680a0040019), (420,0x1ac4cbe1c50b8039013e09104001c409802d), (502,0xd620e406a030015e098048820005a021), (1106,0x1ac4cbe16006282000c204f022808003e01d), (1121,0x76b31a07142fc0e405f82ec1600af04202000e2057), (1268,0x6af2aa04782380e002a013c07c03b016808003e01d), (1285,0xd626340e285801f20e406e036c1760af04f02000ec07103080c004001d), (1490,0xd6265d0e2858010a080030808003e01d), (1611,0x6b12e804781a809e04201780a804f01f008003a004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10003c1944000f06350003c13bc000f06d50003c1bdc000f0d090003c1804000f04ad0003c0354000f006f0003c037c000f05370003c0c9c000f00070062c2784018b0cb50062c0d64018b00c704ef4000607f600018110800061b620001836e800060d9a000182748000606f200018229800061b86000186868000608a2000183768000606ea0001870a8000601ce000185f78000602b2000180a780006029a0001804380006070e000183cd800061a220001824980006091e000184e3800061a1e0001847d800060dd2000181bb80006050e000186968000608f60001823c8000606ba000185b38000614f600018684800060916000181d6800060dee00018408800060daa0001802d80006018a000182a08000601be0001800080336196a00cd806b81f1a01430dc30050c015c0143079b0050c3444014304930050c123c014306cd0050c13a4014303790050c114c01430d0d0050c36c4014306dd0050c1144014306ed0050c11ec014304790050c3854014300e70050c0dd401430a5d0050c1f6c014300650050c043c014301130050c056c014300a10066c2fbc1a2d00a183cd802861a2200a1824980286091e00a183ed802860fb200a184e38028606ea00a181bb80286050e00a186878028611f600a18696802861a2a00a186868028609d200a1833e80286049a00a18570802860ca200a181d180286158600a186f180286069600a186aa80286093e00a18410802860f5e00a18121802860456084e8032c385400cb0dc30032c343400cb0d0f0032c23ec00cb06e90032c11ec00cb04790032c36c400cb06dd0032c039c00cb05bf0032c177400cb046b0032c03c400cb0cb50032c03ec0ced005786e18015e1a2a005780f58015e1c2a005786868015e06ee005781ba8015e0682005782748015e0cfa005786d88015e0dba005783658015e1a1e0057871a8015e066a005780328015e1a66005785048015e0f32005782828015e086e005781408015e05060057821d8015e0872005786888015e14a6005782498015e091e005783e98015e091a0057802b8028606e600a180d880286035a00a180d780286095200a1824f80286161e00a1824e802860c8a00a1832880286157a00a1868480286081600a181c8802860ee200a182aa802860a5600a1812680286173200a181b580286062a00a184a380286069600a1813f802860a1a00a18530802860fb200a1827280286187a00a1801780286067a00a180508033610fe0d8c802bc1b3400af0db1002bc1b7400af04e9002bc370c00af0d0d002bc0dd400af0377002bc019400af0283002bc343c00af0281002bc276c00af04d3002bc294c00af0799002bc344400af043d002bc10dc00af0a09002bc34cc00af0e35002bc385400af00e7002bc033400af0259002bc087c00af0a8f002bc2dd400af0b6d002bc194400af0325002bc345c00af03a1002bc138c00af0387002bc021c00af0abf002bc015c07db0bf101f6c053407db062105a040966019a02598365809661b8602598032809660f320259868880966092602598247809660fa6025982468096614120259871a80966066a0259870a809661b620259836e809661a1e0259842e809660fb60259803c809661c560259808880966021e025980d280962019b0dc30066c0194019b07990066c3444019b04930066c123c019b06cd0066c36c4019b06dd0066c13a4019b0d0d0066c0dd4019b03770066c0a0c019b0d0f0066c0a04019b09db0066c134c019b0a530066c2824019b0e350066c0cd4019b03430066c3854019b00e70066c0d6c019b0d150066c38b4019b0a610066c1f64019b083d0066c01e4019b01130066c056c019b0bef0066c1954019b0de90066c107c019b01bb0066c0d2c15c500798686801e60a0a007981ba801e617ae007982ef82d0200cb0e350032c0cd400cb0dc30032c345400cb09530032c385400cb035b0032c0ddc00cb03410032c13a400cb067d0032c36c400cb06dd0032c1b2c00cb0d130032c125400cb04910032c033400cb03730032c06c400cb01ad0032c06bc00cb0e270032c12a400cb049f0032c127400cb09570032c265c00cb02750032c2c9c00cb034b0032c163c00cb08170032c15bc00cb03ed0032c2b5c00cb048f0032c12e400cb08230032c124c00cb04bf0032c021c00cb0d110032c342c00cb084b0032c019400f30d21003cc1f3c00f30717003cc12341c11006586e180196092600658688801961096006583f7801961a260065825f8019607420065813a801961a16006586d8801960dba00658043801960696006581d8801961a1a006583668019609d20065824a801960922006586f6801961bea006585988019600ca0079803c817661b3e0c4c82c7c108c0b1f08bb02c7c25940b1f094f02c7c0be40f8903ed86d880fb60dba03ed827480fb60cfa03ed870a80fb61b8603ed868a80fb612a603ed806680fb61c4e03ed83ec80fb61c6a03ed819a80fb614c203ed84e380fb6035e03ed824e80fb6036203ed825480fb6035a03ed824f80fb6132e03ed81a580fb606e603ed84ab80fb6164e03ed813a80fb606b603ed868680fb606ee03ed82b780fb60fb603ed856b80fb61bda03ed832a80fb6010e03ed808a80fb6109603ed86d180fb60f3a03ed83f78379a022b0d11008ac383c0ca100cd86e1803361a2a00cd84a9803361c2a00cd81ad803361a1a00cd81bb8033606ea00cd86d8803360dba00cd83e48033609d200cd868980336019a0115808a80fb6091e03ed824980fb61a2203ed83c880fb60f3a03ed83f780fb610d203ed82c780fb6067203ed86c180fb607da05d984c9817661bbe05d985cf81766069605d980d38176616760d0a82c7c370c0b1f011502c7c123c0b1f049302c7c34440b1f07ef02c7c1e740b1f079102c7c03340b1f0e3502c7c38540b1f035b02c7c34540b1f0d0d02c7c0ddc0b1f037502c7c1f240b1f04e902c7c344c0b1f0e3b02c7c08a40b1f024d02c7c2e640b1f01a502c7c26840b1f034b02c7c2ce41a15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4930003c123c000f07db0003c0dd4000f03770003c0a14000f0d150003c0004000f09510003c0cdc000f09c70003c3854000f0d0d0003c343c000f08fb0003c1ba4000f06cd0003c13a4000f03790003c114c000f0db10003c1b74000f04510003c1bb4000f04570003c0a1c000f0d2d0003c0d74000f01eb0003c039c000f067d0003c1f5c000f0d770003c243c000f034b0003c09fc000f02730003c09e4000f049f0003c3424000f06510003c388c000f03ad0003c0e44000f0c050003c0934000f01a30003c0694000f0a9b0003c1ea4000f051f0003c19e4000f09130003c19940bd1000186e18000600ae000183cd800061a220001824980006091e000183668000609d2000181bc8000608a600018686800061b620001836e8000608a2000183768000606ea000181bb80006050e000186968000608f60001823c800061c2a00018073800060fb20001841e80006014200018576800061a2e000181c380006010e000185f78000602b6000180008001e0fae000785308001e17e2000785eb832d200030db10000c1b74000306cd0000c13a4000303790000c114c00030dc30000c3434000304510000c1bb4000303750000c3854000300e70000c2fbc0003015b0000c05640003014f0000c0534000300870000c0e1c0003079b0000c3444000304930000c123c000309c70000c343c000308fb0000c1ba4000303770000c0a1c00030d2d0000c11ec000304790000c0d74000302210000c0fec0003) (ReplayFast.packedGroup 0 0xf0dc30003c015c000f079b0003c3444000f))))
def a1 : List (Nat × Nat) := [(0,0x1ac41800af04f024410002d), (3,0x358830015e098048820005a01c), (43,0xd620e406002bc12202d), (50,0x35885801ca0c004000b4040019), (60,0xd6265d0e285801aa080038818404001d), (138,0x32f03001740b6027807c03a019), (711,0x10007f83f41f20e406a030016c099)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db0024c19640093013b0024c14dc009300690024c12b400930d210024c01241a3d00198000800661b8600198686800661b620019836e800661c2a001980738006606b6001981bb8006606ea001981a0800660d9a00198274800661a1e001983ec8006614ba001983ed8006615660019800c8015e0502005781418015e17660057868c8015e13b6005780a18015e005a005780ad8015e14360057826782d02005b03510016c3434005b07a90016c16fc005b05dd0016c03c4005b0b410016c03ec0ced001986e1800661c2a001981ad800661a1e00198686800660fb200198559800660fb60019852e80066138e0019868a800660002001980268006610a6001986d8800660dba001980738006606ee001981ba80066068200198274800660cfa001984e7800660032002d83eb800b60ade002d81d8800b60236002d81c0800b60f46002d854e800b60222002d8087800b60226002d8193800b60e02002d863c800b60b22002d82c9800b6093a002d86c7800b6005a005785e38015e11da005782cb8015e0afa005781d58015e0646005781be8015e0952005787088015e095a005781a58015e113e005784cb8015e199e0057805a8127a00330dc3000cc345400330001000cc013400330377000cc273c003307db000cc385400330a5d000cc1f6400330853000cc343400330375000cc0d0400330db1000cc1b74003306cd000cc13a400330d0f000cc006400af08e7002bc157c00af0e17002bc285c00af01e3002bc14e400af00570037c056c00df08f30037c388400df0ddf0037c34440925005786e18015e06ee0057868a8015e0002005786d88015e0682005782af8015e142e005780f18015e11ce0057870a8015e06b6005786878015e1a1a005785598015e0dba005780738015e06ea005782748015e0cfa005783668015e16b2005783d48015e0b7e005782ee8015e06aa005780788015e0cee005785008015e01f60057824e8015e0f06005786888015e0926005783278015e0caa005787108015e17920057800b8015e11a2005780a58015e0ca2005786448015e0ce2049e8026c370c009b0d0d0026c36c4009b06dd0026c3854009b00e70026c0d04009b06cd0026c13a4009b0d0f0026c18e4009b05090026c2004009b0e290026c2ecc009b0d190026c056c009b06290026c133c1685001986e1800661c2a001981ad800661a1e00198686800660fb200198559800660fb60019852e80066138e00198000800661b620019836e8006601ce0019868a8006606ee001981ba8006609d20019833e80066009a00198688800660f2200198425800660032005786b18015e0f520057860d8015e0b7e0057856f8015e093a005781ac8015e093e005781aa8015e0842005782178315a003309cf000cc214c0033010f000cc056c00330ddf000cc0d1400330a17000cc078c00330539000cc06fc003301b5000cc19740033048b000cc006410f1004d81ad801361a1a004d83ec801361566004d83ed8013614ba004d84e3801361a2a004d832780136010a004d85e480136002e004d870b80136009a005783288015e1ada005783fd8015e01020aac8026c0214009b035b0026c3434009b0ab30026c039c009b03750026c13a4009b067d0026c1b34009b004d002bc056c00af046d002bc11c400af08f3002bc300c00af0361002bc04e400af03d1002bc0f5400af049d002bc2f0400af05f9024f401361a2a004d81bb80136139e004d81ad801361a1a004d81ba8013609d2004d833e8013616b2004d83d4801360b7e004d81ac8013606aa004d8078801360c9a004d85008013605fa004d824e8013608c2004d847480136149a004d84a3801360862004d81508013603b6004d81788156200030e150000c370c00030d150000c0ddc000303750000c13a40003067d0000c36c4000306dd0000c015c000302850000c0004009b03730026c06c4009b01ad0026c06bc009b04a90026c127c009b049d0026c0bd4009b09570026c013400df027f0037c149400df0c6f0037c0be400df030704a7401361b86004d802b801360f36004d86888013606ea004d81bb80136050a004d868a8013609d2004d833e801361b62004d836e801361c2a004d800080136035a004d824f8013612ae004d81b980136035e004d824e8013605ea004d8599801360ca2004d822c801360362004d82548013618c2004d8684801360722004d824980136091e004d86878013611f6004d8258801361a1a004d83748013608ae004d81438013608b6004d86968013608f6004d823c8013606ba004d83ec801361aaa004d80038013615da004d8211801361a2e004d8295801360fc2004d823f801360742004d84b2801360c9a004d81b580136111e004d801280136011a004d83eb8013614c2004d80498325a000f0d110003c124c000f048f0003c1f64000f0d550003c370c000f0d0d0003c20f4000f06510003c3424000f03910003c3854000f0a5d0003c1f6c000f09090003c35fc000f01150003c0e8c000f00930003c1f5c000f008f0003c0234000f088f0003c0f64000f06530003c362c0da9000186e18000600ae000183cd800061a220001824980006091e000184e38000606ea000181bb80006050e00018142800061a2a00018274800060cfa000180008001e000e004d810f8013615da004d84c980136173e004d81a58013604fe004d813c801361a12004d824f80136075a01288003c0004000f0dc30003c015c000f079b0003c3444000f04930003c123c000f0e150003c3434000f0d0f0003c23ec000f06e90003c1b34000f04e90003c0de4000f04530003c36c4000f06dd0003c1144000f06ed0003c0dd4000f03770003c0a14000f0d2d0003c11ec000f04790003c039c000f0d150003c1b2c000f07db0003c001c009b03b10026c046c009b004d0037c0e0400df07a30037c044400df010f0037c056c00df0cb50037c2fbc00df00f70037c195400df024d0037c2cac00df06510037c190c00df06c10037c218c00df064d0037c363c0b99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4983cc8012610d2004986ef801260dd2004980a580126034e004980a78012602a2004980ad801260092008f870f8023e0b7e008f82358023e1ac6008f82548023e06aa008f81ac8023e093a008f80378023e1a42008f838b8023e0f02008f83458023e1836008f81a58023e132e049e8037c13a400df067d0037c36c400df06dd0037c370c00df03750037c0ddc00df0d0d0037c385400df04930037c344400df07ef0037c021400df07910037c387c00df04a90037c1ba400df00170037c015c00df049f0037c19c400df064506a24015e002e005780a18015e016a005783078015e0f1605b08024c02140093035b0024c0d0400930db10024c0ce400930d6b0024c2a74009303270024c071c0093) (ReplayFast.packedGroup 2 0x660002001986e1800661a1a001986d8800660dba0019870a8006601ce0019868a8006606ee001981ba8006609d20019833e800660d9a0019868980066092a0019824880066009a00198429800660032004982478012609260049825e801261a22004980428012602860049824c801260f22004983f7801261096))))
def a2 : List (Nat × Nat) := [(0,0x6b106002bc12202d), (3,0x6db35899782000ff07e83d01800ba05b0278130084032015005a004), (12,0x358839018009e04c024410002d), (22,0x1ac4cba1c50b0035410006102f0140040019), (43,0x6b10bf04b810007f03881900c205e02780c005e01f), (55,0xd625f90bf04b823c0fd06e036018008001780b404001f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4782358011e0452004786b18011e0952004781aa8011e06b20047824e8011e0846004780378011e19e6004781108011e0dbe0047850e8011e03ea0a9c801ec36c4007b06dd001ec370c007b0375001ec0ddc007b0d0d001ec344c007b0001001ec008c007b048f001ec12f4007b0085001ec124c007b0d11001ec1e44007b0ddf001ec056c007b0151001ec069c007b0149001ec3854007b07ef001ec1ba4007b0d15001ec1e74007b0853001ec21a4007b0799001ec212c007b0143001ec0064007b00e7001ec0d04007b04e9001ec19f4007b06cd001ec0ce4007b0a9d001ec26c4007b0327001ec157c007b01c5001ec107c007b0047001ec3484007b0a2b001ec1a2c007b034b001ec0124007b0cf3001ec0ec4007b082d001ec00f4009b03550026c14a4009b05310026c1044009b032d0026c1024009b04150026c1704009b03330026c0184009b0d010026c07f4009b06b30026c013400d3094f0034c193400d3084f0034c127c00d30bc50034c0ef400d303f30034c1db40de5006181a580186014a00618030801a61a1600698134801a6067e05a88026c0d54009b01fd0026c253c009b064d0026c0d5c009b00ef0026c1fac009b0ce90026c0bbc12910049869080126118a004980e3801261a02004982568012600c200498034816a2008f00010023c36c4008f03410023c370c008f0d150023c008c008f048f0023c124c008f0d110023c1e74008f08530023c1e64008f08690023c0064008f03770023c0ce4008f09b10023c157c008f06dd0023c0dd4008f0d0d0023c344c008f04bd0023c0214008f07910023c377c008f01510023c069c008f0e150023c1fbc008f06e90023c212c008f01430023c0d6c008f04e90023c19f4008f06cd0023c0124008f00570023c011c009b0d230026c127c009b0ad30026c2554009b034b0026c02a4009b00af0026c33b4009b0d070026c34e41ae90023800c8008e0002002386e18008e1a1a002386d88008e0dba0023870a8008e01ce002381ad8008e06ee002381ba8008e0682002383668008e09d2002386878008e0fb2002385598008e0046004d8140801360506004d85d9801361a32004d84ed801360286004d802680286014200c580ad80316099e00c5850d82d0201430db10050c000401430dc30050c0dd4014303770050c0a0c01430a210050c0a0401430d0d0050c1b7401430e150050c039c014304e90050c19f401430d0f0050c01e401430d650050c1f5c0143049d0050c10bc1711004d86e1801360046004d83cc801361a22004d8249801361b62004d8000801360032004d81ba8013606ee004d8141801361442004d8687801360502004d84ed801360682004d85d980136087a004d821b801360866004d8686801360dba004d870a8013601ce004d83668013609d2004d819c8013614c2004d8548801360a52004d827d801360caa004d80d980136157e004d82f580136029e0e2e8011c370c00470e150011c0d6c00470d0f0011c3434004707d90011c2acc004700190011c000400470db10011c1b74004700e70011c3454004703770011c0dd40047004d0011c008c014306390050c1424014303e70050c288401430d190050c024c01430ba50050c16fc014307d70050c0d540dbd002380268008e1b860023870a8008e06b6002386878008e1a1a002383ec8008e1566002384e38008e0032002380008008e1b620023836e8008e01ce0023868a8008e06ee002381ba8008e0682002383668008e09d2002384298008e139e002380248008e0fae002381d88008e011e002380888008e0226002380ad8008e022e002380498008e0c9e002386888008e0f22002383f78008e1096002382698008e1bbe002382588008e107a0023838a8008e068a0023803a8008e11ce002381a58008e0992002382d28008e083e002380dd8008e064e002381b08008e1166002382b48008e0ca60023833b8008e081e002382038008e0676002382dd8008e067e002380508008e0df2002380178008e004606b48050c1bcc1a150093808c8024e02b6009380d28024e01ce009382748024e0cfa009383668024e010a0093800b8024e08da009382388024e18d6009384798024e0272009382778024e09520093802b8024e093a009381ea8024e093e009385948024e069609968047c370c011f0e150047c0d6c011f0d0f0047c3434011f0ab30047c36c4011f06dd0047c039c011f03770047c0dd4011f04e90047c19f4011f0b590047c16fc011f046b0047c0d54011f08a50047c2c0c011f00fd0047c3444011f04230047c19dc011f064f0047c0efc011f03bd0047c005c011f008f0049c052c012706f90049c16ac01270d090049c02d401270b49024f4023e0286008f80428023e165e008f82308023e09d2008f833e8023e0d9a008f862f8023e0b3e008f81b08023e09de008f82958023e07aa008f85a38023e1782049e8024c0064009302210024401360fb2004d84e3801360032004d8000801361b86004d8686801361b62004d836e801361c2a004d8073801361a2a004d81bb801360682004d8274801360cfa004d8366801361a26004d819c8013614c2004d850b801360abe004d820f801360092004d818f801360c72004d8284801361002004d85db801361456004d868c80136085e004d821380136093a004d868d80136015207628024c0064009303fb0024c000400930db10024c0d0400930dc30024c0ddc00930d150024c285c0093055f0024c118c00930b6d0024c110c0093094f0024c0d540093041f0024c0714009303450024c38540093035b0024c343c00930d0d0024c2acc009306dd0024c039c009303750024c13a40093067d0024c214c009309cf0024c2a74009308c50024c2304009309bb0024c10c4009303ef0024c0b5c009302990024c136c009304a90024c103c00930c6b0024c26dc009301a70024c056c009308130024c277c009305890024c0eec0093044d0024c083c0093064d0024c18dc009309550024c127c00930d570024c05740c1d) (ReplayFast.packedGroup 3 0x3d80a8800f602b6003d850f800f615a6003d802b800f60ca2003d8054800f6093e003d8684800f6193e003d8032800f61692003d83ed800f6131e07d68011c370c00470d0d0011c36c4004706dd0011c3854004700e70011c0dd4004706cd0011c13a400470c030011c286c00470c5f0011c047c196900198000800661b8600198686800661b620019836e800661c2a00198073800661a2a001981bb8006606ea001981a08006609d20019833e800661a260019800c8008e0046003d8247800f60926003d825e800f61a22003d8042800f60f22003d83ce800f60fde003d83cc800f610d2003d86ef800f610a6003d8374800f60296003d80d3800f602a2003d80ad800f6007a0047870f8011e0b7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1981ba80066068200198274800660cfa001981bc800661b620019836e800660d9a00198687800660032003d8228800f608a6003d81ae800f60f36003d823c800f608f6003d8696800f611f6003d8142800f6050e003d8376800f61a22003d85d9800f61a32003d8374800f60926003d8247800f6138e003d83ec800f6107a003d8011800f6034e) (ReplayFast.packedGroup 0 0x198000800661c2a001981ad800661b86001986868006606ee))))
def a3 : List (Nat × Nat) := [(12,0xd620c004f024410002d), (17,0xd62170066032018008003200c005e02d), (71,0xd6216006002b8132080016808003e01d), (73,0xd62161072035019e08003881840bc04f02280bc05a01f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7810345401261b8600498686801260682004983668012609d200498688801261a12004981d6801260d620049861480126071a05b8800cc370c00330375000cc20c400330e15000cc36c4003306dd000cc13a4003303b3000cc04e4003303dd000cc225400330797000cc1afc00330cd3000cc0474123d000d80038003611ca000d86e1800361a2a000d80f4800360002000d86868003606ee000d81a0800361b62000d836e800361a32000d86678003619f6000d81618003609d6000d809d800361436000d854e80036029e000d8193800361376000d8190822e2000f00010003c3854000f0dc30003c3434000f03770003c0dd4000f03410003c13a4000f067d0003c0de4000f0db10003c1b74000f07c90003c1b34000f06c90003c343c000f00190003c0dcc000f01b10003c06b4000f01af0003c12a4000f049f0003c1274000f04610003c0034000f04510003c114c000f035d0003c1e6c000f04790003c11ec000f0d2d0003c23ec000f02850003c0a1c000f0ac70003c2d2c000f06ed0003c3444000f0bb30003c3464000f04b10003c124c000f06510003c001c0093048f0024c35b4009309b50024c108c009309c70024c1f64009300810024c1204009308d70024c25940093088f05304003609d2000d833e800361b62000d836e800361c2a000d800c80036035e000d824e800360362000d82548003608c2000d80d680036093e000d81b9800360002000d86e1800361a2a000d86868003606ee000d81ba800360682000d8366800361a26000d868780036001a0049821180126007a00498699801260f320049821b8012605020049814180126087a004983028012610e6004985b1801261a22004982838012617660049868c8012614a6004984ed801260386004981b580126092600498328801260ede004980a18012614560049829980126091e004986b680126143e0049802f80126065e0049804a81e82007b0955001ec1184007b058f001ec2d84007b07df001ec0c1c12c9000d8274800360cfa000d86d8800360dba000d870a800360032000d80d780036093a000d80d8800360952000d823080036035a000d824f8003606e6000d8000800361b86000d86868003606ee000d81ba800360682000d868980036092a000d8248800361a1e000d8006800f606a2003d8699800f61412003d83cc800f60502003d8141800f60872003d8718800f6161e003d8688800f61766003d868c800f614a6003d84ed800f60bca003d840b800f60926003d8328800f60286003d8515800f61a12003d8247800f61ada003d850f800f601020d7e8006c370c001b0d150006c13a4001b067d0006c36c4001b06dd0006c3854001b00190006c06b4001b049f0006c2554001b01af0006c1274001b01b10006c12a4001b04610006c0dcc001b00010006c0d6c001b0d0d0006c0ddc001b03410006c1b34001b0d130006c1254001b04910006c361c001b034b0006c00f4001b000d0024c1f6400930d210024c32ac009307170024c123c009300850024c050c009304930024c3444009307910024c1e74009307ef0024c212c009308690024c214c009306e90024c28ac0093068b0024c011c0093007f0024c15bc00930cf30024c2dbc00930a9d0024c3334009301cb0024c17fc009304ad0024c1b8419f1000d81a0800361b86000d81bb800361a2a000d870a8003606b6000d8000800360032000d81b98003609d2000d833e800361b62000d836e800360362000d825480036035a000d824f80036035e000d824e80036007a000d84aa800361b0e000d81a58003612ae000d8686800360f92000d8364800361a26000d8687800361566000d802380036001a004982478012609260049825e801261a22004980428012602860049800b801260f22004983ce801260fde00498425801260092004d8701801361bea004d825f8013601020c3a8024c370c00930d0d0024c005c00930db10024c1b74009301430024c0214009304e90024c19f400930e150024c06b40093049f0024c3454009309550024c06c4009304a90024c0dcc00930d870024c0d2c0093035b0024c1b3400930d230024c33d400930ad30024c020400930c0d0024c358400930ced0024c2aac1a0d000d870a8003606b6000d82b7800361b86000d8687800361a1a000d8559800360032000d86d8800360dba000d80738003606ea000d83668003609d2000d84e3800360fb6000d83eb800360092000d8042800360286000d800b80036156a000d8022800360102000d80a5800360b36000d803380036009a000d80068018600e60061856980186079605a68026c3854009b0b6f0026c0ec4009b04e90026c19f4009b0db10026c1b74009b01ad0026c127c009b0dc30026c3454009b09570026c06bc009b049d0026c06c4009b04a90026c1184009b03730026c189c009b06410026c0d64009b01030026c03f4009b03330026c1794009b04b10026c194c009b0cd30026c0c1c0f65004983ed8012609d20049833e801261b620049836e801261c2a0049800c80126035e0049824e801260362004982548012608c2004980d680126093e004981b9801260002004986e1801261a2a0049868680126068200498327801261a22004983ce801260fde004984258012610d200498429801261c220049854e80126008a004981938012616de0049828180126199e004982ff8342a008f0d150023c255c008f09550023c361c008f04610023c3434008f00e70023c0ddc008f03410023c36c4008f0d0f0023c223c008f094f0023c2eec008f02f90023c2ec4008f094d0023c2c14008f08e70023c0d7c008f0a2f0023c0a3c008f0a330023c28c4008f05f90023c0d54008f04430023c0d84008f08290023c1024008f00470024c0d64009302e10024c119c00930a370024c056c09f9004782178011e0db2004782b98011e13ba004782638011e07f2004781588011e03ce02bc801ec255c007b0955001ec1184007b0db1001ec35ac007b0e1d001ec223c007b055f001ec2ec4129d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5090026c1a2c009b0d1b0026c0d2c009b070d0026c0dbc1065001986e18006606ee0019868a80066142e001981a280066001a001980038006611ca00198686800661b620019836e800661c2a001980738006606ea00198274800660cfa001986878006618d6001981d580066029e001980a88006602b6001980bb80066031e00198418800660032004d824e80136085e004d8024801360a12004d854a80136140e004d81ac801360dd205bc8024c36c4009306dd0024c370c00930d0d0024c050c009303770024c345400930a170024c0d14009300070024c2544009301e90024c0004009303410024c1b34009304e90024c273c009309b90024c2a740093034b0024c0c9c009300490026c212c009b) (ReplayFast.packedGroup 2 0x26c36c4009b06dd0026c370c009b0d0d0026c0ddc009b0d150026c285c009b03450026c001c009b0c4b0026c0034009b01430026c2554009b08e50026c2544009b0e150026c039c009b03750026c1b34009b04e90026c0ecc009b01390026c167c009b014f0026c0544009b018f0026c1bc4009b00490026c1e04009b))))
def a4 : List (Nat × Nat) := [(3,0x6b1060027812202d), (6,0x1ac4aa80c005d028013a09104000c005c02d), (12,0xd6255407203501800ba050027412208003c816005a019), (30,0x10007f83f41f20e406a033c180099), (35,0x1c508003fc1fa0f907203501800ae04f0274122071030817805a020), (36,0x1ac4aa812e09603901a80c005d028013a091042019005e02d), (38,0xd6255407f83e41c80d4060028013a09104001f40c802d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6582e8801960a96006580488019606d6008c8014c2554005309510014c36c40053021d0014c285c0053006102af40066000e001986e1800661a2a001984a880066000200198686800661b620019836e800661c2a001980738006606ee001981ba8006609d20019833e800660f92001986898006600520019800c80196091e0065824980196097a0065868880196010a006580a1801960f22006583f78019610960065870f801961bbe00658374801960952006580a88019602b6006582df80196045200658235801961ac6006581aa8019606b20065824e80196009a0065824f8019618360065867a80196043a00488026c344c009b048f0026c12f4009b04930026c0d04009b09550026c19c4009b09970026c1914009b04bf0026c0d2c009b0d0b0026c2c44009b0c2d0026c01841a4500198014800661b860019868a80066000e001980f480066000200198686800661b620019836e800661c2a001980738006606ee001981ba8006609d20019833e800660d9a0019868780066138e001983ed800660032004d83eb801360236004d808880136034a004d80ad801360232004d85b7801360692004d8688801360c9e004d8042801360286004d82388013618be004d86358013611e6004d82678013606ca004d809c80136025e004d8277801360952004d8259801361686004d824e8013607aa004d81e880136095e004d84e780136009a0065824f80196020e00658307801960b8e006583b6801960696006583df8019606de00658684801961af2006582028019608520065822f8099a009b0c610026c265c009b0d090026c0d2c0cfd00198003800661b860019868a8006612a2001980f4800661a1a001986d8800660dba0019870a8006601ce001981bb8006606ea00198274800660cfa0019868780066043a0019850b80066068a0019800c80136093e004d809f80136020e004d802680196135a0065809a801960ef6006584dc8019602b6006581a580196142208fc8026c13a4009b067d0026c0064009b049f0026c001c009b021d0026c370c009b03770026c3454009b0a170026c0d14009b08e50026c0004009b0d0d0026c36c4009b06dd0026c3854009b00e70026c0dd4009b03410026c343c009b00650026c01cc009b00a10026c1424009b0a070026c008c009b015b0617400660002001986d88006606820019800380066043a001986e18006606ee0019868a80066142e001982af8006612a20019870a800661a1a001981ba8006609d20019833e800660dba001984aa800660032004d80798013601f2004d8078801360dd2004d82548013600c2004d824e80136009a00b78500802de079e08c88014c001c00530dc30014c3454005309510014c07a4005300010014c385400530d0d0014c0ddc005303750014c36c4005306dd0014c1b34005304e90014c344c005304950014c1244005303390014c00a4016f048f005bc124c016f04bd005bc3444016f0085005bc050c016f0791005bc1e74016f084b005bc377c016f0151005bc0124016f0a63005bc1e04016f068b005bc0d2c016f099d005bc25fc016f0d0b005bc2f94097d004981a0801261b62004986e1801261a2a004980038012603d200498000801261a220049843480126153a00498193801260dba004981ba8012606ee0049868680126010a004983c8801261bbe004980a780126093200498472801260cb20049809d8012613f20049868580126189600728014c0ce4005300070014c370c00530d150014c2544005301e90014c000400530e150014c3434005303770014c0dd4005303410014c13a40053067d0014c36c4005306dd0014c343c005309c70014c1f6c0053085d0014c00a4009308e50024c285c009303450024c00640093049f0024c04fc00930049005bc13ac016f09ad005bc1dec016f00bd005bc333c016f09b9005bc0284016f0151005bc1e04016f034b005bc2384016f0aad0668401261b8600498686801261c2a00498274801260cfa0049819c80126138e004983ed8012610ba004980148012600320049824f80126020e004981bb801261a2a0049850b80126068a004980038012611ca00498000801261b620049836e8012601ce004981a08012600ca0049803980126009200b7824e802de085e00b78050802de0a1200b7854a802de004600b781ac802de02b605bc8050c36c401430a170050c157c014301c50050c2394014309510050c07a4014309cf0050c10c4014309b90050c2a74014305830050c26ec014302070050c08bc0b91004980038012611ca0049819c801261b8600498686801261b620049836e801261c2a004980738012606b60049868a801260c220049845780126029e004980a880126122a004982848012200e704e90039c19f400e7049f0039c000400e70db10039c0d0400e70dc30039c0ddc00e70d150039c285c00e7055f0039c071400e700070039c239400e709510039c07a400e70e150039c0d6c00e70d0d0039c1b7400e7063b0039c082c00e7099b0039c273c00e704310039c147c00e7034b0039c2a7400e709bb0039c080400e703ef0039c253c00e700690039c127400e70d890039c224400e705770039c104c0e4500698073801a607660069809c801a60c22006980d3801a6031e0069831882ff200cb0dc30032c0ddc00cb0d150032c285c00cb03450032c001c00cb08e50032c000400cb0d0d0032c0dd400cb0db10032c1b7400cb0d130032c346400cb0ccf0032c003400cb05090032c02dc00cb0a1b0032c238400cb099b0032c069c00cb065f0032c0d2c182d00198000800661b62001981a0800661b86001981bb800661a2a0019850b800660abe001981a280066000e001984728006612a200198686800660dba0019870a8006601ce00198274800660cfa001986258006612aa001980068006602860019800c8019609520065803080196093a0065809c80196009a006582cf8019609d6006581c780196029e006582e58334a00c303170030c118400c30bb10030c223c129d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb78687802de012200b7831c802de0a1200b783ce802de141e00b78503802de1a3600b78688802de0abe00b78328802de176200b781c88007a012300290048c118401230ab70048c255401230ba30048c265c012309510048c07a401230db10048c273c01230a9d0048c01cc01230be90048c284c01230a290048c147c0123094d0048c1bbc012303f10048c22740a2100738157801ce07ea05108032c0e0400cb03b10032c385400cb035b0032c370c00cb0d150032c1b3400cb0d130032c193c00cb065f0032c33ec00cb0d110032c0e4400cb07ef0032c007c00cb03530032c2eec00cb06650032c2bdc00cb04af0032c00d400cb009f05904007e0746001f84a78007e0c9a001f81838007e003e) (ReplayFast.packedGroup 2 0xb783ed802de068200b786e1802de06ee00b7868a802de000200b78003802de09d200b7833e802de1b6200b7836e802de1c2a00b7800c802de036200b78254802de035a00b7824f802de035e00b7824e802de005200b783eb802de070200b7842e802de132e00b781a5802de06e600b7855b802de12aa00b785d1802de12a200b781ad802de06ea))))
def a5 : List (Nat × Nat) := [(12,0x35883901a80c004c024410002d), (15,0x6b108003fc1fa0ee06f03581a80b6030815007c0370190080032014), (20,0xff07e83e41c80d406783141800ae056027c13a091), (36,0x1ac4c6a0e406a030014009d048820005e02d), (38,0xba212e07f83f41f20e406f03701b00d406783141800ae03901b80c804f01800b4038004), (48,0xff07e83e41dc0de06a031415209d), (50,0x1cb4d6210007f83f41f20ee06f03501800ba05b02b807c02e016808003a019), (52,0x358835010007f03e81c40c806102780f805e02d), (57,0x1960c5056027011a084), (72,0x10007f83f41f20e4070035019e0c506002b81580a004f8260122084), (80,0x1fc0e406a033c18a0c005d02b81580a004f8274122084), (91,0x6b12e803901a80c0050026012202d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67d0014c36c4005306dd0014c2554005300290024c0dcc009301b10024c06bc00930ba30024c12a4009300ef024e400a61b860029868a800a6000e0029800c800a6018e002984aa800a6043e002980f4800a600020029870a800a606b600298686800a606ee002981ba800a60682002986d8800a60dba00298366800a609d200298689800a60052004982478012609260049825e801261a2200498024802de1a1600b78042802de0f2200b783ce802de10d200b7806b802de00ce00b786ef802de123600b7854e802de069600b780a7802de02a200b7825f802de064e00b784fc802de0ea204ee8014c370c00530d150014c001c005300190014c031c0053021f0014c07a4005300010014c385400530d0d0014c0ddc005303750014c36c4005306dd0014c271c005300b70014c193c00530029007cc344401f30791007cc1fbc01f30869007cc26c401f30345007cc003401f30ddf007cc1f5c01f3015b0114402de138e00b786e1802de1a2a00b78003802de003200b78063802de12aa00b7810f802de03d200b78000802de1c2a00b781ad802de1b6200b7836e802de016e00f983eb803e601ae00f981a5803e604fa00f98079803e6029e00f9806a803e609a200f983c88342201e70db10079c1b7401e70dc30079c343401e701430079c021401e70e150079c039c01e704e90079c19f401e704710079c2f7c01e701390079c12a401e7049d0077c0c5c0b1d00d7868a8035e12a200d781bb8035e132600d7828e8035e07c600d7831c8035e0a1200d781f38035e07d600d782f88035e144200d784e98035e089e08328063c087c018f09510063c07a4018f02770063c2b14018f0a250063c1484018f03e10063c07ec17c500b786d8802de0dba00b78042802de000e00b7800c802de043e00b786e1802de1a2a00b780f4802de000200b78686802de06ee00b781a0802de0d9a00b78274802de1a1e00b78472802de142e00b78625802de009200b78510802de0abe00b780e2802de114200b78244802de137600b780fc802de153a00b78328802de058600b78529802de13b600b7868d802de004600b78052802de02a20c288014c271c00530dc30014c3454005309550014c001c005300190014c087c005309510014c07a4005300010014c343400530db10014c1b7400530e150014c039c005303770014c0dd4005303410014c344c0053064f0014c3444005307910014c1e74005307ef0014c212c005308690014c264c0053091b0014c2b14005306e90014c360c005309b10014c2a740053034b0014c197c00530cfb0014c003400530ddf0014c157c005301c50014c0c9c005300730014c0e44005307d70014c053c005301550014c056c0053041f0014c2c7400530be90014c384c0053082d0014c2094005304ad0014c0d540053035f0014c0f940053089f0014c2db4005305f30014c3464005304130014c0a5409b500198003800661b860019868a8006612a200198000800661c2a001981ad800661a1a001981bb8006606ea001981a08006609d20019833e800661b620019836e800661a260019800c800a606e6002980d8800a6035a002980d7800a609520029824f800a6093a002984aa800a6132e002985d1800a6156e00298230800a6069600298014802de091e00b78249802de097a00b78688802de010a00b783ce802de10d200b786c8802de012200b785d8802de042e00b784a7802de060e00b7804f802de0a9600b78218802de05ee00b78306802de129a00b78149802de146a0be88014c0d0400530dc30014c0ddc00530d150014c0004005300070014c13a40053067d0014c36c4005306dd0014c3854005300190014c06c4005304a90014c06b40053049f0014c06bc0053049d0014c00a4016f0997005bc0d2c016f0373005bc2adc016f0d0d005bc0dd4016f09c7005bc1f6c016f085d005bc1f5c016f00b70063c085c018f02190063c031c01af0791006bc02f401af0d11006bc342401af064f006bc1e040f1100c781c08031e076200c782748031e0cfa00c786d88031e0dba00c7870a8031e035e00c7824e8031e1b8600c7868a8031e036200c782548031e035a00c7824f8031e132e00c781a58031e000e00c781b98031e156e00c784aa8031e174600c784a88031e000200c781ad8031e06ee00c781ba8031e1a1e00c782598031e00ca00c7806a8031e018e00d7831c8035e0a1200d783ce8035e140e00d7868d8035e1a2200d7801a8035e0ca200d781c88007a01ab0db1006ac1b7401ab0085006ac1b3401ab04e9006ac370c01ab0d0d006ac134c01ab0151006ac033401ab0d09006ac33f401ab084b048b4033602a200cd80a7803360d9a00cd82748033600ce00cd838f830a2018f0dc30063c3454018f03770063c273c018f0db10063c1b74018f00850063c13a4018f04b30063c19f4018f0e150063c06c4018f04a90063c06bc018f049d0063c1184018f01ad0063c127c018f09970063c2554018f03730063c001c018f09510063c3434018f00e70063c1b34018f00c70066c10c4019b009f0066c253c019b0bbb0066c0be4019b094d0066c12bc019b028f0066c13f4019b0be90066c0d84019b02ad0066c0aac019b05570066c102c0ae5009f818381eca006b06cd001ac0d4c006b0bbb001ac1994006b0af7001ac12bc006b0035004fc027c15e100c786e18031e1a2a00c781bb8031e139e00c786d88031e0dba00c780428031e0d9a00c782748031e1a1a00c782698031e076200c7833e8031e1c2a00c780d78031e093a00c780d88031e095200c780d68031e093e00c784cb8031e069600c782308031e000e00c781b98031e156e00c784aa8031e12a200c780f48031e000200c780738031e068200c785848031e018a00c784a78031e060e00c782a58031e05ee00c784a68031e0ede00c7851a8031e17d200c782a78031e052600c7814a8031e06b200c783068031e18ca00c782af8031e06ca00c7829c8031e0b4e00c781938031e07aa00c782c88031e00fe0ca08062c0be40f69) (ReplayFast.packedGroup 3 0xa9d007cc0fcc01f301bd007cc157c01f30265007cc102401f30529007cc2a6401f30355007cc12a401f3082d007cc056c18d500d7828e8035e0a4200d781088035e03f6094e805bc36c4016f06dd005bc3854016f04e9005bc19f4016f0029005bc127c016f01ad005bc001c016f0019005bc087c016f0dc3005bc3454016f01e9005bc0004016f0d0d005bc0ddc016f0375005bc344c016f064f005bc3444016f0791005bc1e74016f07ef005bc21a4016f0993005bc2384016f09b1005bc0d2c016f065f005bc0d14016f0c17005bc069c1bbd0049810f8012611ca004981fd801260c7600498300801261442004984508213a005300190014c001c00530e150014c370c00530d150014c13a40053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21f007cc254401f300d7007cc085401f3051f007cc07ec01f30c7f007cc288401f3094f007cc0c2c01f30429007cc07dc01f306dd007cc02dc01f30085007cc13d401f30e15007cc13a401f3067d007cc00a401f3049f007cc06b401f30d0d007cc041c01f300e7007cc0ddc01f30375007cc0d0401f309cf007cc213c01f30431007cc26c401f3) (ReplayFast.packedGroup 0 0x7cc36c401f30001007cc006401f30007007cc370c01f30d15007cc07a401f3))))
def a6 : List (Nat × Nat) := [(12,0x1ac41c80d4060026012202d), (20,0x1ac41fe0e406a030012202d), (26,0x72d35883fc1fa0f907703801ae0d4067815007c03c01d80bc03a019), (36,0x3c01760ae04f8274132091), (79,0x3fc1fa0de06d833c19a09a), (91,0x35883901a80c005d824405c02d), (98,0x3fc1f20de06b833c192096), (99,0x7f835019e0c005d827c132091), (102,0x1ac4aa8171032013c07c03b01800bc05a01d), (106,0x1ac4aa817106002e816c06401f00bc05a01d), (107,0x6f035017c0bb050027c13208e), (119,0x7f83f41f20e406a030016c099), (121,0x1ac42e00ff07203501800b604c820005e02d), (124,0xd620fd07203501800bb048821005a01d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35d0014c38540053035b0014c19f4005300290024c0dcc009301b10024c06b4009301af0024c12a40093049f0024c127400930ac70024c3184009306510024c3424009303ad0024c019c009300a50024c0e4400930be50024c236c009300a30024c026c0093036f0024c0f24009305f70024c1994009305450240400a61b8600298006800a61a5a00298686800a600020029823c800a608f60029868c800a60f3600298688800a6092600298247800a6138e002983c0800a60682002986d8800a6176600298366800a609d2002981bc800a608a60029836e800a608a200298376800a606ea002981bb800a6050e00298142800a606ba00298003800a6066e0029870a800a601ce0029868a800a61a1e00298011800a602a2002980ad800a61b560029808d800a61aee090e8006c001c001b00010006c370c001b0d0d0006c36c4001b06dd0006c3854001b00e70006c0ddc001b03750006c0d04001b04e90006c19f4001b000d0014c1e64005304370014c0a04005302830014c10f400530d110014c2ecc00530d190014c050c005300290024c087c00930a210024c2db400930a8f0024c14a400930d170024c1ddc009306510024c0c8c009306250024c29940093014d0024c12a400930bef0024c0dcc10e500298365800a61b8600298006800a60f3200298688800a6092600298247800a60fa600298246800a61b620029836e800a61a1a00298000800a606ea002981bb800a6050200298141800a61a32002980a1800a61a6600298687800a614a6002983c0800a613b6002981a0800a6176600298003800a61c2a00298274800a60cfa002983ed800a6009200298684800a60052007d81b9801f60362007d80d6801f61c62007d8254801f610ba007d83eb801f61ace007d81c0801f60ca2007d8052801f617ca007d81d1801f617ee007d803f801f600fa00b7842f802de138605968014c370c005307990014c001c005303410014c36c4005300010014c0dd4005303770014c0a0c005302810014c2ecc00530d190014c012400530d090014c3444005304930014c123c005307db0014c34cc00530d0d0014c343c00530a530014c1e04005309db0014c2824005304330014c3454005301e90014c3854005304e90014c19f4005306dd0014c1b34005300230014c00a4016f0151005bc0ce4016f085d005bc30a4016f0bf9005bc0d2c016f00ab005bc1944016f049f005bc0b94016f0521005bc237c016f01ff0427401261b86004983cc801261a220049824980126091e004983ed8012606ee0049821c801261c2a00498274801260cfa004986d8801260dba0049800c801260052004980d880126035a004980d78012609520049824f801260c8a049c8014c370c005303750014c0ddc005302810014c343c005302830014c276c00530e150014c3434005305050014c36c4005306dd0014c039c005300230014c056c00590019819c800661126085c8006c001c001b00010006c3854001b0dc30006c3454001b0d0d0006c0ddc001b03750006c13a4001b067d0006c36c4001b06dd0006c344c001b00190006c087c001b00290006c127c001b01ad0006c00340093048f0024c124c009304bd0024c3444009300850024c1e440093079d0024c1fbc00930ddf0024c264c009301a70024c0d2c00930c170024c21b4009304bf0024c09bc1a15000d86d8800360dba000d870a8003609d2000d833e800360052000d824f80036035a000d800c80036000e000d86e1800361a1a000d81ba800360092000d805b80036010a000d805c80036001a00d583c880356071e00d5809a8035611e600d5868480356029e05ca805cc0d2c017300b1005cc02ac01730a25067e400360092000d805b80036001a00b983eb802e6138e00b986d8802e60dba00b9870a802e609d200b9833e802e6005200b9824f802e6035a00b98003802e6003200b9810f802e61b8600b9868a802e612a200b980f4802e6000200b98686802e606ee00b981a0802e600d200b9824e802e6017200d582c180356110e00d5810380356102a00d584e780356136200d5854e803560abe00d581f88035608c600d5828880356143200d582f880356082200d5820a80356056600d582278152201730db1005cc1b7401730085005cc001c0173021f005cc370c01730d15005cc289401730993005cc035401730639005cc1424004500b786d8802de0dba00b7870a802de09d200b7833e802de005200b7824f802de035a00b78003802de003200b7810f802de1b8600b7868a802de03d200b78000802de1a1a00b781bb802de06ea00b78327802de19f600b78688802de0f2200b783ce802de10d200b784c9802de136200b781a5802de068a00b78436802de034e0dde8006c0124001b09c70006c36c4001b06dd0006c3854001b04e90006c19f4001b00290006c127c001b01ad0006c370c001b0d0d0006c04fc001b00070006c0064001b021f0006c0004001b0d150006c0ddc001b03410006c1b34001b0d130006c343c001b08e50006c285c001b00a10006c0d14001b031f0006c1424001b09ad0006c221c001b000d005bc1e04016f0d1b005bc008c016f0d5f005bc05440d15004984e38012609d20049833e8012600520049824f80126000e0049800c80126043e004986e1801261a2a004984a88012603d200498000801261c2a004986868012606ee004981ba801261b620049836e80126009200b783eb802de016e00b98042802e601ae00b981a5802e604de00b9810a802e60a3e00b980fd802e601f200b983c8802e6026a00b9805c8040e1a22010385d68040e0c9a010380b38194201f30007007cc006401f30dc3007cc345401f301e9007cc087c01f30951007cc035c01f30215007cc147c01f301fb007cc0d2c01f30db1007cc1b7401f300b7007cc021401f30e15007cc13a401f3067d007cc00a401f3049f007cc06b401f30d0d007cc04fc01f306cd007cc01a401f3049d007cc31fc01f300f90081c0c7c020705090081c1e04020700230081c05440d15) (ReplayFast.packedGroup 3 0x3181a5800c61b56003180a8800c6012a00318051800c60046003181b9800c60362003180d6800c6035e00318254800c6093e0031824e800c6158e0031823f800c60a5600318063800c60ca2003181b5800c6062a003184b2800c61a1200318286800c61112003181d6800c6177e00318224800c60fae0031828f800c60062004981978012609c60049802e81e8200530dc30014c003400530d2d0014c3434005300010014c11e40053047b0014c34640053079b0014c3444005304930014c123c005309c70014c1e04005303410014c36c400530bb30014c1b34005304e90014c0de4005304530014c1b74005304510014c1bb4005303750014c0ddc005302850014c343c005308fb0014c11640053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x186d8800060dba00018366800060002000780038003603d2000d8006800a608a200298229800a606ba0029822c800a60f360029823c800a608f600298696800a608b600298142800a6050e0029822b800a60dda00298688800a617660029868c800a612a200298249800a6091e002984e3800a60f0200298014800c6043e003184c9800c61442) (ReplayFast.packedGroup 1 0x1870a800061b860001868a800061a1a000181bb8000606ea000181a08000609d20001833e8000606f2))))
def a7 : List (Nat × Nat) := [(0,0x358830012202d), (12,0x2e8035418a0bb04f82600c2021)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1000fc3854003f0d13000fc1254003f0491000fc1b2c003f07d1000fc1b24003f001f002ec237400bb07f1068f4007e091e001f86898007e097e001f81c88007e1b86001f82498007e1a22001f84258007e0fde001f868a8007e12ae001f80008007e1c2a001f86868007e06ee001f81ba8007e0682001f824a8007e0922001f86ee8007e1b36001f838c8007e11ee001f85d88007a00930d0d0024c134c009304610024c34540093067d0024c127c009309570024c2554009303770024c10c4009306590024c04ec009305a70024c0d8400930a490024c253c009303070024c142c009302f70024c25340093076f0024c28d4009301210024c12e40093060d0024c0a5c00930293015e400c608c2003184ab800c6068200318447800c600c2003184a7800c60ca600318411800c6177600318257800c6025e00318036800c60dee003180bf800c601a6061a8014c002c005304e90014c19f400530db10014c1b7400530e150014c001c005301af0014c127400530dc30014c3454005301b10014c12a4005301ad0014c127c005309970014c0d2c005309570014c2554005300010014c222c0053035b0014c15c400530d0d0014c0ddc005303410014c343c005307dd0014c1f6400530ab30014c004c00530d930014c10bc005300610014c2df4005305610014c367400530ab906ca4002e09d2000b833e8002e1b62000b836e8002e1c2a000b80038002e035e000b824e8002e1b86000b868a8002e0362000b82548002e035a000b824f8002e132e000b81a58002e08c2000b84ab8002e12aa000b81b98002e0002000b84458002e06b6000b86868002e06ee000b81a08002e1a26000b824a8002e0922000b86878002e1886000b82ff8002e0bca000b85558002e18c2000b82148002e1ade000b81ac8002e06ca000b82878002e08ba000b81b58002e05f2000b81b18002e129e000b85118002e111e000b84358002e068e000b8005800a6010a0029868e800a6005200318247800c609260031825f800c61a220031824c800c60cb2003180188012600be08248018c050c006300850018c2ca4006308f50018c020c006303930018c0e54129500298686800a60fb2002985598364a00170d0d0005c343c00170cc10005c349c00170cab0005c328c00170ccf0005c329c00170ab30005c004c001708050005c002c005303b1046c4001e1c2a000780008001e1116000786e18001e1a1a000786d88001e0dba000780738001e06ee000781ba8001e09d20007833e8001e1a260007824a8001e0922000786878001e001a000782478001e0926000786888001e0f22000783f78001e0dd200078003800a6010a0029870f800a61bbe00298014800c60952003180a5800c6034e003180a8800c602b600318685800c6159a00318235800c61ac6003181aa800c606b20031824e800c60c8a00318037800c6093e0031860d81c5a000f0e150003c370c000f0d0d0003c343c000f0db10003c1b74000f00010003c222c000f000d0003c123c000f04930003c3444000f07ef0003c1ba4000f084b0003c1e74000f00e70003c0d6c000f0d150003c0ddc000f03750003c344c000f04950003c1244000f04970003c126c000f00070018c12f400630d0b0018c254c006308510018c00a4006303450018c0224006300870018c34d4006307190018c32fc006304b90018c269c0063095f0018c0d2c00630d710018c3034006300f70018c03c4006301130018c1e0c0063080f0018c03ec08d50029870a800a61b8600298686800a61a1e002986d8800a60dba00298000800a6111600298006800a6091e00298249800a61a22002983f7800a60dd2002983c8800a601ce0029868a800a606ee002981ba800a609d20029833e800a61a260029824a800a609220029870f800a61bbe00298254800a60296002980d3800a6028a002980ad800a6159a002986b1800a606aa0029824e800a60052003181a5800c6132e0031824f800c61c360031860d81c5a005304e90014c19f400530db10014c1b7400530dc30014c0dd4005303770014c343400530e150014c343c005300010014c222c0053000d0014c123c005304930014c3444005307ef0014c1e4400530e1f0014c12a400530d130014c1254005304910014c1b2c005307d10014c1b240053086d0014c127c005303170014c19c400530dd90014c12fc005308dd0014c352c1a41000d86868003601ce000d81ad8003606ea000d83668003609d2000d84e3800360fba000d83ec800360fb6000d8044800361566000d8009800361b9e000d807180036021a000d80a28003616b2000d85668003608d6000d84798003618be000d86dd8003601e2000d82698003609de000d833b8003607a6000d81e18037a000f0e150003c0004000f088b0003c370c000f0d150003c3434000f04e90003c19f4000f0db10003c1b74000f06cd0003c344c000f0d0f0003c001c001b048f0006c124c001b04bd0006c3444001b07910006c1e74001b07ef0006c212c001b04d30006c1ba4001b000d0014c0d14005300890014c354c0053097b0014c2b9400530d350014c32fc005304f90014c0d2c0053049f0014c378c0053019b0426400361c2a000d86e1800361a1a000d8249800361a22000d83f7800360dd2000d8366800361b62000d836e8003609d2000d83c88003609a6000d8000800361116000d8073800361a2a000d81bb8003606ea000d833e800361a26000d870f800361bbe000d825480036034e000d80ad8003608d6000d86b18003606b2000d824e800360c8a000d82308003618ba000d824f80036097e000d860d80036109a000d8059833c2000f0d0d0003c039c000f035b0003c0dd4000f04e90003c19f4000f06cd0003c271c000f07dd0003c1f64000f07db0003c0224000f0ab30003c373c000f0e170003c0434000f01450003c046c000f07a90003c23cc000f0dbb0003c1f5c000f03590003c12cc000f03650003c04e4000f012f0003c109c000f049d0003c12bc000f04610003c0c240a91) (ReplayFast.packedGroup 4 0xe09d20003833e8000e1b620003836e8000e1c2a000380038000e035e0003824e8000e1b860003868a8000e0362000382548000e035a0003824f8000e132e000384ab8000e12aa000380008000e1a1a000381bb8000e1a260003824a8000e0922000383658000e0fa200038001800a6011200298043800a60fba00298357800a60e320029865f800a619820029825c800a6091e002986f6800a600c204b68001c002c000704e90001c19f400070db10001c1b7400070e150001c001c000701af0001c127400070dc30001c3454000701b10001c12a4000701ad0001c127c000709970001c0d2c000709550001c0dcc000700010001c222c00070d0d0001c039c000703770001c0dd4000706cd0001c344c000704950001c00a40007048f0001c124c000704bd0001c344400070d0b0001c09ec000704990001c1e440007079d0001c1fbc0007084b0001c134c000704b30001c2144000704b10001c00c40007005d0001c000c00df065d0037c1e0c00df046f0037c012400df014b0037c051400df0d450037c1edc197d005d801580176197e005d869081a42005700130015c34d4134d000382478000e1a260003825f8000e1b86000382498000e1a22000383f78000e1a160003870a8000e0002000384458000e06b6000386868000e092a000382488000e003e0003801f8000e0056000380208000e1a8a0003865f8000e0e2e000386798000e0006005d834d82bda003f))
def a8 : List (Nat × Nat) := [(1,0x35883901a80c004f026005c02d), (3,0x35883901a80c004f026010002d), (5,0x35883901a80c005d827813002d), (6,0x3589974ba01c504f0260120080038818405a020), (15,0x358974422010007f83f41f20ee06a030016c09c04c012407c03b01800b404000e), (21,0x180090027807c01e004), (24,0x3ab1cb4db65fa2e884001fe0fd07c83b81a80cf06282740e206e02780ec06002d), (36,0x7563819a24bf45d10e285c02000fd07c83901a80cc04702100fc071032014006002d), (46,0x18009e048013c01e004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e90001c19f4000706cd0001c344c000704950001c124400070d0f0001c125c0007049b0001c000c000f0007000fc0d14003f0089000fc0214003f0087000fc1f74003f0d29000fc1c64003f0cc1000fc12e4003f048f000fc1e44003f079d000fc1fbc003f01ed000fc254c003f0e27000fc2aec003f095f000fc124c003f04d3000fc2684003f06e9000fc12fc003f0d0b000fc0eb41c65000780018001e0002000786e18001e1a1a000786d88001e0dba0007870a8001e01ce0007868a8001e06ee000781ba8001e1a260007824a8001e0922000783658001e0fa2000782748001e0cfa000783648001e000e001f800f80126093e004980d68012600d60049803780126091e00498249801261a22004983c8801260f3a004983f7801261096004986ef80126135e004980d38012602a2004980ad801260052004981a5801260162004980558012600c60049825f801261a160049860e80126080a0049839580126093a0049841a8253a005301ad0014c041c005301430014c16c40053078b03074007e1b62001f836e8007e1b86001f86868007e000e001f80a18007e1a2a001f80018007e12a2001f80008007e1c2a001f80738007e06ee001f81ba8007e1a26001f824a8007e0922001f83658007e0fa2001f82748007e0cfa001f83668007e0d92001f81b88007e12aa001f80148007e091e001f82498007e1a22001f824c8007e0f22001f83ce8007e0fde001f84258007e0966001f842b8007e0962001f84d78007e009a001f81b98007e0362001f80d78007e156e001f85d18007e11e2001f82548007e093a001f86858007e097e001f81a58007e0062001f85fc8007e16e2001f803d8007e02a2001f800f801260092007f81a681e0a009b0dc30026c3434009b0d130026c1254009b04910026c1b2c009b07d10026c1b24009b00070026c0004009b00290026c123c009b04930026c3444009b084b0026c26bc009b0e150026c1fbc009b06e90026c1e44009b0db10026c1b74009b01430026c0d0c009b0d150026c000c009b09510026c039c009b03770026c0dd4009b04e90026c19f4009b07c90026c377c009b01510026c056c009b007f0026c08a4009b0e1f0026c11ac009b0d630026c2b34009b04a90026c0d64009b049d0026c0d540099007f86e1801fe091e007f8249801fe1a22007f8425801fe0f3a007f83c8801fe0002007f870a801fe1a2a007f8686801fe0682007f83e4801fe0d92007f8274801fe1a26007f819c801fe00c6007f848d801fe0696007f861d812fa00530dc30014c3454005309550014c36c4005306dd0014c3434005300070014c050c005300030014c2544005300010014c3854005300e70014c0dd4005304e90014c19f400530d0f0014c271c005307dd0014c1f6c005300650014c0054005300510014c01ec0053010d0014c05140053000b0014c00a400ff04a9003fc0dcc00ff0ab7003fc22d400ff0ba3003fc0d2c00ff0c7b003fc2ab400ff0067067e4001e0006000780008001e1b86000786868001e1b620007836e8001e1c2a000780738001e1a2a000781bb8001e06ea000782748001e0cfa000786898001e092a000782488001e000e007f824f801fe020e007f80d6801fe00de007f8247801fe0926007f825e801fe1a22007f83c8801fe0f3a007f86ef801fe034e007f80a2801fe02b2007f80ad801fe00fa007f8031801fe1836007f8598801fe19160cb6803ec344400fb0d0d003ec0d2c00fb0273003ec21b41a15006f80d6801be020e006f809f801be01ce006f8366801be09d2006f83ee801be0fb6006f8032801be00a2006f80ca801be021a006f80a2801be1422006f8353801be18be006f82e3801be07a204ee8035c36c400d706dd0035c385400d701ad0035c000400d70dc30035c343400d700e70035c345400d703770035c0dd400d704e90035c19f400d704a90035c31ac00d701a70035c051400d7015b0035c019400d7048f0035c124c00d70d110035c1e4400d7079d0035c1fbc00d70c910035c305400d7034b003140196138e006583ee801960fb6006580288373a000f00030003c0004000f0dc30003c3434000f0db10003c1b74000f0e150003c039c000f0d150003c0ddc000f03750003c13a4000f067d0003c344c000f09550003c001c00cb048f0032c124c00cb04bd0032c344400cb0e270032c09fc00cb07910032c1e7400cb07ef0032c377c00cb06e90032c056c00cb00630032c386400cb0d630032c12a400cb0997024e4018e0672006384ae82dc2000f0dc30003c3454000f09550003c000c000f09510003c0004000f0d0d0003c36c4000f06dd0003c3854000f00e70003c0ddc000f03750003c13a4000f067d0003c344c000f0d0f0003c271c000f07dd0003c1f6c000f00510003c373c000f00630003c01dc000f010d0003c0514000f00070032c002c00cb04a90032c00a400cb03730032c06bc00cb0e270032c22d400cb0ba30032c127400cb064f0032c33ec00cb034b0032c197c00cb0d110032c1e4400cb084b0032c12cc00cb0d970032c019400d70ca50035c01840fad00298274800a60cfa002981ba800a61a1a00298005800a6095200298073800a60d9a00298566800a611e60029850d800a618be002981aa800a611da002986dd800a606c20029817c800a6027200298486800a6062e049c8005c039c001701b106354001e1a2a000786868001e06ea000782748001e0cfa000783668001e156e0007813b8001e06e6000786318001e18d604a88001c000400070dc30001c343400070db10001c1b7400070e150001c039c00070d150001c0dd4000703410001c13a40007067d0001c1b34000700070001c0dcc000701b10001c06b4000701af0001c12a40007049f0001c1274000709550001c265c0007034b0001c002c000700030014c0d0c005300850014c050c00530d1d0014c1614005305f90014c2d84005303610014c0c140053094d0014c0d7c005304ef0014c169c005301510014c166c0053006b0014c20941c01) (ReplayFast.packedGroup 3 0x4984d680126017a00498479801261a22004980a580126028a00498249801260c9e00498384801260d02004986a08012610a2004984f380126095a00498301801260df20049812183422003f0d0d000fc004c003f035b000fc2acc003f00e7000fc3454003f0375000fc1b34003f04e9000fc134c003f0bbd000fc001c003f014b000fc0514003f015b000fc2f4c003f0709000fc1664003f0681000fc1a0c003f0b59000fc11ac003f09e7000fc0edc003f06f9000fc16b4003f00bf000fc0f1c003f000902fd4001e01ce000782748001e0cfa000780058001e0b3e000782548001e0272000784cb81272000700010001c370c00070d0d0001c36c4000706dd0001c3854000700e70001c34540007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30026c3854009b00e70026c0ddc009b03750026c19f4009b000b0026c377c009b059f0026c12a4009b0d110026c04e4009b064f0026c1274009b027b0077401261b86004986868012600260049870a8012606b6004986878012615660049868a8012612aa004986d8801260dba004980738012606ee004981ba8012606820049800f801260f22) (ReplayFast.packedGroup 0 0x26c1b34009b0db10026c1b74009b04e90026c370c009b0d0d0026c134c009b))))
def a9 : List (Nat × Nat) := [(1,0xd620e406a030013002d), (3,0x1ac42e00ff072035019e0be04001c40dc061027811406002d), (5,0x6b10b801e40e2061027811406002d), (15,0x6b132e955038a0ff072035017c08003881900c2030016808003e011), (20,0x35885f825c07f03881900c204f01f00c005e00e), (36,0xd6255407f83901a80c005f020006002e016808003e011), (38,0x35885c01fe0e406a030017e08003200c005c02d), (49,0x1a80cf06002f813e09804802100c2021), (50,0x1ac4ba011004c02400c2050027811406002d), (55,0x1ac4ba009804801fc0e2061027811406002d), (62,0x6350e285f81800bf057827c10007f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f81ba8007e1a1a001f868a8007e1c2a001f80138007e0286001f80038007e02b6001f80248007e01ce001f81ad8007e1a1e001f85ac8007e0dd2001f82358007e06b2001f80a78007e028a001f80a58007e0002001f868e8007e0686001f80018007e06ee001f84e38007e0fba001f83ec8007e0eae001f86298007e1716001f83bf8007e0b32001f800f80136011e004d84f3801360f06004d81938013609a2004d83eb801360b5a004d868480136066609e28024c000400930dc30024c3434009300270024c347400930db10024c1b74009301430024c3854009303770024c0dd400930d130024c1254009304910024c1b2c009307d10024c1b34009306c90024c13a4009303390024c21dc009309a30024c123c009304930024c3444009307910024c212c00930ddf0024c0544009300490026c0d2c009b068b0026c2374009b004b0690401261b620049836e801261b86004981ba8012606ee00498686801261a22004983c8801261bbe004980c780126029e004983f7801260962004980a18012606860049868a8012612ae004984aa801261c2a00498274801260cfa0049802480136132e004d841980136093a004d81b7801360272004d8386801360aa2004d8685801361402004d81868216200930dc30024c34440093079d0024c000c009303fb0024c3454009309570024c2554009300010024c3854009303770024c0dd4009303410024c13a40093067d0024c36c4009306dd0024c12a4009300490026c22dc009b042f0026c0c3c009b054d0026c0dac009b0bc30026c1e0c009b065d0026c0d34009b0c3f0026c2884009b094f0026c248c009b0445027d401261b620049836e801261b86004981ba8012606ee00498686801261a22004983c8801261bbe004980c780126029e0049868a8012612ae004984aa801261c2a004981ad801260af60049803f80126140a0d0a8013c000c004f0dc30013c3434004f0db10013c1b74004f0e150013c039c004f03770013c0dd4004f04e90013c19f4004f0d130013c0124004f048f0013c124c004f04bd0013c3444004f07910013c1fbc004f0ddf0013c1ba4004f015b0013c0134004f027b0013c009c01370e1f004dc358c013704a9004dc03bc0939002780248009e091e002782498009e1a260027825e8009e009a0027813a8009e1a16002781d68009e04f60027825f8009e0722002781a58009e1b620027836e8009e1b86002781ba8009e06ee002786868009e1a22002783c88009e1bbe002780c78009e02ee002780ab8009e02aa002780a78009e029a002780a58009e1c2a002783f78009e0dd2002784258009e0f3a002780018009e0002002780738009e09d20027833e8009e092a002782488009e0672002784d18009e0136002782118009e01de0027824e8009e02720027839b8009e0eb2002784078009e104a002780618009e011a002781978009e004e00a380128028e0b1600a3865f8028e1a4200a386cb8028e091600a380db812e2011b01690046c054c011b008d0051c185c014707a10051c0e5c0147010b0051c0f541489009b86898026e092a009b82488026e0002009b870a8026e1346009b81fd8026e0672009b82478026e0926009b86858026e1b86009b86868026e1a22009b84258026e00ba009b83f78026e0f22009b86d88026e0dba009b80738026e06b6009b82748026e0cfa009b82548026e074a009b857d8026e06ae009b80108026e0096009b86908026e1b2e009b825c8026e083e009b80418026e19d2009b84e98026e01ea009b80928026e0e7a009b81918026e17b2009b81ce81d6a0107092304384008607220021869a80086197e0021801c80086137a0021843f80086004204e28026c36c4009b06dd0026c370c009b03750026c0ddc009b0d0d0026c0124009b048f0026c124c009b0d110026c1e44009b0ddf0026c056c009b0e150026c1fbc009b06e90026c039c009b0d150026c13a4009b067d0026c013401070e1f0041c358c010704a90041c265c0939004d86d8801360dba004d86e18013606ea004d81bb801361a1a004d802480136091e004d8249801361a22004d83c8801361bbe004d80c7801360fde004d8258801360d9a004d82748013609a6004d868980136097a004d868a8013612ae004d84aa801360006004d8000801361c2a004d8073801360cfa004d824a801360922004d819c801361346004d81fd80136009a008384cb8020e10660083824e8020e06de008381d98020e0272008382e18020e0aa2008381ce8020e06b2008385008020e0ece0083842c8020e064e008382278161a009b00030026c0fec009b0db10026c1b74009b0dc30026c0dd4009b03770026c3434009b0d110026c1e44009b0ddf0026c063c009b014f0026c1b34009b04e90026c134c009b079d0026c3454009b09570026c2554009b00010026c3854009b035b0026c0d04009b067d0026c12a4009b004d0041c342c0107007f0041c22dc0107042f0041c0c3c0107054d0041c0dac01070bc30041c1e0c0107034d0041c1bac01070c3f0041c0c4c0107094f0041c13c40107065d0041c2a7c0107094d0041c213c010702450041c0aa40ac5007f8274801fe0cfa007f8254801fe1b86007f83f7801fe1c2a007f81ad801fe1a1a007f81bb801fe06ea007f86d8801fe0dba007f824e801fe0af6007f809c801fe0e6e007f86e9801fe0a4a007f83f5801fe06d6082a8026c0fec009b0d150026c2144009b09550026c36c4009b0ac10026c2b94009b04270026c15ec009b05610026c2a8c009b0d470026c30fc129d0049800180126066200498000801261c2a004981ad801261b86004986868012606ea004986d8801260dba00498365801261a1e004983e980126138e004983ee8012610ee004983ec80126091a00498559801260092004d81a58013600d6004d84798013200d700130035c039c00d7014b0035c051400d7015b0035c19ec00d707550035c2f4c00d707090035c1a0400d706830035c2b3400d703bf0035c2a0c0fd9) (ReplayFast.packedGroup 3 0x1f80008007e1b86001f86868007e1b62001f836e8007e1c2a001f80738007e06b6001f81ba8007e09d2001f833e8007e0d9a001f83658007e1a1e001f83e98007e138e001f83ee8007e0fb2001f86a18007e091a001f85598007e159a001f80358007e06aa001f80798007e0016001f84798007e1b76001f82548007e0272001f833881272000f00490003c36c4000f06dd0003c370c000f0d0d0003c009c000f01430003c3854000f00e70003c0d6c000f0d150003c0ddc000f03750003c13a4000f067d0003c343c000f0007000fc056c003f0b59000fc1ba4003f001f0026c123c009b04930026c3444009b07910026c358c009b0e190026c1274009b099702544007e1b62001f836e8007e1b86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9570003c009c000f01430003c3474000f00490003c001c003f034b000fc007c009b048f0026c124c009b0d110026c1e44009b07ef0026c212c009b0ddf0026c387c009b06e90026c0544009b015b0026c12a4009b0d630026c1a2c009b0b0d0026c08a4009b049d0026c01841a45001f80038007e0696001f80248007e004e001f80018007e0662) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdc30003c3434000f0db10003c1b74000f0e150003c039c000f0d150003c0ddc000f03750003c0d04000f04e90003c19f4000f06cd0003c344c000f04950003c2554000f) (ReplayFast.packedGroup 0 0x3c0004000f))))))
def a10 : List (Nat × Nat) := [(3,0x6b107f83901a80c004f020006002d), (16,0x4e823c0c005d027812006102d80f8076037016804001c004), (53,0x6b12bf15502e208003881840bc04f02280f806002d010007c030011), (65,0x1b40c90548280132094), (70,0x5c416c08003e81c40d806703081780ae05002300f807803701900c0042016)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158684800560c9e001580338005602860015800a8166a009b04e90026c19f4009b04a90026c004c009b00030026c0004009b0dc30026c3434009b0db10026c1b74009b0e150026c039c009b035b0026c0ddc009b03750026c343c009b004d0035c2b3400d70b590035c370400d700f50035c1ba400d706c70035c03ec00d7086f0035c1e0c00d70b430035c344400d70c730035c124c00d7048f03eb4013606b6004d868a801361b62004d819c801361326004d831c801360f3a004d859b801361a22004d8694801361442004d824980136009e004d85ca80136091e07d68009c000c00270e150009c370c00270d150009c13a40027067d0009c36c4002706dd0009c0dcc002701b10009c06b4002701af0009c12a40027049f0009c00f40939000780018001e0662000780008001e1b86000786868001e1b620007836e8001e1c2a000780738001e06ee000781ba8001e09d20007833e8001e1a26000780038004e093e001380838004e0026004d8247801360926004d8688801360f22004d83f7801361096004d86ef8013600ba004d80d380136028a004d80a88013602b6004d8035801360696004d80268026e1c32009b860e8026e0952009b824e8026e0136009d802b80276011e04bc804dc32fc01370d2106ee401ae1b62006b836e801ae1b86006b81ba801ae06ee006b8686801ae0926006b8688801ae0f22006b86ef801ae02a2006b80d3801ae0fde006b870a801ae020e006b8274801ae0cfa006b8689801ae17ea006b841d801ae0052006b824e801ae0952006b803f812f2009b0d130026c1254009b04910026c0004009b0e150026c268c009b03390026c36c4009b06dd0026c370c009b03750026c0ddc009b0d0d0026c000c009b03310026c001c009b00130026c123c009b04930026c3444009b07910026c377c009b01510026c069c009b084b0026c0174009b04e90026c19f4009b049f0026c041c009b004d0035c01ac013704bd004dc015c01370029004dc32fc01370c8703ea401ae0006006b8689801ae092a006b8248801ae0002006b870a801ae1346006b81fd801ae0672006b86e1801ae0926006b8688801ae0f3a006b8686801ae09d2006b833e801ae093e006b8083801ae1a2a006b81bb801ae0682006b86d8801ae12a6006b8428801ae00d6009b803f8026e0136009d86c2802761302009d82b0802761532009d8551802760862009d83438253a0137042f004dc1e7401370d15004dc0ddc01370db1004dc23e401370c93004dc27f401370561004dc10c4013701cf004dc1c74109d008f82498023e1a22008f83ce8023e1a2a008f86898023e1c36008f80598023e1a16008f85a2812fa00ff0493003fc344400ff07ef003fc1e7400ff0791003fc343400ff0db1003fc1b7400ff013f003fc345400ff0d13003fc213400ff086d003fc12fc00ff0b450685401ae1b86006b868a801ae0926006b8688801ae0f3a006b8428801ae12a6006b83f7801ae0f22006b8274801ae0cfa006b824f801ae0002006b8686801ae0682006b86d8801ae1a26006b824e801ae0faa006b85fe801ae197e006b870d801ae0166006b8685801ae097e006b84c0801ae1826006b811b81582009b0d130026c1254009b04910026c0004009b0e150026c268c009b03390026c36c4009b06dd0026c370c009b03750026c0ddc009b0d0d0026c000c009b03310026c001c009b00130026c123c009b04930026c3444009b07910026c377c009b018f0026c0544009b014f0026c069c009b07ef0026c13a4009b067d0026c127c009b01070026c04fc009b035b0026c12a4009b05770026c20e4009b00270026c1274009b004d0035c321400d70057025e401360006004d81fd801361b86004d8249801361a22004d83ce801360002004d868a801360682004d86d88013612a6004d842880136009a006b8685801ae1302006b86c4801ae0ac2006b85518253a009b0dc30026c124c009b0d110026c1e44009b0d0d0026c36c4009b06dd0026c04fc009b07ef0026c3854009b01070026c20e4009b079d0026c000c009b00010026c3454009b03410026c13d4009b00a70026c0274009b0c8d0026c171c009b041b0026c23e4009b036b0026c0574009b05610026c08dc009b02570026c07f40c99002781d98009e02720027844a8009e1ba6002781ee8009e099a002783c18009e03260bc28009c370c00270d0d0009c3854002704e90009c19f40027049f0009c041c00270db10009c1b740027013f0009c0004002700e70009c0dd4002706cd0009c1b2c002707d30009c271c002707dd0009c21dc002707d90009c12340027001f0009c1f54002700490009c34440027004d0009c193c002700270009c004c00d7034b0035c1a9c00d70c5f0035c13bc00d703d10035c183c00d706fb0035c066c00d701a50035c0ee400d708d50035c178400d7046b0035c0f1c0ced004d80838013601ce004d83e48013609d2004d805a80136186e004d8035824e200930d0d0024c0ddc009303750024c1e440093084b0024c37740093014506ef4009e1b86002786868009e06ea002786d88009e0dba002786888009e0c9e002780098009e11e600268009c36c4002706dd0009c370c002703750009c343400270e150009c041c0027001f0009c04fc002700130024c2ef400930d150024c343c009301450024c01ac009307570024c280c009300ad0024c2d0c00930b4506844009e09d2002782598009e1b860027868a8009e12a6002786888009e0926002786d88009e0dba002786868009e027e002780098009e177a0027870a8009e01ce002781ba8009e0d9a002786878009e0d4e0027862f8009e157e002782678009e025e002782778009e07a20027832a8009e1686002782578009e10a2002786f58009e0c06002783078009e048a002780ca8009e0d020b5c800fc004c003f00e7000fc13a4003f067d000fc12a4003f0c6b000fc052c003f0145000fc056c003f0c53000fc1a04003f046b000fc201c003f09e7000fc0f1c0b59) (ReplayFast.packedGroup 3 0x34b0035c09fc00d702770035c09f400d700150035c1e4400d7079d0035c1fbc00d7084b0035c019c00d7006b070f4019e0d9a006786d88019e0dba006782748019e1b86006786868019e09a6006780008019e1a260067824a8019e0922006783658019e0fa2006783e48019e0d92006784d78019e110a006782cd8019e00ce0cfc8035c0ce400d70dc30035c343400d703750035c36c400d706dd0035c385400d700e70035c13a400d7067d0035c12a400d70c6b0035c05dc00d7014f0035c053400d700010035c345400d70cc10035c349400d70d270035c33ec00d70d030035c013c00d704e70035c365c00d703a50035c0fec00d70ca50035c2bec00d70a8d0035c0d5c175d00158688800561a52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b8027801ae1326006b869d801ae0fae006b818f801ae0c72006b8284801ae1002006b8327801ae1896006b8348801ae0ec60d1a8026c004c009b00070026c000c009b00010026c370c009b0d0d0026c36c4009b06dd0026c3854009b00e70026c0ddc009b03750026c13a4009b067d0026c12a4009b0c6b0026c0544009b015b0026c013400d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6b84e3801ae0002006b8694801ae0662006b86e1801ae1a1a006b86d8801ae0dba006b870a801ae01ce006b868a801ae06ee006b8366801ae09d2006b819c801ae1a7a) (ReplayFast.packedGroup 0 0x1ae1a22006b8249801ae091e))))))
def a11 : List (Nat × Nat) := [(3,0x35883901a80c004f020006002d), (9,0xd620e406a030010202d), (10,0x197825c0c005d02b812007102780f806002d), (15,0xd6255407c02000e206102f013c08a030016808003e011), (19,0x358997c2f812c06282000fe07d03c81c40dc06102280fc06002d), (36,0x1ac4cbe5540e2839010007101800b4040011), (38,0x35883fc1f00e406a030006002d), (51,0x1ac425c0c005d02d80c803e01800bc05a004), (53,0x35899781fe0d406002f813e09904001f405a021), (63,0x6b12fc87142fc0fd07c83901800af04001fc0bc03e), (71,0x2fc87142fc0fd07c83901800af04001fc07e01f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d80a580136034e004d80a98013602aa004d860a80136093e004d8572801361572004d868580136097e004d85c380136004206768004c107c001301250004c04740013065d0004c1dbc001301c104174001e0026000780018001e0002000786e18001e1a1a000786d88001e0dba0007870a8001e01ce000781bb8001e06ea000782748001e0cfa0007800380026009a0009824f80026027e000980838002600ce00098004801de06960077803b802960f2200a583ce802960fde00a586ef80296034e00a580a28029602b200a584368029617ea00a5842680296093a00a5805180296091e00a584e3802960fba00a5804b8322a01470d130051c124c014704bf0051c09bc1a150097801f81f7200ef0009003bc0d2c00ef0067003bc370c00ef0d0d003bc385400ef04e9003bc19f400ef004d003bc127c00ef0107003bc36c400ef06dd003bc04fc00ef0013003bc001c00ef0003003bc000400ef00e7003bc0d6c00ef0375003bc1f2400ef06cd003bc343c00ef0497003bc126c00ef0d11003bc34a400ef0493003bc1f5400ef048f003bc271c00ef003f003bc01dc012f01a7004bc0544012f015b004bc183c012f05b1004bc01ac012f0a4b004bc2d64012f0167004bc0f140ced007781a5801de020e00778073801de0d4e0077862f801de11e600778277801de186e007781ea801de07a200778327801de0c1e0077813c801de032a007780d0801de0ca200778340801de18a6007784f381e82007f0339001fc013c007f07d7001fc0fec007f0889001fc2da4129d000986e1800261a1a0009870a8002609d20009833e80026009a0009824f80026020e0009800980026000e00098001800260002000986d8800260dba00098073800261a2a000981bb8002606ea0009868980026092a00098248800260012003f83c8800fe0f3a003f83f7800fe1bbe003f84c9800fe18e6003f80a2800fe02b2003f80ad800fe0672003f8114800fe0e36003f86918322a001300670004c0134001300130004c001c001300030004c000400130dc30004c343400130db10004c1b7400130e150004c039c00130d150004c0ddc001303750004c343c00130d110004c34a4001304930004c1f540013048f0004c271c001300a30004c00fc001301450004c1a0c001307570004c1a3c00130a2d0004c2d0c00130009003bc31cc0fad003f86e1800fe06ee003f868a800fe1c2a003f8001800fe0026003f8003800fe00ce003f8000800fe1a52003f8026800fe0faa003f8688800fe0926003f8247800fe0146003f84e3800fe0d96003f83e9800fe1a1a003f8274800fe0cfa003f824f800fe020e003f86d8800fe0dba003f809f800fe12a2003f8073800fe06ea003f8366800fe1a1e003f824b800fe0936003f8353800fe18be003f826f800fe099e003f8277800fe1686003f81e8800fe10ae003f84c9800fe18e6003f8102800fe09ce003f829d800fe0012003f8603800fe166a003f8199800fe0d1e003f8525800fe0962003f801f801de032a0077803b8025e01fa009783878025e0c1e009782e38025e0ca60097804b8029604220d088051c0ce40147004f0051c264c014707d70051c26ac0147088904b24019e1b86006786868019e1b620067836e8019e09d20067833e8019e009a0067824f8019e027e006780098019e000e006780008019e1c2a006780738019e06ea006782548019e18d6006780d38019e02a2006780338028e069600a385f08028e00d600a383c88028e0fde0c148035c0d2c00d70d110035c194400d7026f0035c09e40029006786e18019e1a1a006781ba8019e0026006786d88019e0dba0067870a8019e01ce006782748019e0cfa006782548019e18d6006780d38019e009a0067824f8019e1a2a006780038019e12a2006780018019e0002006781bb8019e00ce006b83c8801ae0f3a006b83f7801ae1c3e006b86398383200cf0dc30033c343400cf03750033c36c400cf06dd0033c385400cf00e70033c13a400cf067d0033c12a400cf0c6b0033c05dc00cf015b0033c051400cf01a70033c127c00cf01070033c000400cf0d0f0033c125c00cf049b0033c344400cf0d290033c124c00cf048f0033c271c00cf00670035c292c00d70d3f0035c21bc00d7068f0035c0d6400d7049d0035c1f5c00d703270035c10bc0f85006786888019e0926006782478019e0002006786948019e1c2a006786e18019e1a2a006786868019e06ee006786878019e0672006780278019e1326006784c58019e0fae0067831c8019e0a12006784d68019e07d2006786e58019e0ca2006783948019e1a360067805383052009b0dc30026c3454009b00130026c001c009b09510026c000c009b00010026c3434009b0db10026c1b74009b0e150026c039c009b03770026c0dd4009b04e90026c19f4009b0d130026c013400cf006b0033c0d2c00cf027f0033c09dc00cf027d0033c03bc00cf049d0033c04e400cf009d0033c126400cf07910033c1e7400cf07ef0033c212c00cf0bcb0033c215c00cf06e90033c12c400cf014f0033c054400cf015b0033c063c00cf0d630033c019c014704bd0051c330401470cfb0051c123c0147075f0051c013c014707370051c1964014707d70051c22c40ca5009d8688802761a52009d86848027617aa064e8035c000c00d7004d0035c108c00d700130035c001c00d70dc30035c343400d70db10035c1b7400d70e150035c039c00d70d150035c0ddc00d703750035c13a400d7067d0035c265c00d7049d0035c01ac013b0791004ec1e74013b07ef004ec2f2c013b0993004ec1ba4013b015b004ec0ce41ac5006b86d8801ae0dba006b8274801ae0cfa006b824e801ae0272006b8198801ae0002006b86e1801ae1a1a006b870a801ae01ce006b81ad801ae1a2a006b81bb801ae06ea006b81a0801ae1a22006b8694801ae0926006b8247801ae00d6009d804d802761a76009d83eb802760aba009d83278027616ae009d85aa802760ee6009d823880276028a0d40804dc301c165d) (ReplayFast.packedGroup 3 0x2182d2800860296002180aa8008600420025832980096101e0025844d80096004a00778256801de006e09bc8033c0fec00cf041f0033c0d8400cf011f0033c1dbc00cf04550033c08b400cf02f70033c11cc00cf05170033c21f400cf08e90033c103c00cf077504b2401361b86004d8686801360002004d86d8801360dba004d8003801360112004d8694801361096004d802e80136197e004d83ce801361a2a004d8042801361982004d842880136068a004d84a980136010e004d865c8013612be004d81a5801360d9a004d8274801360f22004d8269801360fba004d8247801360926004d83f78013600ea004d8009801360006004d870a8013601ce004d833e801361a26004d8004801360b4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2186868008610960021802e80086197e002184288008612a600218043800861972002184af800860696002183f780086096200218366800860f2200218269800861a6a0021803a80086002600218001800861c2a002180738008606ee002181a080086092a00218248800860672002184d18008607f60021854c8008608620021832e8008600ce) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x218042800861982002186e1800861a52002183ce800861a2a002181a28008615720021825f80086092600218572800861a1600218274800860cfa00218026800860952) (ReplayFast.packedGroup 0 0x218000800861b620021836e80086000e00218044800860fba00218247800861a26))))))
def a12 : List (Nat × Nat) := [(3,0xd620e406a030006002d), (4,0x3ab1c0ccbe0e405802bc15209903c81c40d2064), (16,0x35883fc1c80d4060027805a021), (31,0x5d007e83e41a809f04c8184042011), (38,0x1ac41c80d406002780f202d), (53,0x197825c0c005f827c12007102780d806002d), (75,0x5d007e83e41a809f04c82400c2021), (77,0x6b12e803f01c0080028013c08a030016808003a011), (78,0x19781800ba057024010007d038813c07c02d), (81,0xbf20c005f827c074036)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd110010c34a400430a530010c276c004304930010c0224004306910010c123c004300210036c01b400ef0373003bc06c400ef01ad003bc06bc00ef0e31003bc12a400ef049f003bc127400ef07d7003bc2c3c00ef02e5003bc255400ef05e5003bc2af400ef004f003bc30cc00ef0651003bc342400ef040b003bc01ec00ef0bf9003bc1dc400ef052b003bc193c00ef0947003bc09fc00ef03050291401b61b86006d8001801b60f32006d8688801b60926006d8247801b60002006d8694801b61412006d870a801b60682006d803b801b6010a006d819c801b6009e006d80368021e0fae008783ea8021e085e0baa8042c1b34010b0db10042c1b74010b04e90042c370c010b0d0d0042c0dd4010b03770042c000c010b02810042c343c010b02830042c276c010b04d30042c34cc010b0a530042c0004010b07990042c34a4010b06910042c0224010b0e150042c1414010b0a090042c039c010b0bbd0042c01d4010b04cf05a0401b60042006d86e1801b60006006d83cc801b61a22006d8249801b6091e006d86d8801b60dba006d8000801b61a52006d8044801b606ea006d81bb801b60502006d8687801b60506006d84ed801b61c2a006d8028801b6009e006d8036802161a76008580118193a00ef0021003bc370c00ef0003003bc1e6400ef0d11003bc124c00ef048f003bc1b3400ef0db1003bc1b7400ef04e9003bc343400ef0375003bc0ddc00ef0281003bc343c00ef0283003bc276c00ef04d3003bc000400ef0d29003bc022400ef0a53003bc385400ef0505003bc282400ef0d33003bc039c00ef035b003bc19f400ef04a9003bc2b2400ef0145003bc019400ef0075003bc0ce400ef004f003bc01b400ef07d7003bc127c00ef0577003bc224c00ef0c8f003bc31040939007580ac801d6028a00758348801d618a6007586d781a3a00db0dc30036c0dd400db0d0d0036c385400db0db10036c1b7400db00e70036c000400db00030036c1e6400db0d110036c124c00db048f0036c34a400db00890036c051400db00650036c0cc400db01510036c008400db06cd0036c13a400db03770036c0a0400db0d0f0036c0a0c00db09db0036c134c00db0d330036c294c00db06910036c10dc00db03390036c34f400db004f0036c2a3c00db0d3b054b400861b8600218001800860f320021868880086092600218247800861b620021836e80086000200218694800860112002181bb8008608720021821d800861c2a00218686800860a0a00218504800861a66002180738008606ea002181a08008609d20021833e800860d9a002186878008610ee002183ec80086000e002180098008606e6002180d680086035e0021871880086161e0021824f80086093a002183eb800860ca2002182f2800861aaa0d588009c3434002703750009c0ddc002702810009c0a0c002709db0009c134c00270a530009c1a44002700890009c2ef400270b410009c24440027014503554001e0112000782748001e0cfa000782548001e0362001e8001c000400070dc30001c343400070db10001c1b7400070e150001c039c00070d150001c0ddc000703750001c13a40007067d0001c1b3400070d130001c1254000704910001c000c000f00130003c001c004303450010c0224004300850010c021c004300750010c1f7400430d290010c32e400430cc10010c123c004307910010c1e74004307ef0010c254c004308510010c257c004304930010c134c004306e90010c0d2c004300210036c2cac00db0b8f0036c09fc00db04bf0036c342c00db049f0036c213400db03910036c068c00db01a50036c069c00db01ab0036c169400db00090036c12a400db00250036c127400db04610036c01b400ef071b003bc086c0099006d81b0801b609d2006d833e801b6093e006d820f801b6105a006d82ed801b606aa006d8065801b60cca006d8474801b60cba006d82fa801b60382082e8026c0fec009b0a8d05cb4009606ee002581ba800960d760025843d800960f060025803680096023e08248010c370c004300010010c36c4004306dd0010c001c004300890010c34a40043079d0010c3454004300850010c3304004308510010c0d14004309530010c021c00430cb90010c257c0043034b0010c385400430d0d0010c1fbc004306e90010c1b34004304e90010c1e44004304d30010c212c004307dd0010c123c00430d350010c01d4004300130010c000c004300e70010c0d6c004303750010c19f400430d130010c1254004304910010c343c004304970010c126c00430cbf0010c01740043004d0010c12a4004300210012c127c004b00670012c066c004b01a50012c069c004b05a50012c009400ef0acd003bc1fdc00ef0715003bc0d5400ef00cb003bc0cbc00ef071b003bc2de40cb9002586d8800960dba002580038009600ea002586e1800961a1a0025870a8009601ce002583668009609d20025800080096011200258694800960f220025826980096002600258042800961982002583ee80096091e002583f7800960dd2002583ce800961a2a0025842880096068a002584a980096010e0025865c8009612be002581a5800960cfa002580268009609520025801080096093e0025803380096034e002582d2800960006002581bb8009606820025868980096092a00258248800960672002584d18009607f60025854c8009608620025832e80096004a0077808f81dba00cf0d0d0033c13a400cf067d0033c2fd400cf007f024e4009607f60025822a80096045a002582428009610fa002582c0800961136096a8010c13a40043067d0010c0134004304a90010c370c00430d0d0010c000400430db10010c1b74004300070010c022400430d290010c212c0043005d0010c32fc00430e150010c1fbc004306e90010c1e74004307dd0010c123c004300850010c3304004303450010c004c004300030010c039c00430d150010c0ddc004303750010c2b9400430ab90010c03bc0043049d0010c0084004b0d630012c044c1a89) (ReplayFast.packedGroup 3 0x91b0011c193c00470a970011c0544004500218000800861b8600218001800860f3600218694800861a1a00218696800861a220021824980086091e002184e3800860d22002186d8800860dba00218044800861c2a002186878008611f600218374800860d9a002182748008606f2002182298008608a2002183768008606ea002181bb80086050e0021823d8008608f2002181ae8008601ce002185de8008600ea0021865a800861b760021836d813ba000700010001c385400070dc30001c345400070d0d0001c0ddc000703750001c0d04000704e90001c19f400070db10001c1b74000706cd0001c343c000700030010c34cc004307990010c10dc004302810010c0a0c0043043b0010c10e40043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79b0011c34a400470e150011c00840047004b0011c0a14004703390011c3444004704930011c123c0047004f0011c243c0047034b0011c0144004708770011c343400470d2d0011c271c004706910011c36c4004706dd0011c0224004706cd0011c13a4004703790011c114c004704510011c1bb40047047b0011c11e40047035d0011c34ec0047) (ReplayFast.packedGroup 0 0x11c370c004703750011c0ddc004700030011c0a1c00470d150011c00040047))))
def a13 : List (Nat × Nat) := [(1,0x358839018002d), (3,0x35895501f0071030817809e045016808003e011), (9,0xeac70332e955038a0e406a82000e2050016808003e011), (16,0x6b1060020005a020), (17,0x6b107f830010002d), (18,0xcbe1c50be04e817407f03e81c40d206101f00ec06402d), (38,0x7e833c1520a004f8274132084), (51,0xd625f90e285f81f20e406002bc10007f03201780a803e), (58,0x15502e20cc064030010806e02f014009e0450180080022004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a50042c0004010b06cd0042c344c010b04950042c29a4010b0c9d0042c12ec010b01090042c297c010b09090042c1c1c010b02df0042c0684010b01a70042c06a4010b00870042c2a14010b0aa70042c1754010b033d0042c1964010b07bb0042c1cc4010b09750042c27ec010b040d0042c0974010b020d0042c1dbc010b0a7f0427401b61b62006d8372801b6124e006d8274801b60cfa006d824f801b60006006d8000801b61a26006d824a801b6010a006d8534801b60976006c8042c0ce4010b00030042c1264010b065b0042c256c010b02c50042c19a4010b03550042c13a4010b067d0042c1b94010b04a90042c1284010b015f0042c36c4010b06dd0042c1b34010b02d30042c326c010b09a50042c1974010b02e30042c253c010b01250042c14fc010b01770042c0224010b00850052c168c014b04d70052c0d94014b06590052c075c0f8100858274802160cfa00858372802160952008582508021602be0085819c8021600060085824c802160cb6008584ad80216058a008583348021606aa008586d8802160dba00858092802160a7e008580bb80216000200858366802160282008580428029603d600a586548029614ea0d2e8044c19f4011306e50044c12a4011301250044c196c011308530044c1a14011300850044c168c011304d70044c0d94011306590044c0a7c0acd0085832d8021606ce0085834f80216132a0085832c8021602660db68036c0ce400db04990036c196c00db095b0036c36c400db06e50036c249c00db02c50036c19a400db04a70036c10a400db09010036c13a400db067d0036c127c00db04a10036c12a400db03a50036c000400db06dd0036c344c00db0a690036c297c00db06570036c0b7c00db00870036c01b4010b00850044c254c011301a70044c0544011301770044c30d40979008781ff8021e03a605788042c0004010b06570042c1264010b065b0042c13a4010b067d0042c1b94010b04a90042c129c010b04a50042c1284010b0db10042c1b74010b0d130042c214c010b006d0042c0d9c010b09530042c12f4010b0a9d0042c1d2c010b01c70042c076c010b0cad0042c213c010b07f30042c1964010b01b50042c135c010b03610042c0494010b065d0042c0a2c0ab5006d8429801b612fa006d815b801b6087e05468027c1264009f04e90027c19f4009f06e50027c12a4009f03390027c128c009f06ad0027c0004009f0db10027c1b74009f06cd0027c344c009f04950027c27d4009f09610027c013c00db00770036c014400db09e50036c2ed400db09190036c31c400db034f0036c197400db007b0036c29a400db04bb0036401ee15e6007b8169801ee05b2066e8036c36c400db06dd0036c13a400db067d0036c1b9400db04a90036c01dc00db03390036c29a400db006d052f401de07ba00778250801de074a0077849b801de0d9a00778274801de02ee007780c7801de11fe00778280801de0fca00778406801de0246007781e2824ea00db04e90036c19f400db06e50036c12a400db04a70036c000400db0db10036c1b7400db06cd0036c014400db09e50036c2ed400db09190036c31c400db034f0036c338c00db02dd0036c25d400db02cb02964014601c20051809e83122009f09610027c1264009f03390027c196c009f02c50027c2554009f00210027c00ec009f004b0027c29a4009f04bb052f4012e0fd2004b82538012e0946004b82508012e0836004b81fe8012e0372004b82a18012e03fa004b812a8012e129e004b818681532007707e9001dc129c007704a5001dc128c00770427001dc0ffc007701d3001dc18f40077096d001dc098c0077030104c64008609320021832d8008612aa00218274800860cfa00218372800860952002181ee800860942002181d280086126e002182528008613320021858a800860cba0021832c80086024a0021809b800861b6e002180758008602ee002180c780086148a00218315824ea000704a10001c13a40007067d0001c1b94000704a90001c0e94000709450001c24dc000704f70001c129c000704a50001c128c000700010001c36c4000706dd0001c1b3400070d110001c34dc00070a870001c124c000703430001c24b400070a690001c10940007048f0001c1954000706b90001c0cc40007041b0001c049c00070a750001c2e6c00070a790001c290c000705e70001c0f74000704170001c0cec00070ba10001c1c2c000707110001c06240007003b03624000609d20001833e8000606f2000186d8800060dba00018366800061a1e000186e18000606ea000181bb800061a1a0001868a800061c2a000181ad8000601ce000180008000e0006002182288008608a60021822c800860f360021823c8008608f6002186968008611f60021814280086050e0021822b800860dda00218688800861a52002183748008609260021804480086091e002184e3800860042004b81b98012e0362004b80d68012e035e004b82548012e093e004b824e8012e18c2004b82fc8012e1a12004b83288012e0046004b80208012e1b32004b832a8012e0842004b82408012e0fc2004b81aa8012e0a8a004b84a78012e1812004b81838012e0fae004b82868012e180e004b81ac8119a008300510020c00fc0fb5002383488008e01ce0023843b8008e0fb20023861e8008e0082002380728008e0e0a002386d78314a00430dc30010c000c0043079b0010c3444004304930010c123c004309c70010c36c4004306dd0010c000400430d290010c022400430e150010c343400430d0f0010c23ec004306e90010c1b34004304e90010c0de4004304530010c1144004306ed0010c0dd4004303770010c0a1c004302850010c0d7400430d150010c19f4004300210011c0ce4004708770011c012c004700510011c013c004707db0011c1f5c0047090f0011c0d2c004700230036c127c00db0dad0036c193c00db0b9f0036c315400db0d090036c194400db03ad0036c301400db01290036c069c00db004d0036c37c40939) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49f0036c249c00db09010036c01b4014f00850053c0294014f0c75025d40296094600a5820d80296124a00a5819880296027e00a58274802960cfa00a5837280296095200a582508029602be00a5824c80296074a00a58252802960d9a00a583ec80296148600a5808480296005e00a5838380296034600a580d380296035200a5855380296123200a582ea802960cb200a5832e8029605b600a584fd8029616ee00a580de80296120e00a583b7802960daa00a582098029614e200a583038029615f200a580938192a010b04e90042c19f4010b049f0042c36c4010b06dd0042c04fc010b04a70042c1b94010b09270042c10a4010b04a90042c1284010b015f0042c2404010b03a50042c0ce4010b) (ReplayFast.packedGroup 2 0x36c1fa400db04a70036c109400db04f70036c128c00db030d0036c083c00db0bb90036c09ac00db023f04a64013e12aa004f82538013e0946004f85c08013e1b4e094c8001c1ab4000700010001c13a40007067d0001c36c4000706dd0001c344c000704950001c1b94000704a90001c000c009f04990027c013c00db))))
def a14 : List (Nat × Nat) := [(0,0x1ac418002d), (1,0x35887101c80d4060027812208003000c0042010), (16,0xd6265f0e203fc1c80d4068024410808003e81c409c030), (17,0x1740aa80cc064030013c09004201c40dc06102f013c08a03b01b80c0022004), (29,0x3880ff07203841a80cf0500274122085), (32,0x2e803f41f20d404f8184042011), (37,0x1c407f83b81bc0d40500264122085), (39,0x1c407f83901bc0d7068033c19804e), (40,0x1d58e0617007202000fa07903881bc09e030), (54,0xe203fc1c80db06a033c15a09d), (59,0x1ac438817104001f40f2071), (61,0xff070834019a0c905b8280132091), (66,0xd626890e203f81c80e10600278130091040013c060021), (67,0x1b80bc0500274122085), (68,0x3ab1c0cd121c40b803901bc0dc06d83501a00c8048821010007f0388138092030), (82,0xd6265f2fd17403880fd072038413c09904882000fe07102780f806002c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf18497803c605aa00f180bc803c60c2600f180ce803c6033e00f180d1803c6035600f1823e803c60c1200f18393803c6067e00f1841b803c6096200f1832e803c60e5e00f18396803c6058e00f1825c803c610aa00f18453803c61a6200f18078803ce06b200f38080803ce0c1600f38332803ce0ca600f38225803ce10ca081a8078c129c01e304250078c129401e304a10078c1b1401e3075d031a403ae09d200eb833e803ae093e00eb86d8803ae0dba00eb809f803ae130a00eb8250803ae1a2600eb824a803ae06da00eb81d2803ae02be00eb848c803ae0e0e00eb8493803ae0cba00eb80d1803ae035200eb816d803ae05a600eb84fd803ae0baa00eb8539803ae0daa00eb80e0803ae15f200eb8093812e201ab04e9006ac19f401ab049f006ac36c401ab06dd006ac32f401ab00d50075c331401d7013f00734030e0d5a00c380018030e148200c3865f8030e014e00c380728030e09d200c3833e8030e093e00c386948030e093200c382538030e000200c386598030e084a00c3819c8030e094a00c382518030e1b6200c3836e8030e1a2600c3824a8030e092200c3840c8030e018600eb8662803ae027e00eb8073803ae0cb200eb8623803ae124200eb80f0803ae05ba00eb8493803ae059a00eb817e803ae0af200eb8276803ae09c200eb820e803ae082600eb82a9803ae04be00eb81b0803ae0a2600eb81b28168a01cf04e90073c19f401cf0ad90073c2a9c01cf092f02544039609d200e5833e80396093e00e583ff80396094a00e58000803961b6200e5836e803961a2600e580c78039601a600e5825480396125e00e58304836f201a701770069c054401a7014d0069c069c01a704a10069c0e9401a500e382518038e083600e384ad8038e094e00e386d88038e057e00e380708038e124e00e382418038e05aa00e384bb8038e05b200e380fe8038e05fa00e384b58038e0afe00e384238038e108600e382098038e082a00e381fe8038e051e00e381488038e0a3600e382a98038e047209668070c0afc01c3095b0070c0b6c01c302f30070c19a401c306750070c0b3c01c3094f0070c0a7c01c307c10070c159c01c301df0342403560d5a00d584c280356198e00d584ad8035609d200d5833e80356093e00d5869480356000200d5865980356094a00d5825180356094200d586d8803560dba00d58366803561a2600d5824a80356197a00d5806a80386095200e184978038612f200e1809b80386017e00e18082803860cba00e18335803860e5e00e1833a80386035600e180c480386031600e1825c803860a7a00e1822480386074200e1822380386103600e18698803860d6e00e1831682fea01ab04e9006ac19f401ab049f006ac1b7401ab07c9006ac0db401ab00b7006ac249c01ab065d006ac0b0401ab02d303344030e0d5a00c384ad8030e09d200c3833e8030e014e00c3824f8030e000600c3865f8030e0ffe00c380008030e196600c385208030e067200c382528030e094200c386d88030e0dba00c386898030e092a00c382488030e103200c3838c8030e074600c380658030e018600d580d380356029a00d580a88035602ee00d580c78035601a600d5825480356125e00d58304836f201a704e90069c19f401a7049f0069c128c01a704a10069c2e3401a70c350069c2d4c163d00cb86d88032e188e00cb815f8032e05ba04828061c1ab40187095b0061c13a40187067d0061c127c018706af0061c123401870d290061c000401870cb30061c13dc018704a70061c1294018704a30061c128401870db10061c1b74018706cd0061c32f4018700b90061c12a40187092f0061c25e40187041d0061c04dc018700bf0061c1974018702d10061c0b04018709630061c120c018709730061c0a24018706e30061c2a24018702530061c0d84018703030061c3144018705a30061c05041a6100bf8075802fe0d3a06a0805cc13a40173067d005cc127c017304a7005cc1094017304a5005cc128401730db1005cc1b74017307c9005cc344c01730495005cc0db401730927005cc0b7c017300b7005cc1974017302c1005cc2dfc0173094f005cc25c401730667005cc083c0173030b005cc073401730415005cc206c01730943005cc349401730249005cc1d2c01730931025c402de1b6e00b78075802de026600b7809683002014f00030053c34a4014f04990053c129c014f00010053c32cc014f04250053c0ce4014f04a30053c1ab4014f04e90053c19f4014f0db10053c1b74014f06cd0053c344c014f04950053c1244014f09f50053c200c014f09690053c2584014f05e70053c12a4014f00770053c029c016f0051005bc2794016f0bb5005bc2464016f0c71005bc0d3c016f065d005bc02c4016f0819005bc3684016f02d3005bc19bc016f072d005bc25dc016f084f005bc2154016f01fd005bc0c04016f0b6b005bc08f4016f057f005bc104c016f028d005bc25640a2500b18490802c605ba00b18165819ba014f09610053c0004014f0cb30053c0ce4014f04a70053c128c014f0cc50053c029c016300ad0058c1c840163094d0058c2ee401630bcf0058c253c016302cf0058c07f4108900ad84c2802b6198e00ad86d8802b60dba00ad8274802b60cfa00ad84b4802b6095200ad803b802b607ba00ad8250802b6074a00ad84b0802b6100600ad83f4802b61a5200ad8253802b6094600ad8366802b6197a00ad809b802b61b6e00ad83d5802b60cba00ad80c8802b60cea00ad8280802b613ee00ad829e802b6061a098c8053c3314014f04e90053c19f4014f09690053c12a4014f03dd0053c2584014f08030053c1fa4014f0d290053c0004014f0cb30053c0ce4014f09370053c129c014f04a30053c36c4014f06dd0053c1f24014f06cd0053c344c014f04950053c1244014f08190053c1c64014f006d0053c253c014f03010053c2e04014f098d0053c2534014f036f0053c0d7c014f07e50053c0644014f07e30053c1974014f02c10053c28f4014f004f0053c0b740cdd) (ReplayFast.packedGroup 3 0xc385dc8030e131a00c384a68030e06d600c381b18030e054a00c3840e8030e139200c383398030e0efa00c3815c8030e0b6a00c3853b8030e133200c381948030e02ea00c3801d8030e014e00c382478030e097600c3825e8030e125a00c385fc8030e097200c3835b8228a014f04a50053c1284014f07d90053c2424014f092903eb4000e126e000382528000e0946000382508000e0d5a000380008000e09d20003833e8000e1b620003836e8000e0d9a000386898000e092a0003819c8000e000600a785208029e196600a786948029e197e00a783ff8029e014e00c3824f8030e01ca00c38061803ae130a00eb8663803ae005e00eb806a803ae01c600eb8662803ae021200eb8075803c60952))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1370075c337401d70cc90075c191c01d701270075c1b3c01d707490075c1fd401d706bd0075c24ec09a900c382748030e0cfa00c3859e8030e07ba00c384b08030e0fd200c382508030e074a00c382538030e094a00c382518030e000200c386d88030e0dba00c383668030e1a2600c3824a8030e058a00c384aa8030e009e00c384a78030e061a) (ReplayFast.packedGroup 1 0x75c0f7401d704a10075c0e9401d709370075c129401d700010075c36c401d706dd0075c336c01d70ce70075c31f401d70cd50075c338401d7096f0075c24b401d7))))
def a15 : List (Nat × Nat) := [(1,0x1ac43880e406a030013c08003000c0042010), (83,0x5d00e2047813c09c04c00f804000e), (86,0x35887101fe0e4070835019e0cc060028013209004001f4060010), (88,0xff070834019a0c905d82b414009d), (91,0xe0617004001fc0f20720388134092030), (92,0xd6265f2e8969c38817007f03841a80cf06002b414009d04001e409a030), (95,0xeac7030b801fc0fa0710268124076030), (97,0xd621c407f83901c20d406783301800a004f026012208003e8138060020), (101,0x3880fe070837819e0cd06002b414009d), (105,0x35898d8ba21c40b883f810007903880f806002c), (106,0x1ac4ba21c40b803f81a80cc06002801320900400180060010), (112,0x3880fd07203841a80cf06682b4140099), (113,0x6b10e203f81c80e106a033c19a0c00568280132090), (114,0xd625d10e205c41fc0c0040018006001f), (115,0xd621c40b802000e206e030013c09a030), (117,0xd621c4067033018009e04c024410007d03c8138060020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb10044c1b74011307c90044c1b3401130d130044c1254011304bb0044c195c01130caf0044c124c01130d110044c1264011300a50044c196c0113095b0044c0b1401130c9b0044c2bbc011309a50044c0b8c01130ce30044c253c011308090044c04940113053f0044c05c4011301a90044c05dc01130c5b0044c02dc011300890079c2a0401e703df0079c196401e703fd0079c075c01e704c10079c1f0401e7033b0079c0c44082d00378253800de09d20037833e800de110200378214800de093e0037859e800de1b620037836e800de1a260037801b803ce18ea00f38499803ce0fb200f383ed803ce0fae00f386dc836fa006f04a7001bc13a4006f067d001bc2204006f0429001bc2404006f049f001bc1284006f0b3d001bc0e94006f04a5001bc0004006f0db1001bc1b74006f0d13001bc1254006f04bb001bc32bc006f0cb1001bc271c006f0909001bc36e4006f0905001bc3164006f0dbf001bc1b4c006f0197001bc066c006f0cdf001bc18cc006f05e3001bc0894006f02df001bc1e3c006f00370079c021c01e70b1702cb4030e09d200c3833e8030e0d5a00c380018030e167a00c385928030e094600c382508030e000200c386d88030e0dba00c383668030e13ea00c384018030e00ee00c382f38030e018600f38113803ce01f600f38164803ce00f600f380798040e00a20103848c8040e13ca010386718040e123a010384b78040e125a00f68079c128c01e702270079c0b2401e7007b0079c106c01e70db10079c1b7401e700770079c13dc01e704a70079c128401e700010079c1b3401e704e90079c03cc0207096f0081c24b4020704250081c1b9c02070a770081c008402070d110081c34dc020704930081c123c020706550081c271c020707d90081c049c020700fd0081c3364020700c90081c2794020705a30081c2474020706c30081c2bac02070389038540326024e00c981ee80326074a00c9826c8032617ce00c98098803260d4a00c981c58032602e600c9830c8032601920796807ec2554162900fb8061803ee000600fb8592803ee0d5a00fb8401803ee0bce00fb86d8803ee0dba00fb8274803ee0cfa00fb859e803ee13ea00fb803b803ee094200fb8000803ee0d9a00fb807d803f600a200fd8073803f613ca00fd8666803f60cb200fd8672803f6123a00fd8549803f6093200fd8496803f6127a00fd8453834da01f704a3007dc106c01f70925007dc0f7401f70db1007dc1b7401f70077007dc13dc01f704a7007dc128401f706cd007dc13a401f700f3007dc25bc01f7092d007dc109401f706e7007dc03d401f70cd5007dc335c01f70cdd007dc332401f70137007dc1eac01f70127007dc062401f70be702d1403d6044e00f584b0803d6058a00f584aa803d6009e00f5849f803d610a600f584a7803d603ca00f58297803d6057200f58153829ba01e702270079c258401e700010079c36c401e706dd0079c195c01e70ce70079c124c01e702c50079c255401e70d110079c012c004100c386d88030e0dba00c382748030e0cfa00c383568030e000600c3859e8030e13ea00c3803b8030e094e00c382528030e094200c383668030e1a2600c3824a8030e018600f38079803d600a200f584f2803d6096600f5848e803d601ea00fb8112803ee01e200fb807c803ee12de00fb8496803ee084a00fb80ee803ee091e00fb835b803ee097200fb853b803ee097a00fb8234803ee0dae00fb8265803ee184a00fb819d81c2a01eb0db1007ac1b7401eb04e9007ac1b3401eb0077007ac014401eb09e5007ac247401eb04b3007ac246401eb02c9007ac129c01eb04a5007ac128401eb0d13007ac125401eb00f5007dc25bc01f7092d007dc109401f701dd007dc29dc01f700f7007dc02c401f700f9007dc123c01f706b7007dc12e401f704bd007dc11a401f706d7007dc132c01f70c25007dc0cec0e1500f983ec803e60fb600f984a081f5a01ef0cf7007bc33ac01ef08a70674403d6059200f58253803d6000200f58078803d619c600f584ba803d605ba00f58165819ba01e702c90079c13a401e7067d0079c2cf401e700f3007ac089401eb00f1007ac03d401ef0cdb007bc338401ef0941066b403d6094e00f58212803d60fd200f58252803d6094600f584aa803d6162a00f585e8803d60e4200f58201803d603e600f584a6803d60d5200f5817f803d604c2098c8079c0b2401e704e90079c19f401e70b3d0079c129c01e700010079c343c01e700f3007ac336c01eb0ce7007ac196c01eb0ce1007ac24b401eb0499007ac250401eb0cc9007ac34ac01eb0a7d007ac02c4095500f38164803ce09d200f3833e803ce167a00f381ee803ce0fd200f3849b803ce094e00f38252803ce094600f38250803ce1b6200f3836e803ce0d9a00f38689803ce092a00f384aa803ce162a00f385e8803ce007600f38194803ce03d600f3853b803ce01e200f38496803ce0e4200f384a6803ce06be00f3817f803ce0d8600f384c6803ce06de00f382e1803ce030e00f380c4803ce031600f380c8803ce014e00f38247803ce0d6e00f3825c803ce097a00f3836b82d4a01e300010078c32bc01e30cb10078c250419bd00c386d88030e0dba00c382748030e0cfa00c383568030e000600c3859e8030e13ea00c3803b8030e094200c380008030e0d9a00c38061803c600a200f18073803c613ca00f18666803c60cb200f18672803c6123a00f1824c803c6125a00f1869b803c6114e0cca8061c2584018707e90061c1284018704e90061c19f401870b3d0061c0e94018704a70061c1294018704a30061c000401870db10061c1b74018706cd0061c344c018704950061c03ac018702c50061c255401870aab0061c030c01e3004f0078c089401e302e90078c253c01e3030d0078c2ee401e3098d0078c253401e3036b0078c0a9401e3081d0078c19cc01e3077d0078c0ae401e3090b0078c29dc01e309990078c0ca401e301f30078c07bc01e3025f0078c029c01e304bb0078c100c0f09) (ReplayFast.packedGroup 4 0x1cc344c00730495001cc1244007304e9001cc19f400730b3d001cc25040073071b001cc12840073001b001cc0f7400730803001cc1fa4007307ff001cc000400730cb3001cc24dc007304a7001cc1294007304a3001cc36c4007306dd001cc1f24007306cd001cc33140073006d001cc253c00730353001cc0c0400730b81001cc26340073094d001cc0dbc0073035f001cc1f9400730183001cc061c00730191001cc2704007307e3001cc19dc00730cbb001cc00e4014b02c10052c291c014b032902ce4022609d20089833e802260d5a0089800180226167a0089825280226094200898000802261b620089836e802261a260089824a8022601860089824f802261202008984408022602be0089801b802260662008980448029612de00a584968029618ea00a583ec80296148600a580178029601c200a5808180296014a00fb8455834da01c302270070c0b1401c300e1007d4040e094e010382528040e09420103866e8040e0e960cc8807dc089c01f704a7007dc128c01f7095b007dc24fc01f70aef007dc269401f701e5007dc1a3401f7094f007dc03cc01f70853007dc07c401f703fd007dc100c0ad500f38297803ce14de00f3811e803ce054e00f3810981592011304a30044c106c011304a70044c10a4011304e90044c19f401130b3d0044c12840113015f0044c0e94011309450044c24dc011304f70044c00040113))
def a16 : List (Nat × Nat) := [(27,0x1ac43880fe072038418009e04c0244100020), (28,0x35887101fe0f807203841a80c004802000fa04e010007c032010), (68,0x1ac43880e406a030013c0910400180060010), (100,0x75638185c010007d03c81c40de04901b80c005e029), (112,0x1c407e83901c20d406782b4132091), (120,0xd621c406002b013c09c04c02000fa079), (121,0x1b60d006782ec15a0a004c824411c08c), (122,0xe203fc1c80e106a033c1980ad04c824410804e), (123,0x25c0c806002b815009e038813c090037), (124,0x6b12e8071013c09c04c02000fa079), (126,0x1c407f83901a80d00678334122084)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f85a88043e19ea010f8017833c2021b03dd0086c1284021b03a50086c24dc021b04a50086c1b34021b04e90086c271c021b07d90086c03e4021b07ff0086c041c021b05010086c042c021b06230086c1f94021b06c50086c2724021b017d049d4042e030a010b80c18042e030e010b80c0830e202130db10084c1b74021304e90084c19f4021309870084c12a4021300890084c0f74021307e90084c1284021303a50084c24dc021304a30084c0004021306cd0084c344c021304950084c12ec02130caf0084c03c402130ce70084c271c021307ff0084c041c021305010084c27dc0213098d0084c0dbc021307e50084c0614021301830084c061c02130181061c4041e02de010780b68041e02e2010780b5830e202070db10081c1b74020704e90081c19f4020709870081c12a4020700890081c01dc020704a30081c0004020706cd0081c036c020700ad0081c03e4020700fb0081c196c02070cd50081c1264020700ed0081c2ffc020701370081c3444020709350081c049c08c900ad86d8802b60dba00ad803b802b6000200ad8366802b609d200ad8689802b6091e00ad80568040e09260103832c8040e09320d10807dc129c01f704a3007dc2aac01f70425007dc258401f707e9007dc129401f7006d007dc253c01f70301007dc2e0401f7004f007dc263401f7094d007dc0bb401f702e7007dc0bac01f70263007dc2f3c01f704dd007dc138401f70845007dc073401f7020304274036e000200db86d88036e0dba00db83668036e09d200db832b8036e19ce00db86728036e092600db84aa8036e01da00db809b8036e1a2200db82328036e024e00db80918036e1b6a0cac801cc36c4007306dd001cc13a40073067d001cc261c007304a9001cc022400730077001cc25840073032b001cc129c007304a3001cc0004007306cd001cc344c00730495001cc124400730339001cc2d940073048f001cc12ec00730493001cc344400730499001cc196c00730039006dc206401b700ad006dc196401b70721006dc253401b7035f006dc0bfc01b70bb9006dc1b0c01b7094f006dc313c01b70b5b032e402b601da00ad85ff802b6026e00ad8232802b6024e0b1e8044c01dc011306cd0044c13a4011300510044c03a417690039824c800e612c200398253800e609460039832d800e600da003984a7800e61702003984a6800e606be00398361800e6189e0039832e800e60582003980588013a000704a50001c1284000706ad0001c000400070d130001c1254000704910001c1b2c000707d10001c13a40007067d0001c36c4000706dd0001c000c00730b25001cc2cf400730089001cc1f74007306af001cc32fc007307ff001cc00e4015b049f0056c006c015b04b50056c2614015b0cc70056c00bc015b00ad006dc04fc01b70109006dc22b401b70707006dc2e1401b7066d006dc2c7c01b7019d006dc06a413d500ad8044802b6197e00ad8252802b60d5a00ad8689802b6092a00ad8248802b60d9600ad83e8802b60d5e00ad86d8802b60dba00ad8001802b6164a00ad801c802b6003600ad825a802b6130a00ad8663802b6005e00ad8274802b60cfa00ad859e802b6094200ad824f802b602be00ad8000802b60fba00ad83ff802b601a600ad8440802b6196600ad81d2802b6128a00ad849b802b6094600ad8662802b6015a00db816d8036e18ee00db86608036e028200db83b28036e139200db82d18036e018600db80b88036e035200db862d8036e1b6600db81ef8036e070a00db81e681302018704a10061c0e94018705d50061c27ec0da900ad8356802b6011200ad8662802b612b600ad865f802b6094a00ad8689802b6092a00ad8248802b60d9600ad83e8802b60d5e00ad86d8802b60dba00ad8001802b6164a00ad801c802b6003600ad825a802b6130a00ad8663802b6005e00ad8251802b6083600ad8000802b60fba00ad83ff802b609d200ad833e802b6167a00ad8069802b6110200ad824f802b6196600ad8250802b6074a00ad83e4802b6197a00ad806a802b6016e00ad8104802b6197600ad8160802b600b200ad8660802b6163e00ad8640802b612a600ad8641802b6024e00ad834c802b6130600ad81b4802b6065e00ad8194802b6147200ad80b8824aa00b30937002cc129400b304a3002cc128400b30141002cc1d9400b309c9026b4006e09d2001b833e8006e093e001b83ff8006e0942001b859e8006e074a001b82528006e0036005986dc80166120a0059862c801660da6005980cb8016603360059823a801660f1e0059839d80166073e0a3e801cc022400730cbf001cc34d4007306af001cc1f74007304a1001cc13a40073067d001cc1ab400730003001cc2cf4007303a5001cc2c9400730001001cc344c00730495001cc1244007306cb001cc1f4400730db1001cc1b74007306cd001cc27d400730077001cc0f7400730039002cc12d400b30985002cc331c00b300ad002cc014400b30bb5002cc279400b3091d002cc029400b30b1f002cc049c00b305d3002cc04ac00b306c3002cc240c00b30163002cc01640187061d0061c036c1b4900ad84b0802b6000200ad8659802b6094e00ad8251802b6198a00ad80568030e0e4200c384a68030e177200c385e78030e129e00c381678030e03fa08448056c129c015b04a30056c3314015b0aab0056c1294015b09850056c331c015b002f0056c13a4015b067d0056c2cf4015b03dd0056c2584015b07ff0056c1284015b0db10056c1b74015b0cbd0056c02b4018701370061c0414018702ed0061c1d34018707ab0061c1b440187004f0061c06440187064d0061c11dc0e7100398274800e60cfa0039859e800e607ba003986d8800e60dba0039803b800e6197e003983ff800e60fba00398250800e6000200398366800e61a260039800d800e6007200c380288030e13ca00c3848e8030e014a00c3858f8030e024e00c383a98030e0d8605d28052c1294014b04a10052c36c4014b06dd0052c1b34014b04e90052c347417f1) (ReplayFast.packedGroup 3 0x8b82748022e0cfa008b84c38022e0952008b80448022e07ba008b803b8022e12c2008b84018022e0fd2008b849b8022e09ee008b82538022e094a008b82518022e0942008b83668022e1a26008b824a8022e0206008b80848022e084a008b80868022e091e008b82498022e1a22008b824c8022e0cb6008b84aa8022e0e42008b815f8022e132a008b84a68022e06be008b817f8022e1772008b85e78022e0d86008b84c68022e129e008b815d8022e189e008b81b78022e04c6008b81fb8022e0cba008b83f28022e147a008b83998022e0306008b80c48022e031a008b80c88022e108a008b825c8022e04a2008b81018022e024e008b85c88022e16a6008b84278022e0116010f86368043e15f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10384aa8040e057e010384ca8040e0652010380818042602de010980b880426032201098392804260e0601098494804260e9e010981e0819da020703dd0081c0e94020700010081c36c4020706dd0081c1b34020704e90081c1404020706c30081c27dc02070c4f0081c263402070ce30081c0c3402070b5b04a74022e0072008b86d88022e0dba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10382548040e01120103803b8040e12c2010383f48040e094e010382528040e0946010382508040e0002010386578040e19be010386738040e01b6010383ff8040e005e) (ReplayFast.packedGroup 0 0x10380458040e130a0103801c8040e1b620103836e8040e09d20103833e8040e130e))))))
def a17 : List (Nat × Nat) := [(1,0xd621c4072035018009e0400180060010), (13,0x1ac43880fe07c03901c2080038808003e019), (28,0x6b10e203fc1c80e106a030013c08003e80c0042011), (44,0x1ac438817004001fc0f207102680c005e01a), (68,0xd621c407202000fa079038813c060011), (69,0x6b10e203fc1c80e106a030013c09804001f4060011), (82,0xd621c4097030013c090032013c06002f), (86,0xd625d10e2033018008003e81e4060011), (97,0x35887102f00fd072037019a08003c81d80e206a), (109,0xd6217007f83901980c005b82b010007d03c8138060011), (125,0x3880ff07203841a80cf06602b413a04e), (129,0x6b10e203fc1c80e106a030015809e04001f4060011), (131,0xba05540e205e41c209d01f00e0060011), (133,0xba05540e205f41c209d01f00e0060011), (134,0x35897403880e104f026010007d03c81c4060011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd110061c1e440187079d0061c2124018704d30061c2f2c018708530061c1bf4018701770061c063c018707830061c003c01870d050061c00e401870cff0061c356c018702710061c101401870a9d0061c157c01870aa50061c26ec018704190061c08bc1705009982d78026606660099857480266067e059a801cc19f40073049d001cc04dc00730791001cc0ebc00730713001cc1af400730a8b001cc0584101d000f83c88003e07ba000f81b68003e1206000f837a8003e1132080e8001c1ab4000700010001c13a40007067d0001c36c4000706dd0001c1f24000706cd0001c344c000704950001c1284000704a30001c1294000704a70001c24dc000700030007c261c001f04a90007c00e4001f049f0007c2404001f09270007c057c001f01030007c2614001f01090007c123c001f04bb0007c034c001f04930007c03b4001f0d110007c1264001f06590007c038c001f03390007c03a4001f074b0007c0504001f00110007c12e4001f0d210007c33cc001f04010007c003c0133016f004cc06a401330175004cc171401330c2b004cc02640187061f03444003e05b6000f82508003e09d2000f833e8003e093e000f80af8003e074a000f82518003e0dba000f83668003e18b2000f82ea8003e13f6000f80618003e0222000f80ca8003e0ede000f81b18003e001e011381188044e1636011385918197201d304950074c12ec01d3048f0074c2c7c01d304bd0074c31dc01d3065b0074c04fc01d300e903de40046094200118274800460cfa0011824f8004602be0011836e800460282001180088044e0222011380b88044e0352011380ba8044e139605c48088c1284022304e90088c19f40223049f0088c057c022303a50088c1294022306dd0088c3164022305d50088c067c17c900e382748038e0d9a00e383e48038e1b6200e3836e8038e0cfa00e384c38038e095200e3824f8038e01da00e382478038e092600e386888038e093200e3832c8038e000200e386898038e092a00e3825d8038e065600e382518038e094200e38071804460cb60111809f8044601d20111848c804460f7a011182d0804460cba0111825c8044606c20111816980446038207468084c0cac021304a50084c1284021306cd0084c271c021307d90084c2904021307d70084c042402230c1f0088c05bc022301710088c316c02230b190088c2a040e8101098195804261482010984e380426094a01098250804260332010980cd804261726010985b98042615020109836982d3202070db10081c261c020709270081c2404020704e90081c19f40207049f0081c1284020704a90081c0e940207032b0081c1294020700010081c1b74020707c90081c1b3402070d130081c1254020704910081c022c0207048f0081c12ec020700d30081c124c02070d110081c1264020700ed0081c196402070c470081c2064020701030084c196c0213013f0084c03a4021307bd0084c2cfc021307cb0084c2c7c02130db30084c067c1659010381958040e1b62010384c38040e124e010380008040e1a260103824a8040e0dba010380458040e0976010382478040e0926010386888040e0932010382748040e0d9a010383e48040e0cfa010382548040e093e010384808040e01a6010380768040e0cb2010386238040e0a4e010382488040e1032010381798040e05b6010382538040e094a010382518040e0942010384ad8040e18ee0103815f8040e1b52010383348040e0e960103825c8040e080201038081804260e2e0109840f804260f3e0109832e80426147a0109814f804260f82010982b38042603a20109814c82d3a02070db10081c261c020709270081c0b6c020704e90081c19f4020704a90081c12840207049f0081c057c020709370081c1294020704a30081c344c020704950081c1244020706cb0081c1f44020706dd0081c006c020704b50081c33d40207002f0081c3254020707650061403b601da0103834b8040e17ba0103809983002011708750045c1f640117001b03ed400e609d20039833e800e60d5a00398001800e6130e00398254800e6065600398253800e60946003986d8800e60dba003983f4800e613ea00398401800e612c2003982f3800e6011200398045800e6083600398081800e61b420039801c80426091e01098056804260926010986888042609320109832d8042612aa0109839080426057e0109850a80426129a010985dc80426179e010984a78042618ce0109811a829fa0073008b001cc2614007300390084c36c4021306dd0084c13a40213067d0084c261c021304a90084c0224021303dd0084c1284021303a50084c1294021300010084c1b3402130d0f0084c125c021309c70084c1f64021307d70084c1ffc0213002f0084c043c021305010084c1b0c0213074d0084c042402230bdb0088c196c022306490088c126402230d110088c04440227064d0089c1ce4022701650089c207408ed011182528044609d201118366804460942011181ee804460a0201118361804460e9a01118253804460946011181a9804460cca0111864c804460b9e0111837f804460d46011180c4804460736011180938309a02130db10084c1b74021304a10084c13a40213067d0084c261c021304a90084c0e94021304a50084c00e4021309c70084c1f640213008b0084c2614021307d70084c1ffc0213010f0084c128c021306cd0084c0f74021305010084c27dc021308030084c179c021301030084c36840213041b0084c0224021300770084c2584021307e90084c0cac021304a70084c2554021301090088c1c84022302bf0088c28540223098d0088c25340223030d0088c2f3c0223094f0088c319c02230235053f4043e005e010f80b78043e02e2010f80c88043e16e6010f83928043e1632010f83a78043e169a010f84df8043e078206768084c0f74021303a50084c36c4021306dd0084c1b34021304e90084c1404021306c30084c27dc02130c4f0084c2f6c0213098d0084c32d40213030d0084c2d6c129d) (ReplayFast.packedGroup 3 0x2890081c080c0207022f028c4038e06ee00e3868a8038e142e00e386868038e06ea00e380008038e1b6200e3836e8038e0d9a00e382748038e1a1e00e384798038e00a200e385e58038e0ed600e386078038e1a2200e383c98038e01ba00e384298038e092600e3832b8038e15ba00e380ec8038e049e00e383278038e0a5e00e3832a8038e064600e380938038e119e00e382d18038e0ca200e383618038e186200e3802a8038e1a1200e38054829aa018707db0061c0eac01870d150061c0b140187095b0061c3434018703770061c0dd4018700010061c13a40187067d0061c36c4018706dd0061c1b34018703390061c299c01870a5f0061c3734018706570061c285c0187049d0061c124c0187))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x95b0081c0b1402070dc70081c1f8c0207067d0081c1274020702250081c0ddc02070a170081c0eac020700010081c1b74020706cd0081c195c02070ce30081c124c0207046f0081c142402070d110081c3394020708530081c003c020700390081c341402070cff0081c356c020702710081c2a740207055f0081c2a94020709bb0081c07d40207) (ReplayFast.packedGroup 0 0x81c13a402070db10081c1f240207036d0081c34540207))))
def a18 : List (Nat × Nat) := [(1,0x6b10e203901a80c004f02000c0030), (7,0x358997c38a17c0bc02000fa079038813406e019), (8,0xd621c407f03c01c80e104001e407c030017808003e011), (28,0x756381997c38a17c0bc03f01000790388134076038), (69,0x35897403880fe07c03901c209e04c0240100071), (76,0x71425c11e05f02f01760b7037017807c030017807c02c00e), (97,0x1ac4ba01c507f83901c20d4060027813009104001e4060021), (113,0xd621c50b803fc1c80d4068030014009d04882000fa079018008003e019), (116,0x34498d8ba21c40b803f41c80cd04001fc0f207101800b8058011), (118,0x1d58e0617004001fc0f20720388134060011), (129,0x1ac438a17c0bc03fc1c80e106a030015809d04882000f2019), (132,0x35897403880e104f027010007f03c81c407c011), (135,0x35895502f208003e80f8076037010007c03a011), (136,0xd621c40bc03f81e00e407082000f203e01800bc04000e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x123800781e0a023f0db1008fc1b74023f0375008fc0ddc023f0d0d008fc123c023f0493008fc3444023f06cd008fc13a4023f0791008fc134c023f00c3008fc063c023f0177008fc3454023f079d008fc2734023f0849008fc0004023f0d13008fc1254023f04bb008fc0db4023f095b008fc19f4023f0853008fc0894023f0dc7008fc0764023f085b008fc2b74023f049d008fc3714023f052f008fc12e4023f0323008fc049c023f03a9008fc1eb4023f0113008fc1adc023f0d0b008fc30c4097d00e380008038e1a2600e3824a8038e097600e382158038e1a2a00e381bb8038e091e00e382498038e1a2200e383ce8038e139a00e383668038e1b6200e3836e8038e09d200e386868038e0f2200e382698038e0fde00e381b68038e06ea00e3833e8038e0f9200e382488038e067200e385338038e1b9a00e3838c8038e093a00e383f18038e075600e383c18038e001e00e3801c8038e09f200e386618038e1ba200e386ad8038e04e200e382028038e186200e384f78038e119600e383d38038e0ada00e386348038e06d600e383268038e040607f88061c2a9c0187091903c1401c61a2a007184ad801c61a1a00718000801c61a1e007183ee801c60fb2007183ed801c6018600718071801c60fae007180388047e0292011f80a38047e0296011f80bb8047e031e011f806e8047e0202011f832b8047e0232011f818c8047e159e011f81a58047e15fa011f808e8047e0fde011f84258379a023b07d9008ec3454023b0955008ec3434023b0375008ec3444023b0651008ec2ccc023b0aab008ec193c023b0d09008ec005c023b07fd05684046606da011981bb8046606ea01198274804660cfa011986d8804660dba011983e480466093a011983f18046607ba011981da8046602060119808b804660f060119809b81eaa022f0d15008bc36c4022f06dd008bc1b34022f04e9008bc3444022f0651008bc3424022f0271008bc1014022f08a9008bc2534022f035f008bc0bfc022f07e5008bc0dbc1319010381ee8040e0702010381d58040e0dfe0103844b8040e0c46010384e4824ea0203036d0080c345402030d0d0080c0ddc020303750080c13a40203067d0080c36c4020306dd0080c1f24020304930080c3444020307ef0080c37bc02030acf0080c1274020307e30080c0f74020307830080c04dc0f5500dd83ed803760fb200dd84e3803761a1a00dd81ba8037614aa00dd83c68037614b200dd83c7803760f0e00dd84d38037613aa08828038c1f6400e307db0038c030c00e300e30038c345400e302c50038c343400e303770038c0dd400e300010038c13a400e3067d0038c36c400e306dd0038c1b3400e30d0f0038c23cc00e304b30038c134c00e30aa70038c246400e307830038c344400e304930038c195c00e30071006ec05c401bb00d9006ec194401bb00f7006ec168401bb05a3006ec1e4c01bb00dd0080c2ad40203034b0080c2b3c02030ab10080c12740203064f0080c04ac020300a90080c12bc02030d090080c1014115100d980b88036602da00d983ed803660fb200d984e3803661a1a00d981ba8036614aa00d983c68036614b200d983c7803660f0e00d984d38036613aa08828038c000400e303750038c343400e30db10038c1b7400e306cd0038c13a400e308f30038c134c00e309190038c0ddc00e30aa70038c1e0c00e30d110038c124c00e306570038c12cc00e307db0038c1f6400e300c30038c038c00e307d70038c0e0400e303ab0038c345400e309550038c256c00e3067d0038c036400e306510038c03dc00e305a30038c283400e301010038c168400e3049d0038c1e4c00e303190038c2b3c00e30b330038c2aac00e30b610038c0d2c00e3064f0038c342400e3036f0038c0c1400e3002f0038c357400e300710257404061b620101836e804060d9a010181ee804060f4e01018095804060c9a0101833b80406095e0101837f8040617020d08807bc0d8401ef0127007bc047401ef0655007bc1dbc01ef024f007bc10640cc100d980008036606ea00d98686803661b6200d9836e803660d9a00d982748036611e600d9826980366123200d981bb80366154e00d983c1803661a2200d98249803660cae00d983ec803660fb600d980618036601c600d983eb80366075600d9868a8036612aa00d981b88036612b600d9833e8036609fe00d98484803661c1e00d9806c803de093a00f7818c803de159e00f7852b803de188600f781a5803de06d600f78327803de0c7e00f7800b803de0f0e00f783b4803de0eee00f781278306201b306cd006cc36c401b306dd006cc13a401b30d0d006cc0dd401b308f3006cc134c01b307db006cc1f5c01b30381006cc0db401b30d15006cc0f7401b303b5006cc1f3401b3076b006cc140401b30903006cc037401b300d9007bc1b0c01ef0de5007bc19dc01ef0101007bc275401ef017b007bc185409a900e381d58038e1a2a00e381628038e06da00e384aa8038e12b600e381bb8038e06ea00e382748038e0cfa00e386d88038e0dba00e383e48038e0d9a00e381128038e1b8e00e3850b8038e093a00e38071803de02a200f780bb803de031e00f783f1803de020600f780ec803de049e00f786e2803de06a600f7807b8045e02260117808b804660f22011983ce804660cba011983c180466101e011982598046610a6011982378046605120119844c80466057a0119860580466055204ae808bc36c4022f06dd008bc1b34022f04e9008bc3444022f0d09008bc124c022f0651008bc09c4022f0655008bc0c04022f0b81008bc2634022f0127008bc2534022f036f008bc1e5c022f035f008bc0d54022f06c3008bc19bc022f035902a84044e09d20113833e8044e093a011381ee8044e06da011381d78044e0c46011384e48044e141a011383cb8044e0cca011381aa8044e02fa011383378044e06b20b12807bc0ddc01ef0d15007bc285c01ef024f007bc2b7401ef0d0d007bc13fc01ef00f70089c1424022708670089c214c1615) (ReplayFast.packedGroup 3 0x11f82748047e0f22011f82698047e0186011f80c78047e02ee011f80ac8047e0296011f84258047e0fde011f868a8047e1a26011f824a8047e0922011f80718047e023e0125869a80496197e0125838c8049600ba012583c38049602460125827c804961ba201258067804960632012585678049606960dd68067c0eac019f06cd0067c1b74019f04e90067c134c019f08490067c0db4019f067d0067c1f24019f049d0067c1f8c019f07a70067c13cc019f07830067c19dc019f08d30067c033c024b03d7006f4048e1096012383f78048e0f3a012381b68048e1a2a012386868048e06ee012381ba8048e09d20123833e8048e0dba012383e48048e11ae012381a58048e159e0123824e8048e0fc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf8688802be0f3a00af84e6802be109600af83f7802be1a1a00af8689802be092a00af8248802be024a00af8598802be19ea00af846b802be1bea00af8057804a615620ca28092c124c024b0d110092c36c4024b01230092c04041a45011f86d88047e0dba011f81ba8047e06ee011f86868047e00e2011f82478047e0926011f86888047e0d9a) (ReplayFast.packedGroup 0 0xaf8533802be1a2a00af81bb802be0926))))
def a19 : List (Nat × Nat) := [(56,0xd625d00e283fc1c80e106a030013c09804001e4060010), (87,0x1ac4bf21c50be05e023c0ff07203841a80c0056827013009104001e406e01f), (97,0x1ac4cbe17006282000f2071037013c08a030), (103,0x1ac4cbe17c0bc05381f80f0072031410007903401900bc054027811403200e), (108,0xd625d00e285e413c09c04c01e406e020), (110,0x1ac4ba01c508f046013c09c04c01e406e020), (113,0x6b12e887142f817807f83901c20d4060027813a09804001e4042010), (123,0x1d58e065f807202dc15a09103c81c40d2064), (128,0x6b12fc87142f817808f03fc1c80e106a0300100079010007c03a019), (129,0x6b10be05e023808003e81e40e203b010007c03a019), (137,0x1ac42f817807f83f01c20d706802801000790388114076038), (139,0x1ac4cbc1c50be03fc1c80d406002b410007d03a00f0074036), (140,0xd621c50be05e02380ff07e03901a80c005682000f2036010007c03a019), (142,0x1ac4cbc5d00e2847823810007f83f41c80de06a030013c09801f00d804001d), (143,0xd621c507f83901c20d4060027813a09804001e4060010), (145,0xd6265f2aa07142f817808f03fc1e00e4070835010007901b808003e019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf83f7802be109600af8424802be09a600af8061802be029600af80ac802be02ee00af80c7802be015e012f869a804be197e012f802e804be0f0e012f8080804be198e012f8060804be093a012f818c804be159e012f8705804be069607148060c1b3401830db10060c1b74018304e90060c3434018307910060c134c018304b30060c0dd4018303770060c212401830d150060c0f74018303b50060c04b40183012b0060c330c01830cbd0060c1e0c018307210060c2534018304af0060c0d7c018307e50060c05ec018303db0060c203c018300c1006f404061a2a010181bb804060f3a010184e68040612b601018111804061a9a01018550804060cea07e68057c2734015f048f0057c0dc4015f04950057c089c015f0aa90057c24fc015f08530057c2b74015f049d0057c0794015f024f0057c12f4015f052f0057c12e4015f03230057c29bc015f01270057c0ea4015f0b910057c1eb4015f03250057c1e9c015f03d90057c014c015f06b70057c130c0bf9005b80388016e1a2a005b86868016e06ee005b81ba8016e0002005b82748016e0cfa005b86d88016e0dba005b83668016e1a1e005b84e38016e0fba005b81628016e044e005b85548016e1366005b824e8016e00b600af80bb802be02e600af8479802be179600af8028802be1a2200af8607802be092600af8429802be0cae00af856e802be03ca00af8127802be0c9e00af8297802be0caa00af8191802be14de00af8093802be075200af82a0802be0b6e00af8192802be00a600af81c48138a00b704e9002dc19f400b70d15002dc2aa400b7049d002dc0f7400b70227002dc0b1400b709c7002dc255400b70d0d002dc0ddc00b70001002dc36c400b706dd002dc1b3400b70d13002dc016c015f07d70057c0ed4015f00af0080c124c02030d110080c1264020307910080c1e740203084b0080c2f2c020304d30080c214c0203083d0080c05440203018f0080c04ac0203012d0080c196402030d0b0080c2fcc020304bf0080c287c020301010097c2b740979012d81ba804b606ee012d81ee804b60256012d83c1804b60b9e012d8311804b6101e012d8412804b602c20af48095c04dc0f55011f84aa8047e0002011f86d88047e0dba011f83668047e09d2011f80938047e1b6a0cac8080c0f740203036d0080c000402030db10080c1b74020306cd0080c13a402030d130080c1254020303a50080c287c020305010080c240c02030ca90080c1b0c020307e50080c2b5c020304d50080c05ec0203064b0080c049c127500af8274802be0cfa00af868a802be155200af824e802be06ee00af8162802be044e00af84d9802be12aa00af84ad802be06ea00af832b802be03ca00af8127802be0caa00af8093802be075200af8506802be0f4e00af83cb802be0c9a00af81aa802be086a00af8337802be0a7a00af831c802be117e00af852d802be10a600af815e802be051e00af84a6802be0e4200af8120802be0bde083e802dc0f7400b70377002dc345400b702c5002dc089c00b709b3002dc0db400b70d0d002dc0dd400b70001002dc36c400b706dd002dc1b3400b704e9002dc344c00b70495002dc02a400b70657002dc124c00b70d11002dc1e4400b7079d002dc212c00b70849002dc2f2c00b704d3002dc214c00b70d4f002dc063c00b70cff002dc188c00b709c9002dc240c00b706d5002dc12fc00b708c5002dc0c8c00b701c5002dc293c00b7064b002dc016c0f5900a981fd802a6044e00a9868a802a6058a00a981bb802a615ba00a98550802a6085600a98446802a6144200a985db8353200e30d0d0038c0ddc00e303750038c36c400e306dd0038c1b3400e304e90038c344c00e304950038c124400e300710054c123c015304930054c3444015307910054c134c015300c30054c052c015301770054c063c0153011f0054c02a4015f0cbf0057c1c64015f0cc70057c2064020100a986d8802a60dba00a981ba802a606ee00a98686802a6091e00a98249802a61a2200a98366802a609d200a983c8802a609a600a98061802a6031e00a980bb802a602a200a98425802a6000200a98689802a6092a00a9825d802a61a2a00a98248802a6015e00a9825f802a61ba200a98054804ae0e2e012b8679804ae024a012b818c804ae159e012981a5837da024b036d0092c13a4024b067d0092c1b74024b07c90092c1274024b07e30092c0f74024b07830092c04dc0f5500a98689802a6097e00a98533802a61b6200a9836e802a606ea00a981bb802a61a1a00a98249802a61a2200a98366802a609d200a983c8802a609a600a98061802a6031e00a980bb802a602b200a980a8802a6029600a9868a802a60f3a00a984e6802a6096600a98425802a60fde00a9833e802a6092a00a98248802a60f0e00a98092802a6166200a9867a802a6134e00a9838a802a61bea00a98567802a6156200a9824e802a6097a00a981ee802a6076a00a98054804a61a1601298202804a6160201298454804a60b5a012984a6804a6095e01298197804a605fe012983d2804a60ff20129819e816a2024b04930092c3444024b07ef0092c3434024b07870092c212c024b07910092c3454024b03770092c0dd4024b0db10092c0404024b0d230092c269c024b00cf0092c0c64024b0acf0092c2aac024b034b0092c31141a1500af868a802be092600af8688802be0f3a00af8429802be14ce00af86d8802be0dba00af81ba802be06ee00af8686802be0d9a00af8274802be0f2200af8269802be018600af80c7802be02ee00af80a8802be029600af80a4802be139a00af8425802be1a2600af824a802be092200af827f802be015e01258690804960e2e0125867980496001e0125818c80496159e012581a580496122e0125825e80496188601258125804961a1601258536804960fce012586668049616160125839f804960f62012580e4812b2001f036d0007c0ddc001f03750007c13a4001f067d0007c1b74001f07c90007c1274001f07e30007c003c0f05) (ReplayFast.packedGroup 3 0xd0d002fc36c400bf06dd002fc1b3400bf04e9002fc13fc00bf0909002fc383c00bf0c43002fc209c00bf064f002fc0dac00bf02f7002fc005c00bf076f002fc017c012b07a1004ac0254165100af8688802be0fb600af83ec802be069600af8686802be030a00af80c3802be00e200af8328802be04e200af8593802be1a1200af8327802be0c5e00af800b8311200e301870038c060c00e307db0038c343400e303750038c0e8c1585005b868a8016e12aa005b86868016e06ee005b81ba8016e0002005b82748016e0cfa005b86d88016e0dba005b83668016e0d96005b83648016e1a26005b824a8016e0922005b80388016e00b600af8247802be097600af8249802be1a2200af83c8802be0f3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f8366800be1a1e002f8479800be106e002f8269800be15b2002f85a1800be015e002f802f800be0ca2002f8138800be16c2002f8593800be1a12002f81b7800be0c9e002f8017801160e4e0045800b80116188a0045802280256010200958243830a200bf0d11002fc1f6c00bf07d9002fc345400bf0989002fc0d2c00bf031b002fc255400bf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f818d800be1c0a002f824e800be076a002f83ed800be0fb2002f84e3800be1a2a002f84c4800be0696002f84aa800be12b6002f8686800be06ea002f86d8800be0dba) (ReplayFast.packedGroup 0 0xbe1a22002f8274800be0cfa))))))
def a20 : List (Nat × Nat) := [(7,0x1ac4cbe1c50be05e01f80f004001e406e019), (23,0x6b132f174038a17007f83e41c80e106a030013c09804000c004001d), (45,0x35887141fe0e4070835018009e04001e4060010), (47,0x3589978ba01c507f83e41c80e106a030013c09803200dc06001d), (56,0xd625d00e285f413c09804200f806e020), (84,0x38a0f007703901c20d40568274132091), (87,0xd6265e2e807142fa10007f83901bc0d406002fc13c09804201f404001d), (96,0xd6265f0e285f02f014e07f83901800ad04802000fa07902f007402000e), (128,0x65f0e283b81c80e106a02b413a099), (143,0x1ac4cbe0ff072033c1800b705601e40d2064), (146,0x358997c2f817807e03c018a08003c811403a019), (148,0x35897e438a12e08003fc1c80d406002fc16e09e03200c003c004), (149,0x5f010007d03a01c409a01d), (150,0xcbe1c50be05e010007d03c81c407601d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3770090c1b34024304e90090c1e4c024300170090c16840243064f0090c0d8402430b9d0090c254c02430ae70090c092c024306550090c354402430121009dc2744027702fb03b74010e14be004383ed8010e09d20043833e8010e093e004386868010e06ea004384848010e07460043805e8010e0086013b80cd804ee13ae0c16805ec1f6c017b03a3005ec3434017b07d9005ec2bfc017b0a5f005ec0dd4017b0ac3005ec2ad4017b0197005ec27b4107900bb8688802ee092600bb8247802ee14be00bb83ed802ee0fb200bb8686802ee06ee00bb81ba802ee1a1e00bb809d802ee029600bb80d3802ee15fa00bb855a802ee107a00bb805e802ee01760c14809dc344402770493009dc123c02770a5f009dc1f5c027707db009dc1f6402770001009dc195c02770d0d009dc36c4027706dd009dc04fc02770d15009dc0dd4027706cd009dc13a402770d0f009dc23cc02770c0f009dc214c02770135009dc1944027700f7009dc168402770793009b404e61a220139868a804e6058a013981bb804e60696013986bd804e61562064e809bc0eac026f0d0d009bc0dd4026f0ab5009bc05c4026f019b009bc2834182901358688804d6092601358247804d60fb6013583ec804d61a2a01358686804d609fe01358484804d6016601358466804d61c1e013580af804d61b0201358327804d6067a013584a9804d604960484802ac345400ab02c5002ac343400ab0db1002ac1b7400ab04e9002ac19f400ab049f002ac04fc00ab095b002ac0ddc00ab0375002ac089400ab0055009ac3444026b0499009ac1e74026b07ef009ac2124026b0135009bc12a4026f0ad5009bc182c026f0ddb009bc0b74026f0137032c404d600aa01358688804d60fde013583ce804d60f2201358112804d61a1a013586d8804d60dba01358274804d60cfa0135824f804d6027e0135868a804d606ee013581ba804d6000201358689804d606da01358061804d6034e0135860a804d6026a01398657804e60fb20139856e804e600b601398247804e61ad204be809ac13a4026b067d009ac127c026b0d11009ac1fbc026b0791009ac3434026b0c15009ac0d2c026b036d009ac1e74026b0225009ac3454026b02c5009ac256c026b0377009ac0004026b0e1b009ac3044026b00b3009ac342c026b0133009ac2b74026b005b0681404ce1a2a01338682804ce16be0ca8802ac089400ab0377002ac345400ab0a17002ac0b1400ab0d0d002ac36c400ab06dd002ac13a400ab067d002ac127c00ab013f002ac256c00ab0001002ac1f2400ab06cd002ac1b2c00ab06c9002ac343c00ab0493002ac123c00ab0657002ac271c00ab07d9002ac1f6c00ab0a67002ac2b7400ab024f002ac2bfc00ab064f002ac195400ab00b5002ac005c00ab08cf002ac194400ab0133002ac12a400ab0ad5002ac264400ab060b002ac0b3400ab02dd002ac0154026b014b009ac069c026b05ab009ac308c026b032f03714015605fa0055820e80156074e0055868680156002e0055805a8015614ce0055809f801561a2a005581bb8015606ea0055847980156106e0055856c8015615b6005585a18015610ce00558430801560dc60055819180156053a0055819280156065e005582a9801560ed2005583dc801560b56005581b48015600a60055802a804d60732013581c1804d6030e013583a181312026704e90099c19f40267049f0099c02d402670d0d0099c36c4026706dd0099c04fc026706cd0099c343c0267036d0099c016c0267031f0099c26b402670c0f0099c054415d5005b80ec8016e1a2a005b84ad8016e1b8a005b81128016e06ee005b850b8016e049e005b81628016e1b62005b84298016e160e005b82978016e0aea005b81718016e0cd2005b85bf8016e111a005b82208016e0886005b84718016e081a005b82048202a008b0d150022c3434008b03770022c13a4008b067d0022c36c4008b06dd0022c344c008b04950022c1244008b005b0022c12a4008b031b0022c2624008b034b0022c0114026702d50099c2f340267003d0099c1274026701310099c34a402670d350099c32fc02670cc70099c1e440267079d0099c1fbc0267084b0099c2f2c026709a70099c1e1c02670e0b0099c052c0e290131868a804c606ee01318162804c6044e0a3a8022c3454008b04e90022c19f4008b005b0022c12a4008b09890022c0d2c008b031b0022c256c008b03770022c36c4008b06dd0022c01140263048f0098c124c02630d110098c1e440263079d0098c37e402630a270098c1274026303390098c2f2c026301490098c051c0263014b0098c0544026301530098c04bc026302250098c34d41bad012f8249804be1a22012f8425804be0fde012f83c8804be0696012f8686804be0d9a012f8274804be1a26012f8097804c6097e01318094804c604e201318593804c61bea01318676804c6097a01318691830a2025f06cd0097c36c4025f06dd0097c13a4025f0d0d0097c124c025f0d110097c1e44025f04d30097c212c025f07ef0097c1e74025f034b0097c3454025f03750097c344c025f04950097c1244025f04ff0097c0254025f0df50097c3484025f07170097c207c025f09170097c0e8c025f04bd0097c310c025f0cf90097c0e44025f06930097c203c025f09a9039a4025619e6009586918235a008b0d150022c13a4008b067d0022c016c008b04a90022c2624008b034b0022c0c6c008b0d0d0022c36c4008b06dd0022c1f74008b02c50022c3724008b07d70022c3814008b049d0022c00bc008b07910022c1e74008b07ef0022c212c008b0bcb0022c052c1c21002f8274800be0cfa002f818d800be0fae002f8702800be093a002f868a800be12b6002f86ff800be0fb6002f83ec800be1312002f81a5800be1a1a002f81ba800be1a1e002f8688800be005e004580a480116028e004580a5801161be600458022802560ca2009581d182b0a008b0d110022c0d2c008b02710022c2c9c008b0d090022c193c008b062f0022c005c1889) (ReplayFast.packedGroup 4 0x5e00aa0017868a8005e058a001786868005e1b620017836e8005e09d20017833e8005e093e0017809f8005e06ea001780008005e1a1e001786888005e0926001782478005e0cae001783ec8005e0fb6001783eb8005e14be0017857f8005e02720017805d8005e0952001780408005e0292001780a58005e15fa0017855a8005e017a0017841e8005e002e012183288048606fe01218327804860a06012185738048604da0d088040c343c01030d0d0040c3444010304930040c123c010307d90040c2bfc01030a5f0040c271c010300010040c195c01030db10040c1b74010304e90040c19f40103049f0040c04fc01030d150040c0ddc010303750040c23cc010301210040c0c7c010301d50040c0f9c01030afd0040c269c010307b10040c02040277019b009dc193c027705b3009dc1e2c0b6101218274804861b620121836e804861a1a012181ba8048611e601218259804861a1e0121868880486092601218247804860fb20121857f8048614be012183ed8048600020121832b804860cfa0121824f80486027e0121868a804860d9a01218021804860ca201218090804ee156a013b8040804ee0336013b82d9804ee0b62013b83c5804ee0c9e013b84a9804ee15ce013b8125804ee04da013b86a8804ee1a12013b811d804ee13e204ae8090c36c4024306dd0090c3434024303750090c23cc024300010090c124c024306570090c34540243))
def a21 : List (Nat × Nat) := [(11,0x6b132f07141fc0e4070835018009e04c0244100030), (23,0x3589978ba01c507f83e41c80e106a034018009e04e0260100030), (33,0x1ac4cba5d00e283f81c809e04e0260108080037019007c037), (34,0x1ac438a0ff07203841a80c004f0200060010), (42,0x6b10e283f81c80e106a030013c09d04c0244100030), (45,0x1c507f03e01c80e106a030016e0ad04e8260122084), (74,0x6b108f030013c09c042015009e03e01b8080038004), (94,0xd6265d2e8071423c0fe04f027013008404001b807c037), (151,0x6b12fc871426c12e08f047023010007f83901bc0d406002fc13c09c04c01f4060020), (152,0x7142000ff0708360132091), (153,0x7141c80de06a03401800be05d82b013a08401d00d805c02c), (154,0x65e0e283901800ad04f026012208e04001fc0f206e02f00dc04001d), (155,0x6b132e974038a0d404e02000fe07903401900bc03e010007c03200e), (156,0x65e0e283901c20c005682440fe03f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd184ad803461a1a00d18274803460cfa00d186fd8034617fa049c805dc000401770d13005dc1254017704bb005dc123c017704e9005dc19f40177049f005dc276401770853005dc36c4017706dd005dc2124017702c5005dc04fc01770491005dc0db40177083b005dc0d2c01770ab1005dc35a4017704bd005dc2f14017704bf005dc02d401770aaf005dc348401770717005dc33cc0177081f005dc12e401770a2b005dc0eac01770127005dc2dec01770ce9005dc1e0c01770005005dc0cbc01770053005dc0dec01770325005dc03440177048b005dc2184017700df005dc0a2c01770519005dc27fc01770235005dc1454017709c5029a4014e09c6005384f38014e00a605408019c36c4006706690019c0a6c1081000581d5800160b2a000582cb800160d9e000583c780016006600058002802ee01fe07948040c3434010303750040c0ddc010308490040c1e440103013f0040c13a40103067d0040c1b34010308bd0040c030c010305a10040c167c0103049d0040c12a4010303650040c11840103031d0040c37840103042d0040c15cc010302db03f3400761a1a001d8274800760cfa001d824f80076002e001d83f78007613b2001d8425800760f3a001d802a800761a2a001d81628007612b6001d81bb800760002001d868780076138e001d83ec800760fb6001d83eb8007614be001d841e800760702001d8040800760292001d80a3800760296001d80d380076156a001d86f1800761c36001d81a580076016a001d805d800760952001d8090800761562001d86818007619f6001d820e800761602001d8202800760b5a001d819780076003a013b812d804ee05fa064c8090c345402430d130090c125402430cff0090c341402430ca90090c2e6402430c130090c192c024302330090c2fb4024303250427402ee069600bb81c0802ee109600bb83ce802ee1a2a00bb81bb802ee06ea00bb8689802ee017601218558804861a060121867d80486097a0121858080486155e012182d6804860caa012184f980486003a012185f6804860f060121840780486000a0121807f81e52017703ab005dc0d2c01770381005dc344c01770495005dc341401770ca9005dc2e640177064b005dc2dec01770beb005dc2fb40177065d005dc16b40177037b005dc0c9401770861005dc0cbc017707450245402060fb20081868a802060f3a00818429802061a1a008181ba8020606ee008186d8802060dba00818424802061096008183f7802060f22008181628020609d20081833e80206093e0081809f8020600020081868980206117a00818061802060b3e0081824e802060952008181b28020608c20081818e802061c0e00818040802ee069600bb86fe802ee016a00bb8059802ee0cae00bb85588197a010307d70040c3434010304e90040c19f40103049f0040c276401030db10040c1b740103013f0040c000401030d0f0040c010c01030e110040c34140103019b0040c10b4010305b10040c0dbc1285) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1780228005e093e0017868a8005e12b6001781bb8005e0002001786d88005e0dba001786898005e092a001782488005e002e00558659801560fba00558694801561a6a0055865f801560e3200558247801560f3a0055842580156139a0055804080156028e005580d3801561c360055866180156084a0055800e801560696005586ea80156016a005580598015610320055847b8015619820055827c8015610a20055847c80156048e0055820280156133e005583798015615d2005585f680156064a05ec800ec1fbc003b0791000ec3434003b04e9000ec19f4003b0c15000ec03440951001782748005e0cfa0017824f8005e1a2a001784ad8005e1a1a001781bb8005e06ea001780008005e1b620017836e8005e1a260017824a8005e0922001781628005e00aa0017800b800760f22001d83ce800760fde001d842580076003a00ab8247802ae097600ab8533802ae010200ab80a4802ae028e00ab80d3802ae029a00ab80ac802ae017600ab8254802ae01a200ab81a5802ae156200ab825e802ae1ad200ab85e2802ae016a00ab86be802ae015600ff8212803fe1a4200ff838b803fe19e600ff840f803fe083a00ff85d3803fe155e00ff8202803fe093a00ff825c803fe01be00ff8197803fe0d2a00ff812d803fe129a00ff817e803fe047e00ff83798253a01bf03a7006fc0ed401bf0377006fc0dd401bf0595006fc175c01bf06cf006fc1e0c01bf010502e6403460fde00d183c8803461a2a) (ReplayFast.packedGroup 2 0x2a6024e00a985d4802a6181e00a982d1802a60ca200a986a4802a610a600a981b2802a60aea00a98297802a615de00a98171802a614de00a98610802a605460558802ac345400ab0377002ac089c00ab0add002ac0b1400ab0d0d002ac0fec00ab00a9002ac2a8400ab02b5002ac288400ab058d002ac2ddc0861001782748005e0cfa))))
def a22 : List (Nat × Nat) := [(2,0x358955023811803c813405202000e806402c014), (11,0x1ac438a0e4070835018009e04c0200060010), (14,0x358997cbf21c50bf03841a80d006002000fe03e), (25,0x7e83841bc0d006483141800ae054028012208e), (41,0xaa8128034011406002f014805c014004), (42,0x1c507803901c20d40568274132091), (64,0x1ac4cbe5fa2e887142e00e407083781a00ad04001fc0e2030), (84,0xcba6340e285c01fc0f807803901c20de06a034019e0c0050026412208c04001fc0f2071037013c08a03e01800bc05200e), (111,0x32f955038a11c08c01f405202000e806402c014)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1825 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1825 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1825 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1825 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1825 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1825 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1825 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1825 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1825 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1825 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1825 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1825 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1825 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1825 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1825 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1825 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1825 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1825 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1825 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1825 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1825 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1825 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1825 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1825 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1825 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1825 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1825 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1825 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1825 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1825 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1825 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1825 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1825 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1825 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1825 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1825 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1825 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1825 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1825 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1825 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1825 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1825 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1825 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1825 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1825 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1825 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1825 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1825 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1825 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1825 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1825 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1825 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1825 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1825 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1825 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1825 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1825 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1825 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1825 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1825 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1825 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1825 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1825 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1825 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1825 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1825 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1825 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1825 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1825 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1825 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1825 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1825 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1825 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1825 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1825 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1825 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1825 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1825 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1825 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1825 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1825 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1825 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1825 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1825 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1825 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1825 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1825 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1825 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1825 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1825 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1825 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1825 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1825 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1825 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1825 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1825 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1825 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1825 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1825 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1825 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1825 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1825 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1825 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1825 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1825 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1825 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1825 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1825 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1825 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1825 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1825 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1825 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1825 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1825 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1825 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1825 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1825 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1825 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1825 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1825 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1825 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1825 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1825 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1825 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1825 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1825 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1825 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1825 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1825 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1825 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1825 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1825 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1825 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1825 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1825 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1825 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1825 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1825 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1825 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1825 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1825 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1825 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1825 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1825 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1825 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1825 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1825 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 53, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1825 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9461) : outRef i%2≠0 → outRef i/2<1825 ∧ newAt (outRef i/2)=i := by
  by_cases he0_74 : i<4736
  · by_cases he0_37 : i<2368
    · by_cases he0_18 : i<1152
      · by_cases he0_9 : i<576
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
              · by_cases he7_8 : i<512
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
        · by_cases he9_13 : i<832
          · by_cases he9_11 : i<704
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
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
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases he22_24 : i<1536
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · by_cases he25_26 : i<1664
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
        · by_cases he27_32 : i<2048
          · by_cases he27_29 : i<1856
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
    · by_cases he37_55 : i<3520
      · by_cases he37_46 : i<2944
        · by_cases he37_41 : i<2624
          · by_cases he37_39 : i<2496
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
          · by_cases he41_43 : i<2752
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · by_cases he44_45 : i<2880
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
                · have h := routePg45 ⟨i-2880,by omega⟩
                  rw [show 2880+(i-2880)=i by omega] at h
                  exact h
        · by_cases he46_50 : i<3200
          · by_cases he46_48 : i<3072
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
          · by_cases he50_52 : i<3328
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · by_cases he53_54 : i<3456
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
      · by_cases he55_64 : i<4096
        · by_cases he55_59 : i<3776
          · by_cases he55_57 : i<3648
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
          · by_cases he59_61 : i<3904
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
          · by_cases he69_71 : i<4544
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · by_cases he72_73 : i<4672
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
  · by_cases he74_111 : i<7104
    · by_cases he74_92 : i<5888
      · by_cases he74_83 : i<5312
        · by_cases he74_78 : i<4992
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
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
        · by_cases he83_87 : i<5568
          · by_cases he83_85 : i<5440
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
      · by_cases he92_101 : i<6464
        · by_cases he92_96 : i<6144
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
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
        · by_cases he101_106 : i<6784
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
    · by_cases he111_129 : i<8256
      · by_cases he111_120 : i<7680
        · by_cases he111_115 : i<7360
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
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
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
        · by_cases he120_124 : i<7936
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
          · by_cases he124_126 : i<8064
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
      · by_cases he129_138 : i<8832
        · by_cases he129_133 : i<8512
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
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
        · by_cases he138_143 : i<9152
          · by_cases he138_140 : i<8960
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
          · by_cases he143_145 : i<9280
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9461 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9461 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9461 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9461 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9461 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9461 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9461 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9461 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9461 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9461 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9461 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9461 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9461 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9461 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9461 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9461 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9461 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9461 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9461 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9461 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9461 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9461 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9461 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9461 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9461 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9461 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9461 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9461 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 33, newAt (1792+i.val)<9461 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1825) : newAt i<9461 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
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
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
    · by_cases he21_25 : i<1600
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
