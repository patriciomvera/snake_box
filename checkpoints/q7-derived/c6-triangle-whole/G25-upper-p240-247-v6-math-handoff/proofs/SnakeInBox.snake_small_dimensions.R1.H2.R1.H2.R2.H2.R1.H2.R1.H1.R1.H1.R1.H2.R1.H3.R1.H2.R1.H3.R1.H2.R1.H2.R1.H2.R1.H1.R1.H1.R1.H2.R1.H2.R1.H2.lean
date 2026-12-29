import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x35a065e19a4a7c166c5b02bfc58816f0b0c2eb57485cf97152f942392d657142c9815229d81515c844c7143c49d14e875412ac86d139172c5c8d7131a057121f8822a08a47e11f807df08997111a24147051867e19f41430a5029a0a542920a4420307fc1de076c1df07741dc04b012b else (if page < 2 then 0x5cecd7335fcf1f35f8d803c80fb85db17655d8175a5d357445ce971d2fc8bff2fc0eca2cd0b3f3a5cb3a3a54e943ecd7695d9d7595d317435ce572f5ca171c230cec223088b63afc8c13cccebe3cac7ba1eb0e8f1ed47b43c60e8e5cdc96525b896025c4962353896b5cd8deb2d1d735 else 0x5a7554151a54685018dcb509cd3034d54fa497d55349711cc472d1c953e11c849451be4e8120848e923948d521248291a6468d1a23decf7c3e00f7d3e08f835dd57745dc976f5d8975d5d3d7475cf57315cad7205dc576e5d8574e5cf171f37d8e013cdcdf53800e033f257705db5745)) else (if page < 5 then (if page < 4 then 0x114c43f10c842d10a841e1058412102440810144030ff03f20fc03ef0fb83ea0fa03e40f45049410d03b40a1026404100c3f3cfc13ee4fa73e20f503cfcf2e3c84f083b34ea73a64e5633a8c012d90b412a0ca0326288c61fb47be1a4c5e30a8824207ac15b042561f58ad5ee57b55f3 else 0x308cc1e3060c0e2e68b992e60b952e4cb922e3cb8b2e0cb702b34ac62aecab32abcaa72a50a912a40a8e2a3492a249c9252488921248091f244c910242890223e88f123a48e523708d72154847209881c20507fa1fe07f71fbc6db1af847a11dc47211c4469118c461117845a115c456) else (if page < 6 then 0x453514b4028b622a08a813978fb41fa8f341a4869022d0bec22b8dd522c0be81ea4b2f1e30d4a1e88b27388464b367064a2948cfc1924cf933dca4e283c64417cc20508081485ea17a15e70fe43f84fe03f7cf5e3d70ea93a00e7b36c0dac3690d213480d1a3408c3530d0c3330c8c2b else 0x3fd8fc33f0803d3a1502441050395e9d7a25e6d79a5e657965e557945e4d7925e457905e357875e0d7805dfd77d5df17795ddd77640c801c35492d2274c9cc38d970a55756ee5bb142e50b56d14ea565e5b016b05ab937d583938a538d5c4537d384494924f491123846f11a9469d1aa))) else (if page < 10 then (if page < 8 then 0x467506041a105f48ad040356826a1d60e7c28f045241307d03e3d79f21807134b5d2d0005d3031a1ce1825ccbf85e7522617ac00a17c06403b68ed7387ce1c33c8d973ceca4b3d18f443510c432e90ad73f2cfd3374016a4024f7a3bc0f17217c7120e8cfb13ec8f9d3cc4f303bfceb8 else (if page < 9 then 0x1f6c137471d23258611c42cc9428489518f43296ac26b08af04d88b109a0f42273cecf09e827906e81b909f428c0598e3a0bf82fd0c10ed532b0caf05ec24e067c266047d62d4dd546e4e5c1a249b96e158ed2f453cd54c3ce8f245a252ce4b3c28647754b158112e9593d6514add04b else 0x3fc97a03ec0e0d18901702fa41cc11f4f7814a550607346100afc57906e011a3d0477128947305e8c167073c59818450055e985803e2455e3bbcf271ee032226a816038f937b0838f9f2e94ad83514dd13a18eba2e98ad93748d463114ef108f94581238eee3bcc15728dc26b289c1fc)) else (if page < 12 then (if page < 11 then 0x128c14037c0b1d2c78def38995f92690c9609f09a316705ad26c41f12ee89b008405740fe851205e861e37c45833b10f1d03390313fa83f5102c90e21648061ab8fe630dcb86014866708d8a3805f0d62091c33109b415e0c08dee06ec2182914dca34d909e15dd27457ec1ac08c8d60 else 0x1f0414210349f427fd0c227dcc3617c504e3560a87389417147f08bb2cd8a5719186302fd84ef4df0d74157c9fe27d427328a07153fd1429225830e15e02c511f87143bb49302184a0c28348c747cc56d2c712fa05fc2ed51504892bac58e17347b34de82f5053cf841320a671984d8f) else (if page < 13 then 0x32347690efd01f47dd3255e7805600845e609287d7028866e01dccef19a8e2a0ae02c60ac076e09d82b405cc4ee415d10708242a9093c18a09d42721d74d2d1ef44d60a0c91e187d4d712d8bee1ce82121d08d7935c10223f88fe324a49232148f615ba8572543cce729a02252d20b10 else 0x54e81c301fc8b519bc1b51250e4e3940e542c1d27328e47653fd4db85114880057019d4020a2225e55621fb11e557dc2db3eec13c0bfc97636242a537092cb19a0a6927c95f63f790904ca800f503d5c3563557740056a85ba17a90a4c4d907d8b2a2ff801f1140c071a34d343fccff1)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x37b4d50122058b1214dba46b84d2271457d125c96c3a489701d84a6b12047211c900eb0868df3231473d4dc4ade0f051c521c84d82cc42dd020c2aa5e30ff0546cfef043024422250043fb9233207cdb92bec02f4de137029289fb280919727e0d7a2cac1ee015c1ec55a13f2374ce81 else (if page < 16 then 0x4ebc0aa4de49f341d89f055d8f9527c465c4dbc09b3ca10480270f873e1871a18887851c6472d37b109a1aa44132a189ef15e89392fbc571371456015cc56204647e81860dc63dd542a4274d6c1d14d4c00a13f1087062e00a402e0618d64068057c19dc53e0b1d07f32682f02670898 else 0x4d956e64d095a052b93124ff559b5c39594578d4955b9d657585570d526143e4b893df520d33551d947745315284d4553b56315d5584d65c5bb514f5bbd56b4d5d57352914a210304f12db069711d0acf1c1c44a0fecb6f0a90d00025804e41e419418cc0a702cc1fd1e112aa00e962f)) else (if page < 19 then (if page < 18 then 0x4211d345716b35bc117f3edcfc84744ec359694c65310f48530d4c503853c64cac3a526009825c314c2539916f5a3d68052fd64251755bd530560f5b952df390166a3c04f025a40e8d3af521748591465abd38c59bc3a05a356b15a9d2e13b7535a56255d25a916de529ce904fa144a else 0x45f117d4c1c815515c7d6460949450fcfaa44e563242584935aa94f14e3901c1d0cd824f25165261d32d4d8564a0b90e0542513bc147d6ab580d6eb4b6960947ac97403e4ce11dad69a59e44b0565d098378137e59ad6d952589164af552947a08d03970e585a10ea20900e9c08fc107) else (if page < 20 then 0x59916ba3c3410f5bd14553054efd4c2499d2678fd939e49cb4b6d08c44984ba01c9466352077544ac63c468147812652d6271cd5b061c6af1a5880739e808b172890707684c41410b7a39e021637f025b0af8492152025602204b43be806d3e7035105b43413becef713689bb4cc0243 else 0x13d4d5453d134113ad16b553954d59e010e5ab53545bc960045c10e44ce53d33028d933bd8f9a359cf103c3054c399d649432d267264c49153792f20c0d35d1e8d32e3c44323525d4ba0b451d84f3d3bb25f14b83ea4fa554b0ee054216b92768ee53c2cfa804351805ae101842c017e))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x4aa11834c210c72940b793b785683d2432f2740ef508d475b4a3533d3eacfdc24b411d492cfae3c3ccc5413d12a594c9e537a138f177d4ee590d79733acdc93b913821f614e242dd10c4c413e400a8de935710c512d51114ac8de14ae54a037a896f21c43092a2054459b909754acfad else 0x4ed87bb3998f1458dcf1525a8ba2455885b41e92bb4ad92d5445cf5f443c6c244610be4381015573d4b007400704cd90bf4f113d1442907b57a49313380ee319ad5c143e5108442cdc349bd21e25011af38112d8452512e44d11ec042d43d33b47cc0c48317039c68c54dd1ff40ccfe8) else (if page < 24 then 0x4ccd1101ed868452053ad2771380549d3153d60dbd404d0ac471863a0cc8e414f053c33fb5081447932313fc48448a130034acdbc371d41b343880040b47f2394c0740720fa24764d3240650373c2917e378d13c36282df3104b9b57c8fe75b1c2ba0224296516926d516cb683734d81 else 0x34fd45c563c6cb261486c3738bcc1760e76440c98d3418af817792ef505956a4fac0a84f8033013e09c0142c50e00e489001353914ee89df222952651f0ddd4a913dc424511c1df5433439913534f45da49a4f4c3d343b031c48972c1132834495d13b38cc23fb073200d8717399513a)) else (if page < 27 then (if page < 26 then 0x1598748437d104076408613e473314204e10d3853643687471d689db142452e26e42e2044008426e07780d0898c26dd0ab14dc54250550fe38b5525154455302e0195074c0bd020853432109e94599112444c189140c9410d0c53101e4ddc3778e6f39d50d8130870f0b087205648862 else 0x4afc3683954c1442b92f142bcb12528ccb256882d62dd51333554b664f682da0d10b774c7931a4b290d724cc0e044ed4af0294875562d29f2bc40a3572d35602502de419056c13e89a014b4b2142290eb1efcccc14a8bdb41a888c25d558e03084bb2ee00e818c818e25c81740d58587) else (if page < 28 then 0x1c1115242e86a74a950920144d2a41bcd53336d10054f11020bc959639251054f580df15bc04f42d56554fbd2c24bb12ed4f310aa4f090384f390d1504457f111c44850c131c227d2c450010174b055930a150a5227913625dd0e1108442352150f64f655854fe4bd8100043644dd61a else 0x5eb04220000c743dc0f6f025d06d4bd51222620230526c2f80668fdb1e80b1642910b3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x169907e37e977c5df177c5df0313312c75a31c896233884680fe505b27003255df05cb00002c314847e4147076110ec94b267054530a07b00c5049225d873e2ef42fd223cd540cb086f159872514dc752227c0023f640931d082c9026075444b84ea01dc0782660c391c9895e30c451f else (if page < 2 then 0x5df177c252177c5df177c427d77c5df177c5df177c5df177c5df177c251177c429577c5df177c5df02f8522d77c5df177c125c40512910aa5df09aa039577c15bc50812b4a582508ce724cc9ac14ac93236c177c1d0052a5df177c4f74d1e5df02b25df0ce55df10bd0b0977c428109e else 0x36d77c401d77c4bc577c14393475df177c5df177c5df177c5df177c5df177c5df177c353d0a95df0248175977c112977c0b949925df177c2c6d77c5df09e55df177c5df177c5df177c5df0ef75df0b0125dc54d5df054b5df054315185425df0cca5df177c0b9977c5df177c14c4c38)) else (if page < 5 then (if page < 4 then 0x5df177c5df033e5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df0f744c7977c5df177c5df10bc5df177c5df177c5df177c5df177c5df177c5df177c5df177c4b209ff5df177c else 0x5df177c5df177c41bcb0713689934ec9000291d77c5df177c400577c427577c5df177c5df0f7315a577c5df177c5df177c5df177c5df177c5df09f85df177c5df177c5df177c5df177c5df033d5df055b5df177c5df177c5df177c5df177c5df13065df14ee521d77c417577c5df177c) else (if page < 6 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df11585df177c5df0a50269d77c387487f5df177c5df177c5df077c else 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c))) else (if page < 10 then (if page < 8 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else (if page < 9 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c)) else (if page < 12 then (if page < 11 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c) else (if page < 13 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else (if page < 16 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c)) else (if page < 19 then (if page < 18 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c) else (if page < 20 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c) else (if page < 24 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c)) else (if page < 27 then (if page < 26 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c) else (if page < 28 then 0x5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c else 0x177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c5df177c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x3f81dc07e0379b02d807c03801b80c804c0169b02d80ec03e01c00dc064016ee03f01b809f880c4052011e20310168047880c405a029c405a029008f101880bc023c406202f014f101880bc05b2f096cb42532d088f103680c405bac05a02b005eb01d80b405729088f103480c40539c052027003e701b80a404fb80a404e00790845f08084032011c202100e8046100e80640238404201f008e1010807c0330807c032011c202100f8076100f80740231f08ec7c2331f088c201f00d805e3a111b603b00f806ed807c03600bec03e01b005db01d80740376c03e01d00df601f00e806fe01d00d802e32111ae03700f805eb807c02e007dc03e017003d700f806402fb807c032017f806402e007c405a011006cd016807401b3405a011006cd00e804401b6807402200db403a00d005da011006802f101480440130806402200992029008802648064022009a4032011004c9008802400f48044012007,0xae60ab80a5409f009c2099409660938090b08dd08af0881086b0855083f081107e307b5079f07710743071506e806d206a406760649061b05ed05c005920565054f0539052304f604e004b204840457042903fb03ce03a2038c035e0330030302d502a8027c024f022101f301c50198016b013e011100e400b60088005b002d0000) else (if page < 2 then (0xbc847ff81dc0ae037fe07703380dff81dc0ce057f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e2149b884eee2137b884b6e2129b8847ee2111fa06d02680b7e81c40da02dda06b02680b7881b40d604de206902480a7c81c40d2029f20710348127c81a40ce029f20690338127881a40ce049f2071034819ec214fb08536c2137b084b6c2129b0847ec211db08466c2111fa06102e8077e81840ba04dfa05d02d8076e816c09a01dfa05d02d8137081740b601dfa06102e816f081740b604d8103c81840b3e40c205900ce102c8124033e40c2059024f902c815c033840b205700cf903081640af840b2057024d3423ffc07e02f00fff01f80dc03ff80dc05e01ffe03f01d807ff01d80bc03ffc07e03b01bfe03b01b807e7611ffe07b01f80ee740ba03d00f807803b01900aa6e11f,0x9bc09a60978094a091c08ee08c008920864084e08380822080c07f607e007ca07b407860758072a06fc06ce06a006720644061605e805ba05a4058e05780562054c05360520050a04f404c60498046a043c040e03e003b203840355032702f902cb029d026f0241021301fd01cf01a101740146011900eb00be00a8007a00160000) else (0x1fa0ed0758337e41d20c9054fe83741b609de106e836c13bf20d90648267e817c0bc05d82c815403afb05d82cc1377c0b805b82c814c09601b7b02f81700b7059025806d620af055829eec15e0ab045f582ec15a0abaf05682ac117ce0b7053821edc15e0a7043db82a414e087e705782a414f5e0a9053821f6c17609b045eb82dc12e087d705b826412f6209104682273413a08d045d6827411a08b9d0488234117920a904c822724132091044d48264112087a9048822410f32091044821e040f2071030c081f40e20618103e81e40c30207f0388186040fe079030c081fc0fa061bf85f6fe179bf85c6fe161bf84eefe137bf84b6fe129bf847efe11dbf8466fe111be85c6fa161be84eefa12dbe847efa111fe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfa07b03580eff81f40f603bfe07d03d81aef2171bc8586f2129,0xa2109f209c309940965093608e008b1085b080507d607a707780749071a06eb06bc068d065e062f060005d105a205730544051504e604b704880459042a03fb03cc039d036e033f031002fa02e402ce02b802a2028c02760260024a0234021e020801f201dc01c601b0019a01840156012800fa00cc009e00700042002c00160000))) else (if page < 5 then (if page < 4 then (0x32017409002400e8021e00ae04801c005c010fe05602400fc02c0087002b01200600160042e815809001d00b0021fc0a804801f8050010ba05402400740280085602a012002c0140043f813c09003f0078021f809e04801f003c010f004f02400e001e00866027812004c00f0042a013c0900140078021fc09c04801f8038010f804e02400f001c0084e02400e601c00878027012007000e0042e813809001d00700215809c04800b00380109e04e024003c01c00878026012007000c004202081ff03ffe81f7ec0f7f2079f703bfa81d7b40dbd2069e7033f28197840c3be05fdd02eec81675c0afaa055cd026e5812f240937e03fb1018d680b6ac05752029a7013d080867c03f3a01d9b00dcc80665c02f220118d006c5802e240130e00785002fe83ec1b60bbfd07d83ac177fe0f706b82dfe41ee0d705bfc83dc1ce0b7,0x9fa09b10968091f08d6088d084407fb07b20769072006d7068e064505fc05b30577052e04e5049c0453040a03f403df03ca03b503a0038b03760361034c03370322030d02f802e302ce02b902a4028f027a02650250023b0226021101fc01e701d201bd01a80193017e01690154013f012a0115010000eb00bc008d005e002f0000) else (0xf006602b80e004c01778032015c07002400bbc01740ae03800e805de00b605701c006c02efe07802b00fc0700167e03c015807c03800b3e01e00ac03c01c0059fc0e005601f80c002cf807002b00f006001678038015807003000b3801980ac0300130059fc0ba05601f807402cf005b02b00e00360167802b815807001700b3f01e00a803e01c0051e00e005401c00c0028f005d02a00e003a0147802d815007001b00a2e816c0a801d00d8051e00ae05401c005c028fe05602a00fc02c0147802b015007001600a3801580a803000b0051980ac0540130058028c805602a009002c0147f03f013c07e03e007bf81f009e03f01e003dfc09e03f01cc03dfc0f004f01f80e001efc07802780f807000f7c03c013c078038007bc013c073038007bf819809e03f013003de00cc04f01c009801ef006402780e004800f7802e813c07001d007bc016c09e03800d803de00ae04f01c005c01efe05602780fc02c00f7002b013c060016007bf815009e03f00a003de00a804f01c005001efe07c02700fc07800e7803801380700300073c015c09c03800b8039c00ac04e018005801cfe05402700fc02800e78027813807000f00733013c09c02600780399009e04e012003c01ca804f027005001e00e7802b81300700170063c013c0980380078031fc0fc04801f80f8010fe04801f80e6010fc07802400f80700087c03c01200780380043c01c00900380180021e00cc04801c0098010fe06402400fc0480087803201200700240043f817409003f00e80217409003980e8021e00ba04801c0074010,0x120c11c3117a113110e8109f1056100d0fc40f7b0f320ee90ea00e570e0e0dc50d7c0d330cea0ca10c580c0f0bc60b7d0b340aeb0aa20a590a1d09d4098b0942090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00284023b01f201a90160011700ce008500490000)) else (if page < 6 then (0x4582161c10bf40f2075da06b015f7033809f4819c04fa40ce047ee069033dd02d806fd81740b7dc0ae017b205700bfd01e8077e80f405be80b403bf407a03bf407601df407602df203900cf901c80a790148067c80e406fc80dc033c80dc053d407be8057a80e7900af2025ea033cc02be80cfb01b80ced01480967011f4032015b804eb006802f600d005ce017003f40396eec36cec2357ff03f01e007e03e01c3f81f00f003f01e00e1f80f807801f00f0070f807801e00e6070fe07803800fc0700307c03c01c00780380183c01c00cc0380180099fc0f006401f80e0048f007003200e00600247f03e017407e03c00ebe01e00ba03c01c0075e00e005d01c00c003afc07802d80f807001b7c03c016c07803800dbc01c00b6038018006de00ba05b01c0074036fe07802b80fc0700177e03c015c07c03800bbe01e00ae03c01c005de00ae03981c005de00e005701c00c002e,0xaa30a8e0a790a580a370a1609f509d409b3099209710950092f090e08ed08cd08ac088c086c084b082a080a07e907c907a907950782076e075b074807340721070e06ee06ce06bb069c068a066a064b062b061305fb05e3059a0551050804cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce008500490000) else (0x3ab1d041e0070e8071707501ab9f1c541d406aaa808a0420028009a20cba0c802476b07c01e3b583f80fddac1f807ce7c717e046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57f8b8435fd879ff80f27781a8ee834dd40653940c072217ddf42d3ed20fe07e01f80f955010c0840030012fc08003f81f40dc05e01d80dfb817c0b0057829811d6004001840bc05c0280082c006102f01700b00500105f80fe07a03b01b80bc03efd07c83d7ec1d60abeb072f38397ec1b609bdd06d826fec1ba0dbd906b825f641ae0c7db06bed83575c1abe80bc05c02c8148094f505cdc8256cc14b760b7059d682a414b3a09904ae5826c1175609b045d5823c1173608d045d3825c10f8e089043d3822410f16087,0x8f608c408920860082107ef07ca07a507800768075007380720070806f006d806c006a8069006780660064806300619060205eb05d405bd05a6058f0578053904fa0496044d03f6039f03480326030402ef02da02b80296027402520230021b020601f101a80193017e016901470125010300e100bf009d007b0059003700150000)))) else (if page < 10 then (if page < 8 then (0x63029812c08e044021f3015809c0468228109980ac04e024011a084cc056024011a08a0427502e81580ab04576b08003e81ec0ee06f01fafc08003f81e80c205701f00de3803b00f807403200cfe079030814006e01f00cda00f007003481980c804896013407803001680a80496c09001b00432015009804482181093a05d01e807c03b015006ba01bb40d4066032702358da604e0072d30260031dc0be05802bc15408eee05f02bc1540a604755400500180099a0bc04e8268132091e406a03301900b405401b808803e017be02000fa07a03881940797e04001fc0fa06e02f00ec03fd58e060e403881b40cc02ddd86afda05d027813608ae406a03301900b405602a0088025c80d4066032008802400a0030012d207202d01580a80128c81d007803801900900290d07ee0d002842e1f883400a1e70e9417803cf2073e0bc01e74837905c02c8070032e786ea0b801c45821783700b9a60c8c14802493445d06f017a4b11641bc05ec6c5f905b00db1b17e415c02ebf45d105600b2fd174415002898449707703b00dc06c9360ee03765e31a82e807580025011c08c044005001c00c0044c307a01d3811bb41c0060db46af06b03500ac054db06c306b015ad415fc13801cb5057f04c0062d2047003b9f1c541cc066e58717073019b8b1bb41c8064e046d906d016b761b0c1b405adb06af06a0153581a1c19804c,0xfeb0fa20f590f100ec70e8b0e320dce0d840d2f0cd80c810c520c090bb20b730b5b0b360b110ac80a7f0a4d0a040988093108cd0874085c082007b1074206f806a1066f063d060c05db0590055f052d04fc04ca049804660434040203d00384035f032d02bb02960264021801e601b40182015e012c00fa00c80096006400320000) else (if page < 9 then (0x23a07a02f01700b604a00d4600b001f00c804400fd00b805802a4148087bc05782b415208c045c001fa0fa07c83341776e0b00548290132087bc01f40f206102480a7f01f60ea05d026f6817409c04d822b5816c09804b821b5013809804a8213f01f00f50720352000f207603a01840bc05802800e00413a05d01fc0b603e01d80c803b1801b8080032014008801ef808003e81d00b603b00ec700fa061010007402800cbf02000fe07a03b01b80bd6004001840bc0580280082c008003081780b80580284b00d803c01680a804800c9600f006002d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800ca601b00b8050026812801910028008002200e0060022fc08003f81e80dc05e01f4780bc03e00f806802c00e8f017804001f00d005801d1e02f00f804001f00b003ae008003881b80d80680285c010007103701a00a0030b802000e206e03601400611002800c0040011007002220050018008002200e0064600b003801000640280088e017007802000e80500191602b00780300170034001fa0fa07a03b0177b80bc0500274134094fe05f82e816c0ae04f7b03781b00d7063025a30058010006402c008dc05e028013a0940464041fc0fc07c03c01c10007e83d01d80dc05e7802c415c0ac0540243d81dc0e8073831814df40ee07603ac1940aabe02000fa07a0360172f008003c81d80d0058fc07003741b40d40665f02c015e0aa053023bb81600af055029811d2c03600c005a02a0066802c01400910470223841bc0dc06c03401410007c83d01d00d805c70028413c09c04c0242000ff07b03b81bc0be8003fc1f40ee06f02fb7817c0a004f825811d900a8048022410c084,0x13ba1363131912d01287123d11f411aa116e113210f610ba107e10010f9d0f460eef0e980e410dea0d930d3c0ce50c8e0c370be00b890b320adb0a840a2d09d6097f092808d1087a082307cc0775072b06e10698064f060605bc0573052904df0496044d040403ba0370032702de0295024b020201b9016f012600dc009200490000) else (0xd620f0038757358f5638181f40e206d0335f010007d03d01840aa03c8003081780ae05001b8080032014a0038018008003201600a004401c008be01fc0fa06102680ec05b55004e00d0050026bf0240021ac41c0060aa8110028012406002d010007c0230007c83d01e00e406c03201700a8aa8019008802801355002755022005002680c0040019008803a5806c02680f006002d01200465003801800a4046008aa804d008803400d7e04001fc0e606e02f58010007f030815c0a002000cf40376808e3807d02d80ec04001d00cf3e376ec02800f005a0290088038018008aa804900880280132803b819c0920300148047811abc027c08d5e073ed47039401a00920300148098023da8d5e07203501980c96004001840bc0570248080023ac40b405602a70235781e40c205a02cf0235781e40b405900cc780fe06101f008003e01a0074001e40ec06102f01540a00380107803001000740340140088038018008bf02000fe07302f00fb841b60bb05002741291c01e008003a01a00a0044017c501c8064ba60ac0165d305400a2fd82d806d8dc17403acbe0c80246ae0660132fc02b00597e0150028cb80ba01d63405b00db1a02b805dac41ac0d402b01527406b02d80f807803b005c001fa0f406d82ec13b1802c00a403e01900b0047811abc0b405602a702357835c0b40549b02d80ec03e01c00dc0640079401c40ce03701800a40491c02e00f003e01d00c80325004901c00c00520260125fc09402a00d003801800b,0x1138111310fb10af10580fe80f6c0f150ed60eb10e8c0e190da80d690d510cde0c7a0c300bf10ba70b430b1e0ac70aaf0a400a0109aa09850960094808f108a50841080f07c30777071306a3062805de05950531050c04e704c2049d04780453042e040903e403bf039a0375033602df0295023e01ff01c0015c010500ae00570000))) else (if page < 12 then (if page < 11 then (0x2000c205e02680f003a019008c600b00380100064028007e7c71503f81ec0ee05401df6a35785c010007d03881b80a0030014f5638185c010007d03881b80a0030014f403811abc0fe07b03b81900a803be806af0bf02000fe07d03701900bc05401f4001fe0f907383601920b88003f81e80c2057028012407c03701075638185c010007d03881b80a00490184001c40dc06c02800f006002d0120033f81f40dc06102f01700a003b01b8083b51abc2e008003f81c409a029008df025808003e818409a0300168046000fa07403081780b605001d8082aa04a007003001480980480110055f025808003e81ac076030016ff03e81840bc05502800ec0411c01e007c03a014008802e5007102480e0052024008d602a013c09001280780212c03600c005a02400e804620050016808002200e0044600b0037010007c032014be02000fa06c030816c077000710370124052026008df00fa07a038818409b7803f81e40d006102bcc40c802c0140094009cfc1fc0fc03f01f39f83f81e007e0385d204e0240038010ba409e048007802169c19009e024007abf83f013807c00e5d204f027003c01cba409c04c0070031cfc1f80f003e01c3a083c015c0700175a705b02b006c02cd6255408f03500bc05401f008003e01d0070012d810007f03b01b80bc03e01c00dc0640169d04b00f403e01d80c005a024005c001f40f206701b80c00520248801c40c2030010004401c008bf01fc0f2071037017807c0378801c40c203000f804401c00c8f017807c03b010007c03a00e8003e81840bc05000e806401910028008003a011007002c0111e02f00ec04001f00b003af808003f81f40e804d01dca00f204901800a40480089600ec06002d01200440172c03881ac07603001680936c17c0bc05d82c815403ac680f605f02e016409601b6e03301780ac05002741280900427f03e818409a03b01800b4048011dc05e028013a0990467f83f41f20f606482e23006102a80e00400190044b0076030016809003a00bbf02000fe071033817807c037,0x176a170716b0165715d7155714e414571400138313031286120a1197112610b610430fdf0f7d0f260ecf0e790e220dcb0d740d1d0cc70c7d0c330be90baa0b6b0b2c0aed0aae0a6f0a3009f109b209730934089a0810079f073c06d80674061005ac054904e5048e043703e00389033202dc0283021301a4015b011200bb00640000) else (0x16104001f40f4061010007403518030812404001900b001ee90278130090030808402174013c0900308086e80278130090010f7034017c0b00578280122084ba009c04c01840438d8aaa0f005701c005d5f8aaa0128a04302135885f810007f03701900bc05401f00df1b17441dc099047021006c02e01600a35885f81a808003f81e40dc06402f015007d600a003801800800320140088038011ce0c905c02c015e0a904458010006102f01600a001db802000e206e03601400537e8ba20ac0540096e9027813809800f00563804d01d808003e01d00a76a35781c80e206d03300b7811abcaa811e08e018407c03b00f8074023fa0f905d82e01640a404a5e00fa07903b01840b0037b001f40c205e02c0124040011ba409e04e0260120021ba409e04e02600c20218e01840b603b01000740190007103701a00a003801800a404c0248e013407602000e8068033c0c1e0070fe07e03ec17409bba4098048018404201d8f017806e02f010007c03200e9601ac09a03c01800b404801188018409203000c804401d740120010ba009800c76a2d381680ac054ba009e00f5d004e0072e8169c045748b52022ba45a704f008803df00f007203201700b005482901117401380980108046e008003c81c40dc05001800a7f419a0a004e82501237807c038010007c03201600a003801110030813406002d010004401d0007e83d019a0ad04ec001840bc04901c00640280119601f40d602f01680a7e81e40c204901680a40237e81580a803880c40236004001840bc05c0280067f01f60ea05e02e814009d04a47807c02000f804c01d2803c8124060029012001f9f83f01e008103f8186e9027813802100c80466c0b603b00f807603801b809a6c0b603b00f806e02600b5e010007d03c81a00b0038,0x1471140d13b6135d131e12df127c123d11f111cc11aa112a10aa101d0fa10f4b0ef40e9d0e5e0e120dbb0d620cd50c7f0c280bc40b780b2c0ad50a580a0109dc09a0095408f0088c0835081007eb07ac07870762073d071806d90669062a05c6057d0501049d045303f003a60351030502ae024b020101aa015e011200ae00570000)) else (if page < 13 then (0x8003f81e80e206e03601780a003e0185800c205e02e014009202000cdd204e026012001500876b08003b81c80de06a02f80fc078e805802a414c088cd04f8274123da8e826afaa811e02f00ec06e02000f803800955019a09d0468140076030016809002200e0040012fc08003f81f40dc06402f015006e02200f804a000fa074035814006002d010004401c00c9d03b81d80eb06502e807c03c01d80dc03555022206e02f00f806002f010007c032004bc04d816c08003c81d80d003e01b805aaa0140078038018007c03a0190088012f013605b02000fa07903380f806e032b603f81e40e206e02f00f806e03200b74035785f80fe07d03701900c205401f790280124060029010006402200ec205e02680f807601f00e804401da00a0030014809003e019008803b76058010006102f014009a02000cdf023808003e81b009a02000e80334014006002901200800320110077002d014809804001d00880380115502c205e01f00ec03e01d008e802dc13a0990488238110084ee06f02f81600af050027c1094007603000e806402200e005d001800b403a01a00c804401df00f004001f00e804c01c00cfa05002680c003a0190088023e81c40c205e026808003a00c80030816c0a003c00f80740190007902480c00520240100066f816e0b2054826410e036bc02000f207603a01840331c03e818405a01d00d00465807d02680c005a0290067802780e006a033019003d18030812406e01f00c8053b01760b005782b41491802b812403e019008df00fa079030813405b18030812405201d00cc7007601d00c80440171c030816c07601d00cde00fe07d03c816006f7803e81e40c205701bf3f07f03e00fc078aaa0f807801e00e1cfc1f00f003c01c3a083e013c07800f55507802780e001eaaa0f004e01c00395541e00e00380183ec1ee0ef0724a00f204901800a4048011cd05e02c015a0aa054df805602a0120031b603f81e40dc06102f00ec06e0269d02e807c03b01900b403400b9d02e80fe07d01f00ec06402abc04a010007903380dc060029,0x17a0172316bf1673160015c41595157014fd145613be133412a9121c119e111e10a010230fa30f340ec50e560de30d720d030c950c2f0bcc0b690b070aa50a4409e20980091d08ba0864080d07b6075f070906b20669061f05d5058b054104f704ad0463042403e503a60367032802e902aa027b022401db019c012c00c800640000) else (0x10007c83d01ce0b7054dfa2e884a01580a801c00c004c008aa81100280124060029010007c0220048003f81d80dc06102f01600a003e00edf808c02a013809804800e002d7e02200ac04e02400a00300100022e8046013809801c00a402c011c680b604f01fc07f9701740b603f80ff2e02e816c09e01fe5c05f80e405c029f906a02f016e0a004e82641192803c819c06e0300148092fc02a010007902480c0040019ed473f07801c2f81780bb05902b413a08b01d4001fa0db05e02ec14009db001840bc058028013404001dba0555003c6006e02000f8064028008dd8073aa8023b002000c205c02c014003f0007e83d01e00e406e03301780acba009e04e016c037f00e006a03201700a004c82501110007c83d01ae0c705c4001840bc04d018007402200ed6207903881a80d32803400dc060029008801e3c06101f007c0340160075f810007f039818407c01fbc02000f2076030815407184092038018006402801100765e31a83e817c0bc0590268075bc0dd06c835017c0a004f823bb583f81f00b604001b80bc03e01c00dc064016ed60fe07c02d80dc06102f00ec06e026ba409e04e02400c20218003f41f20df06a02f0171da0e2a0f003901c3b81c80be05d82c015e08e0426b03341760a004e8247c00e407002d01580a80120050018009f20da06c8266e816c0b38003fc1f20ee06f03501760afed073033415bd5c0e5b40d606a7503981c9da0e7fac0d0e0fd05802b415401d0088036e8155023c11804f026007c037010007c034011ba057e2aa046013c098048016006e00abc01fc0f207101e80dc053a1c1f80f006601c00da02dba411804f027013003801b808804001e00500200099781740b604800cc0219781740b605700cc05d74013c09801b805f9c17c0b805b82c812c036ed46ed07801c3b51abc1e0070,0x14ed14a3143013b0133312cd125a11f411b51176113710f81095103e0fd80fa60f430eec0e880e630e0c0df40ddc0d850d140cd50c650c1b0bb80b790b220acb0a740a1d09bb095508f2085807d8078c073506f60693064a05cd059e057c051804e904d104af048d04750402036802e8029102380191014500f900ba006400320000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x5f010007d03c81ac09a03bbf01fc0f206102d80ec06f1803c812404001900a00465007102480e005a029008c6006e02900f8064028011fa05f02f01760b204580ebe41dc0af05682a411c087b002000c205e02480640236003e81c40c205e02680825807102680f005a024008c7007802d00e80680320119b02d80f205701d80dc03f7003c81c40dc06c0308126fc07f03c81b80c203700fc001e409203001480800333605b01fc0f203b01b809a3002901000640260118c012406e01f00e80663804d01d807c03a0198c00dc03e01900880165803b01680a402200bbe01f40f206102d80eef807d03d01e40c201d8e018409a02d00e80675c1920b705002641292c03e81c405a02a014c8004201e00e00600215e0ad054826410ffc0fa06101d807c03b1c030813403a01a008de010007903b01840920298f02f014009d04a02000c205e02800f806002000f804401d55023c05e01d80dc04001f0088012e8155023803e01d80e004001f00e806402200ee7c555e826af07801c35819741fa0f907202c015a0a9ed455507801c2e8155400b740aaa00bd6216007c038010005e028008003b740aaa073d5e5d02aa83c00e17c0b605802bc15008e046822efc03b015e0a404880b00397c0bb05902bc13a08b01d75638185c01c808003881b80a003001680a6fd1744aa812808c02b0150038018008003201400500137019a0ad0500274129f20c905482801320949601ec0d603c01800b404974013c09c0308086e80278138098010f782b81500a70435d004f02600c2021ba011804f027013005801beb10bc02000f207103401840b4037014dd02aa046013809801c008002c01100555408f01fc0c203b01b808003e00e0025f80540260120009fc07803b41980ac8003e41e80c90548266e815542740ba03d00f807803bba055507803200e0048,0x151314bc1465140e13b71360130a12b4125d120611af1158110110aa10530ffd0fa60f5c0f120ec80e7e0e340dea0da00d560d0d0cc30c790c3d0bf50bab0b540a950a2209880970093e08d808a60881085c07e907c40785072206c9067305e6053204e904a00449040a03cb038f035002f7027701f70177013800fc00b2004c0000) else (if page < 16 then (0x2000f907a03c01c80e006b03501900b80540262aa02b414009d04a021007601f00d8013f419a0ad05002741297401380900308087781a80c9056828013e09d04c82381097401300900308086000fd07a038419a0adeac70332f83901600af05482640f20710348192e803f41f20d404f8264120061010dc416c08003e81c40d806703081780ae05002300f807803701900c0042016da06482a414009904a554096047023003001680a404001f00e8064009ac41f006102d0167b583f81f80f8040d5408f80c005a029010007c03a01900276b07f03f0102061ed60fe07c02040c355023008003e81840bc05001f80a404001f00e8066000fa07902480a404001900a4001f40f204901800a4048019aa811803c81840b603f014808003e01b00cc001f40e804d016808003a019c6c0b605701fc07e03bf807003581a80c805c02a014009904a02401099701b808c00e0062c415007001700a00213003800c405c02c0145d005d82dc13c09104201840430007d03a018409a03001680900237e02300a804c02400f206101b808003f7c04001f40f406102680b6000f207603081240600290120047f41b60be05d82c813a03ab002000f206102f0124040011d6065d07e83341760b8050027413208003c81d80600290120047811abc2c008003c81840bc04d0100046aa007402200d0035f010007d03a016c07801b8003c81840bc05001c008003201600a7f836c17c0bb0590274075cf81c80e00304001fa0f406d82f0137fa0db06602f01580a004e8250120084e046af0bc02000f207403081680a8037b0033019008003081780a805000e80678185f810007f03701900bc03e01d80deaa017807c03800f80640280110050012000fd07c83901a80cd05b82a41332c08e00c005a024010007402800b8003e81840bc0500100074034014aa812801b80c00520240088028009550230029010007c03201400500130814009a03c01800740280110046b10b881fc0f2071037018407c037f205701f00dc06402600c805001100071037014009a03c01680900239701740b604001fc0f206e02f005aaa04400c204901800b403e011a0030016808c04001d008803be41dc0af05682a413a08e0424001e40ec07103701840920308003881b809a02d010004401de40e206e03081780920300104001f40f404d01800b404801d,0x1abe1a2619a6195d191e18a118621818177e170b161815cf153514f614b7143713f813b9131212af124c11bf115c11101079103a0ff10fa70f410ed10e510dfa0d8a0d340cd00c020b820b430aec0a6f0a1909e7099d092008a0082207a2072206b1064005d0055d04ea047b04080399032902b6025001ee018b012800c500630000) else (0xe10688246020fd070f082841230005f02f01700b08002f81780b805050826412372099ff07782be020ff07eff82fc15ffe0bf05bff82fc13f0107f8386020ff05fff82fc1770107f83e7fc1be09fa104f8276bc13e08fa104f8266fc15e09fa104f8246fc14209fe1050827e2410b620af054d882a4123720a9bf05d82befc1760b7bd05df4832418fd20e58d042f68396c415e0adb10568246f415b0005e02e01600a0be05e02e01600a0bf002c0108043811abcaa817f03080f807601f00e80478016207003000b8059c08d5e5550508088038018aaa0f004801c00215541e00a803800a2aa83c013007000c63405880b80216209e01700a003c010b105602440e002e01679028012405a02000c805002200ee046d9357839017c0bb05c02dc13c09804582180b405401d00daaa02f816e0b2054821006c01f00c805c009b68d5e55406b035019a0ba050027413208402f015007c03b01b80b403e01a0070013e41bc0d4066827c13a0990470212fc155415809c04801400600200088022000fa07902680b404001d00a5540bf813407603701800b40520190025540bf812407603701800b405201d0024d02500ec06002d012007c01c00c005c001e40ec04901800a4048019e406802b01500a5050024411d5f8aa813605b00f806e032014807c0140048003f41f20e406a032c1920bc,0xf8c0f6a0f470f250ee80eab0e890e740e520e2f0e0d0deb0dc90da60d830d610d3e0d1c0cfa0cd80cb60c940c720c500c2e0c190bf70bd50bc00b9e0b7c0b670b450b300b1b0b060ae40ac20aad0a700a340a020982093908e008a10862082307f107a8075f06f006220595048604160396033302b3023301b7015400f100640000))) else (if page < 19 then (if page < 18 then (0x65002f3831c10f2a085e506afa83979410bfc0de067fe06f035e4831c10fb40ba04dd9064831e020bf050df82f4143fc0c205f8082e41430105e8286400b4209d04cd08274123f008803f0817c03ffc0be01f8083f41f37e0b9050f282969410bda0d1066f583341977a0b1050fe82f6f413b0105f82c6020b1050fc82e6020f9070f703781a00ca063023afc07f03b01c40c203ecd064d902add02aea8336a8126a813744192089c90638227901a80cc0640213641abaa095d5064d380dc05e028012808c00edd0688337741abde0d1af048823f881840a3620af048df82dc15f720b7df068ff83841bf0005f02c0141a40b2049e105082678414209d,0x7e707d307b1079c07870772075d073c071b06f906d806b6069306710650062d060a05f905d705b50596057505540531050f04fa04e504c304a1047f046a04550432040f03fa03d7038e0344032f031b030702f202de02ca02a80286024a02350220020b01b40192017d016801460125010300e100cc00b700950065004400220000) else (0x6482173410bb00c904e8264123aa0a804e00a0039f20e105f02ec13b3a03d00f807803b01b806b570217e41c20be05e027ef81700b004f8277570197901bc0d0065031815e0848003f41f40f406682f27c11e0848f018407c01f00b0047841be0d4ee074039c1ae0b7053648274132096ed610103e01e3e81e40c204900e8066dc06fb00c90548274133b00b8050026410bbb0d8605f00fdf02a413a0918002f81780b8048ff83e41c80d405f440092030014808002200ebb01dc8823c109b809d04d0266c007f03e818403a011ff06f8352000f90728360171fe0ef0727702ec15e0ad0474001f20f607282e36013a0990445f80fe07d03880ec03f1c01e008003a01a002df02f0170081018d8010006102f0124040019e5066f28326d80ec05e01f00dc05201f00c8047bc1c80afaf0478212fc07f03b01b80b603e01dfa02ec16e0a404a668327f41f40f906e6f835013f0104f01e00e006000f6f02dc13e0990477082ec15e0a99d04c82581116209e03800b805001ece057023d7024811fac1b60cbd605b025db025802ed81340973409600baa005,0xcbb0ca60c910c550c190bdd0b860b6e0b320af60ade0a880a3e0a1c09d209b009670938090608be08a9086d083107ff07d007930757070006eb06c9069a0650062e05f105cf05930556052704dd04930457040003eb03d603660344032202cb028f027a024b022901df01a30174014500fc00db00ba009800770056003500140000)) else (if page < 20 then (0x1ac0cba0cc0646ae06aeae02aeae002eae072c001c20be05c02771a02fc06c02edd807f02f81536c19a09d04c8246fe08003881b80c205e02480c00417f04001c40dc06102f0134060020e7c71503f81bf2f81300916004001840aa0500107703ac17c0af056823bb81c80be05782a411c084e405f02bc152084aa8110042014006002d010006402355005e00f0024001c20de06c035813bfe0f907203781a80b701b702357858010007d0308140040019e405f02bc15a084b082000fa074030813404001d00a6482dc15e096044021f9017c0af055029813f2405a02901000740320118003fc1c80de05782a411d6003f81f40c204d0105f80fe07a037015c07c037c203e018007c02c0110045d0050807003174814201e00e0062e8028403c01cd5c04c0245540a7044010806e02f01340600200088012e008003f81c40d8030008f802780e004c024007aaa014007603000e8064022009d5c55408800c0040019008d54088012406002000e80471a02c405c02cd6065d02601222005001800b4040011005df010007f03e8194077550220050018008002200c88012406002000c804401d1e02f00f804001f00b0046aa04400a002d014808002360060029010006402801100655408801340600290100044009780b004901f00dc03e019008eaf07001fc0be054aa80110078013a01bb40fe06f032702357844410006e030815009a02000744006002000880300111e02d80f807602000f803b811abc0fe05f02a70235781840be054fe07d03880ec04001f00d0047811abc2c00d404001f40c205e02801240417c0b805782741235f81b00b8050026412800b,0x12d512a3128b1273125b1243120611d411a2116610f510841052102d0fe30f9a0f440f080e950e630e190dc30d500d140ca30c5a0c110bbc0b650b1b0ac40a6f0a3d09fe09cc09a7091a08c3087a081407bb0762073006fe06a7065d060405ad055604fd049b043503d303940362032302a30259020201c301840122009500590000) else (0x4780fe03b00f8074023ac0cba07f03e81e40dc03b01bfb03b81ce0d9064829b641ac0d406402841237809a03e01d80c003e01d008de02e814009e04e8217fc1fa0eb06682abe81dc0ec0758334155fa0f9077839019397c00bb081a9fe0be05802bc154091d6065d072c001f20e506b82e2e01600a905302175017c0a004f8264109c80d405802a4140091fd06d82ec13a099cbc0bf05b80e806c02ebc02000f207603280e35783f80c205f02a75635783c00fe06f0325f810007f03d01e407c037cbe05a02b65f02aeb032e95502200300148080023e00e50380130091fe0fa07b03901a80bee406a027413409904b0213401600a00488233e81e40c205e02680b40416c07602f00f806e026010007c02c011ac0540297541580a004e82435784781c00d402a00f804001f00b003bfc1c20af048eae03f81f40f203b01b8066000a904e82477601680ad1e03080f804001f00d003b841aa09f8003841aa0a088013406002000e804401da009104702301110005802741339a09d04d0267811abc0be05400fff83841bc0d505065f032eb00428197d81ce0c905782a75819740c20518003e41e00d505c02a32f83578119742c008003e81840bc0500106b032e81c40a3ac0cba055d6065d032eb032e801758197410bac0cba0d5ed60ec06e01f00f1aa0bc056028013a09004244009a030016804401c008,0xfbf0f750f0f0ec60e7d0e1b0dd20d960d4d0d110cf90ce10c980c730c360bfa0bb10b680b2c0ae00a960a570a0b09b4098f0977091108d5088c083607fa07a50728070606ca064a061b05c20592056d051604f404c4046d0431040103d203930357033f031a02de02ac0262024a01d701a50180015b0136011100ec00ad00570000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x1c80d406802c014009d048823ac013a091044021b6819209d04c8247901a80d104882131b17441620a801700971b174416202e016780330190061028d8010006102f0160040011d504f01840bfabc23c0e002a00f807602000f807401dabc2c00fe04001840b00500107f03c00e006102f81523c05b01b808003e00bb001f40c204900f8067941780b00568233901a80b005682801239741e0070035019b7684040f807803901c2e803fc1a809d042007aaa04700b603c01000740320110037d02f81760af04d022f9f01a80cdc08cba05a02b5c010007103280c3401600a004e824410c084e405d82bc15a084d5c10007f83f417d6004001bc0c20580105f810007f03e81d807c03bd804e826412d9741e0051008eb82f81700b7059029a000ff07203781a80c705f7163581977fc1de031fa05d82c815e0aa01d780380120070028f282f01700b204a4001fc0fa06e02f00ec06e01ab10578297341960a004c8244109dc0d406802f814009f0426b032e82c0140099048ff03f41f20c904f8266aa05200d00580248044014004cbe17e04001fc07c03bbf02000fe07102b80f806fc80de06a03281900c60578244109e40bc04901f00dc03e019008f202ec1600af04f8213b81ae0d006502e014009904a023afc08003f81c40b603e01df082f813e0960474001780b805782831a04001fe0ee06f02d813c09c04c024007c03b8f819c0b005701b807e7406b01d80dc03e01de046c308f03681ac05e01f007c03a0190076362e8839017c08e04200b80580288003f81b80c205902b80f803e011fd07c83441935a0a90478212000be05e02bc15397c0d4066,0x12c91266122a11ee11b21166112710eb109410650fe50f7f0f360eec0ea20e660e1d0dde0d920d460cd30c8a0c650c330bf60ba00b640b250adb0a840a550a2309da0983095e093c08f308b7087b081807f607ad0757070b06c2065c061005b9054904e7049e042e03d7039b035e02c4027a023001a3013000c00091006200250000) else (0x4001f20e50700350190098ed60e703e01840b2019f006a81c0098048d6207d03081740ad0007e83d01cc0dc05e76a32e81fc0f6066032015a7407f02d80f007603700fe3405d82bc14808c016580280122085ba00de06a02f813e08e0420073781a80be04f826411c084b7050027c13208ede04f826812c08eb705782a411d0007c83901c20d40500213441220700307202bc15209f0425d006a02f810801e00c7e83901c20d40500212bc15009f0488213901be0d404e8264109dac1be0d405c01f00f1fc0f907a03a01cc0e105b7f83841b80d40680282aa005c014009aa801f0078013501a00a904f82475016e09f0488213501760b70500274133a80bb05b8274133a80b7050027c109fe0d404f826411c0848003fc1c80d405bdd007f83f41dc0e406a007af8140081018ef028ff03d01b80b005702300f806e016f407203501980c805e02e0165a80af04f8274109dc0de05802bc14009f0426a02ec14009f0427d02f01760b704d00eb6c14009d04a02336014009904a0234115c08d5e16004001840b8050010007ee816e0b005782b011c087ed60e4070837817c0af03e81ec077c80bb05802bc15a08ee407083501a2084ff07202bc15a084e405b82c015e084dd06d0274132088d600cc064001758197417c0a004f82775884d816c05a02c80f80700370194e807c03c01d80c805401a8003f81e40e805701f008003e0190076ec2aa04780bc03e010007c03200e8800c00400110070016e8036014009e04a00dc02f0007f03e41aa0b6054f282e01600a904476b08081f80f9fc0f006603200fc070,0x123b11e41198115c111d10d3107a10230fd70fa80f420eec0eb00e740e450dee0dbf0d830d370cee0cb20c690c1d0bc70b7e0b4c0b1a0ade0aa20a590a1d09e10998095b090208d308bf085007ed07b1075b071f06d6069a065105de0588051504cc04900454041803dc03aa035e02eb0294021701a4015a010100b7007b00490000)) else (if page < 24 then (0x1dc0d406802f814009f048f7039015e0ad04f8213811abc0c205a02c8067811974aa814e037014003e01b00bf202ec15e0ad04ff282f01700b204e0262c00fd07c82000c205e0280083d01640ad05482539416e0b005782a7941600a904c8247c01c007003501980c1780bb05902bc15409a01d73f08083f80fc07c03c7e83901bc0d4068032415e0ac05002741320900426482dc15e099043c700da06102680f004001d00a6b108f04700c203e01d808003e01d00765d0bf03f81f80f007202000e006e01f6b032e83e416e0a90500274133ac0cba0e105b82bc14009d04cd5507803540e1bc0d405d828013e08e04272032c1740b005782b0152084d505d027813a091ba016102800c005a02000e8046800dc06002900f8064028011ea05b82bc14e08ad005682a013a098048f2035019a0cb05f02dc108036fd07c82f01760b70568264075fa0db05e02ec16e09d01d7d02ec16e09acbc5f905f02bc13e03a01b5d006a02f810801e00e76b077035017c0bb03f01f32e00e805c01e00e57821407f8d8aa80ae04f003c0092803280e0060029004780330190070032d7827c12208c0446362fc82ec14c09601b76b35819742000f907781f00f1dac1fe0ee07203781a80be03e6b007281575410b7e04001fc0d605e01f00effc1fa0f007202bc1097804001e40d005501c6802480e0060029012008002200ec680ec05d82b414802ef006a82b00e002c8003fc1f20e505bdf02c015e0a604201f80e1fa0f907503635819742200300148080032011007554088013406002d0100044009740134099016804401bfe0fd07083501980bc04efe03801a80cc05e028013a0940467e83841a80d005e0277581978ba208e01d00b8059dc0bb05782b4075dac1920b803f81f00ee037,0x143913e3139a134e12db129f125611f211b6117a113e10f5109f10530faf0f730f0f0e8f0e0f0da90d430d110cbb0c580c1c0bb60b540b180acf0a6c0a0909b30984092b08df08860847082507d9078f0753071706cb066505ff05da05c5056e052504db046c042003e403a70351032202af024901fd01a7013700ee009500590000) else (0x6b831c17c0b805b82c814e036fd07083781a80bc04ec001fe0e406a02ec15f7e01fa0af01600a0031c081c005f00ff0235819742c00fe070020004001f00ee5e31a83b815e0ad01d76a32e85c0100071032014006002dd600850288047580354098048e406f03501a00bb05b82bc13a084d6065d0bc01f40f206102f00b4052020e406f03501a00be05d82dc15e09d04200e806d7c09602000fa07902680c005a029ba05550780144023aa0b80540280132090be05e02ec16e0aa04d6b032e82f81600af056fe82bc15a0a904cd5405f02ec16e0ad042007c03a01b0025b82bc13e099e046af08f015007c03b010007c03a00eaa811002800c005202000e80475819742c008003c81840bc04c01070235819742c008003081780a002000e8047811ac0cba160070020004001d008d5408f017807c037010007c014004d6065d0b002000f2071030817804001de046af2aa04780a803e010007c03200e0026482e01600a9053026412d0007c83941c0098d6216007e83e410006102800835885801f80e0040014004001dbe05b82c015e0a9b705782a413fd00e046af0bf03c010007f032015007c03bd0056826412208ed405d82bc14009f04cf703901760b00578238109f20e405f02ec16e0af0530213811bb4cba16007002000400198003f41ca0e005e0273781a80af04f8264109fe0e405d82c015e084f605d82dc14c036d600cc0640144023ac0cba0cc05802a412208cf006603200fe07002fec307f03c01c009e038017f2e97401c0060017803fc01c006f03000be000e206e02680c005a02400eeb10b802000e206e02800b4053600ad05002741239701600af05680e806dbe0d405f02f01760b805beb132f174417e0a803f81f40e206e03201780a8050cbe17004001f40e206401855507802140e1c08d5e16004001840a002000e806757955023c11807f00ec07002000f8064014004aa811e08c02d80a8038014808003e01d00d8067c010a0700260123901bc0dd066831815e084,0x16d71674162b15e11595156314e31497142413f213c0135012d0123911c81189114010f710ab106f0fef0fc00f400eda0e670dda0d670cf40c740be70b910b540aee0a880a4c0a1d09900954090b08b5085207ec07a20759071006d40695063c05f3059a054e051204af0449040d03c1036b02c4026b023901c6012c009200560000))) else (if page < 27 then (if page < 26 then (0x5f82aa04401580a80280080023c08d6065d07001f40f201d00cf703901c20d406802ec13a0990427203841a80d005d82dc15e09d04255402680ec06202d00e8064022009aa805001d80dc06002d0148080022004aa811003080c005202000e804758197410007d03c818404001d00ceb032e9740aa811004f02701200300100074023ac4aa811e03f80f806e02000f8074023c08d5e5d008f027813805602a00dc04000ed6216008f03e010006101f00ec04001f008fc03801a80cd05d82a414009d04c82135819740fa079030817803a019d6065d03f81e40c203700f806758997c2c008003e81840bc05001065f2aa044006002000e8047811ac0cba554040018407c037018008003e011cbe0fe07e038010003e0107d02680b4052020008803aaa044009a0200088038010006e046af2aa04780c205401f00dc04001f00880132f83f81f00e4070035010003e0106b032e85801f80e004001840bc02000cf0232e955010007f03e81b80bc05001d808003e00ed6065d04001f40f206102f00b4052020d6265f072035010007f03c818407c020f906682ec1500a004e82641200848003f81b80c205702800ec04001f008df82e802a013009003080f806e03000f80475017c0af050027c135f20ee05782b415209d0427403811abc2fc0d404001fc0f206402a00faec16e0b005782a7b51974aa8080038814006002d0100047581974aa811001800b4040011aa812c09404780bc03e01e00e006002d014809004001f00255408801400600200088022aa04780bc03e010007c01c00d004d5408f0178076037010007c0095f823c05e01f00ec06e02000f80440091e02b80f806e02000f80478185f82e008003f81c40c205001f00ec06e030e046b032e85801000790308083e01c00b8050026410bdc0e105802bc13e084e105d82bc13e084e0465d08e04600f203c01d80e004001d00c8044011ac4ba011e08802780c203e018008003a011e046af0b002000fa079030814004001fe0465d2aa05fc0dc05e02800f804001f00765d2bf04780c203e01d80dc04001f008d5408f01fc07c037010007c03a01100273f35785f81fc0f004001c00c805401f00efb51abc2fc08003f81900a803e01deb004281300919741aa04c0247e835019209f04e8264109c08d6065d2aa02000c20500180080032011ba00fd04e8230110018d6065d2aa044006002000c804401d7403b01b807c03a0198003fc1f40d405f02bf1a03841a80b7057827c13a01c,0x1c431bdd1b771b071a971a2419a4193e18cb183117b117241697161a15b4154e14db148213e8138f133a12d4123a11c7114710a010200fa00f300eb30e260ddd0d870cfa0cbe0c3e0bd80b170abe0a4b09e50965090e0874080e07c5077c07400699060c058c04ff047f03ff037202ff02cd029b024501b8016c00f900b000660000) else (0x6a02ec13e09904755409703800dc06001f00c005e02d014803b9015e0ad01fe362fc83841780b001b00ba000fd07582c015a0a904e0240109ca0b00568270121fe0b005782b413809004255403f81e40e407103701900bc05402800f8076030014ff82f01700b00507563819ac0cba17003f81f40e206e02800c3f41f20be05c02c3581974aa8110018008003a01100763405c028013e02e0167203781a00be05b02c015e084ed66b032e83f81f80f803700ec06f8d01700a001b00b8059aa0b60500278133c08d6065d2e815501fc09e037014007c03000e804401d974aa80fe07e03c01c808003801b80a003e010007c01d8d8ba20b705000b8059ac0cba0b004c8247fc15a099048c001fa0f907a03b81c00de066827411dfa0a904f8274132084d5e1700b003801000710370140092030016808003f5f8aa80f906682ec1700a004e82641080048003f41f20f407203801bc0db068033415e084f907083701a80d00507403811abcaa80d404001fc0f206402a00f804001f00c80135782640e206102f014009a02d014808003b0007f83901a80b7057f7036c1a00c605d828013a094048823a000fa074028813407803001680a7811abcaa813703c80f806e02000f80640090007f03e41920c705b4001fc0fd07a03341740b00568247811974aa80e406a02f81760b7056827813808402a00e806c01f00c805c009c08cba55408881b80bc05001f008003e0110077e03e41c00d405e02a014009d04c8240118084ba00d405f027c108021008d5408801c40c20290100074023ac4cbe07903881900c20540180082bf05840bc05001f00ec06e030010007c023d58e0617004001f40e205001800a7b81ce0de06803241780b005682a411c084e406f03501a00b005782b41520990424700da05b026808003a01ad6265f0b802000f207103700c35895501f008003881840bc030016808003e011d6217003c81c40c2030016e582b013808d0426b132f85801a8080030815004001dcbe17e04001fc07601fff07c83841a80bb057eb12aa047810807f02a00dc04001f002554088014006002d0100064023ac410007f03c81c40d806802c00f8076030016c400a0020008803800b4409a03001680a404001d00a5d004e026007e03801800b404001f00880223e07f03081780b604d01d807e2004d010007402200e0047903380f807003001780a404800ed6065d08882000fa07901800b4052011,0x1bab1b6f1ae21ab31a5a19e919ad195718a3186717da179e172b16df167c160915bd158114cd141913cd138e135f12e1129811f1116410cc10830fc20f350eeb0e6e0dfe0d710d270cb60bc10b270a900a3709d1095e08d1085e07d407570700069a060005a7056b04f804ac046303e3037d02e30299023701aa014600ef00800000)) else (if page < 28 then (0xaa806000c580264122085e406a03401600990488212e803801a80cc04a023011001c00c7203501a00b004c824411d0007f83f01f00e405802bc11c084d5e55408f03800c005e02a00f804001f00e8038009dc0e406f03501a00c805f02f01760b805b82b815008401b72035016009d0488238109dac2020fe07e03c01c80e006a02a413a09904201fc0dc05e01d80defc02b0120071018fe83e41c80d405b82a413a0848003e41e80d706482a7f41f20e406a02ec15a09d04265f2aa05c40dc05e018008002200eff07c83901a80afcbc5f907083781a00ba05b02000fe07d03c80fa000e4070835013a084fd07c835013a099afc55407e03e41c00d405d82bc15809d04c8240108004d6065d0bf81f40f203001680a4048011afc13a08f02e80bc03e01d80dc05a01f00d0038009f20e406a02fc15c09d04c82441090107e03e01e00e005ff6b35819742000fd07c835017e0ae0548267b583f41f20ee07203781a80cd05f826411df80f907203801a80ad0540274132090d505f82b413a0990486a82b013a099fc07c83901c00ad054028013a0990480213e01c00be05b82b414009d04cf6b07f83901a80be03e72038417c0af04e8267f81f00e407082f81780bb05b82bc1380990427f03e41c209994019c09203001480980238d017c0bc04c80b8021ab8c680990170043fc1fa0f007002bc139ac0cba0af04c8247581974aa812c05f02bc10007d03881b806002d0148077b583f81fa0f907703901a80cd04c823bf41f60f905d8267b5834419a07c03c4001fc0fd07c83b81c80d406803341740990476b032e83fc1c20be057ff03e81c40dc05001e00b405200ce505782a413009004265f2aa039017c0af04201fc0fa07103700c005a02900ef203841a80be05802bc1099701fc0e407082bc14809c04c81fc07e01fd505f02bc14009e04c8212fc03501400990140042fc02c4050010ff07082bc13ff80fb07203781ba0d406302bc138084d505802bc14009e04cf082ec1700b0057fe838415e099d6217007f03e00e205001800b758197413c09901700780219742f00f005d02c415008003f81f40f207001800b805a010fe07c03901bc0d4068033417c0bb05c02dc15e084ff07203841a80bb,0x1964193f191018ba184717f1178016d9161b15c514ea14ab144813fe139b132812ec1252120811cc111810980ff10f810f370eaa0e1d0da00d570d280c9e0c3b0bef0ba60b0f0ae00a890a3d09fe09b5097608c20842080607c7072f06e30674062b057705210494043e03f203c00391031402cb028f026001fa01a100e0003c0000) else (0xaa810107802b810807103000c005f7e01c80d405000a00215502020fc07802b810807103000beaa04041fe0f005702100e2060017d5408083c01c20ae0420182aa04041e00ae05682100c15501fc0f807803901a00c905f02e016e0b205702a012208400f806402e004d6065d07c83781900b005682a41300900470213c01c00d105802b4152090d405f02ec16e0b005682a41090107003341600ae054824410806000fc700b604d0100074017fe0ad05482835783800f206002d015007c038010007c0320140075d02aa03781a80be050027c10805001c00c0022008cba0fe07801bf2e97e0aa80fe07e03e01e00a804f024010003000cf6b32e85f82f817007f03e01e008003e81b80cc05e0280120060029f807803781a80d006402c015a0a904c0240109fc0f0070835015c0ad0500260122084,0x9ac093908ed087a080707ae0755066005c60570050d048f04450416036f02c8029601ef0114007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1812 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6060 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020001000000000000000040000000001000020001000000000001800000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6061 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6061 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6061 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6061 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6061 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6061 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6061 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6061 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6061 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6061 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6061 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6061 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6061 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6061 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6061 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6061 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6061 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6061 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6061 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6061 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6061 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6061 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6061 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6061 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6061 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6061 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6061 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6061 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 20, refAt (1792+i.val)<6061 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1812) : refAt i<6061 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6061, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1812) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6061, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1812
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3570026c0134012301ab0048c0234012302a10048c0244012b0b5f004ac2d64012b0bfd0304402460b86009181cc802460796009184fb8024612e60091849280246124e00918619802461636009181b48024606ca009183778024613f6009184f880246051a009181698024605260091815f8024606c2009181ae8024606b2009184fe8024613f2009180cc802460b620091834380246190a00918114802461bde00918106802460bee00918657802460102009180438024600fa0091803d8024603460091817b8024601fa009182098024617d60091851980246034e0091808880246006e03e48046c06ac011b0b1b0046c21b4011b0b1d0046c2504011b09df0046c3594011b0af90304401360b86004d81cc801360796004d81b48013606ca004d81b08013606ba004d81ac8013613ee004d83d7801360dc6004d84fe8013613f2004d84b9801361bfe004d80cc801360502004d8026802360b62008d804880236169a008d863b802360542008d80468025610da009586f0802561282009586e08025613be0095814f80256093a0095815e80256012a009780ea8025e0fb2009784dd8025e012e009f84488027e16c2009f858d83592012f05c3004bc0e64012f03cb004bc0da4012f0365004bc0d84012f035d004bc0d64012f020d004bc17dc19b1009582e1802560732009581e58025606d2009581b28025606c2009581ae8025612e6009581408025613ee009584368025613be0095824e8025613fa009584a0802561bc2009581ac802560b620095863b80256124e00958492802561a860095863d80256159600958146802560dda009586fa80256080e0095841080256039609288026c170c009b03990026c0f2c009b03690026c0d94009b03610026c0d74009b03590026c27dc009b09270026c25cc009b09250026c27f4009b09f90026c37fc009b01990026c2d7c009b0b590026c215c009b0bfd0026c246c009b0b6d0026c1274009b07090026c0834009b0ab70026c09b4009b02b90026c0b8c009b004d004ac004c012b0c53004ac272c012b0995004ac1344012b0039004ac26ec012b08ed021a402460b86009181cc802460796009184fd8024613e2009181b48024606ca009181b08024606ba009181ac802460502009184fb80246124e009184b980246124a009184fe802461bfe009182d880246011a00918048802561122009586f78025618660095858d8025604520095814980256190a028c8048c170c012303990048c0f2c012309f90048c0da4012303650048c0d840123035d0048c0d64012305b10048c2d34012309fb0048c27c4012309fd0048c29ac012309f70048c25cc012302ad0048c37fc012301990048c0834012305f70048c2adc012309dd0048c00a40123003d0048c017401230b0d0048c06b40123008f0048c1bc4012300930048c277c012302930048c22340123049d0048c1c24012303150048c0b5c012302bd0048c1144012301a30048c30c4012301710048c2b040123029f0048c065c012303950048c027c091d008d82e1802360732008d81e58023606d2008d81b28023606c2008d81ae8023606b2008d82d8802360502008d84b980236124a008d84fe8023613ee008d86ff802360332008d8136802361056008d86bd80236159a008d84e9802360526008d84f9802360d0e008d8642802360452008d86f780236041a008d82fb802361342008d801e826c200df006b0037c170c00df0e1f0037c0e6400df03cb0037c0da400df03650037c0d8400df035d0037c0d6400df05b10037c31dc00df09f70037c1ebc00df06e30037c27f400df0a6b0037c27e400df09db0037c387400df026d0037c306c00df01d50037c37fc00df01990037c219400df08610037c370400df029f0037c0bec00df02e50037c0b6c00df00690037c083400df05f70037c2adc00df06630037c277400df02290037c00f400df01150037c199c00df05bd0037c023400df028d0037c0a4c00df088d0037c0c5400df07b10037c1a7400df03850037c061400df07b50037c143c00df01970222401a61c3e00698035801a60b86006981cc801a60796006984fe801a613ee00698430801a610de00698234801a6053e006983d7801a60dc600698432801a61b820069817d801a60736006986ff801a605b60069870e801a604da00698172801a612820069849e801a618ee00698535801a613f2006984ed801a61836006980ea801a60332006984a3801a616c2006981c7801a6068a006981a3801a600da006980d2801a6057a00698034801be147e006f83ec801be0762006f8046801be0122006f814c801be1376006f81a6801be0526006f8146801be123e006f806f801be1a7e006f8421801be062a006f8446801be1242006f8383801be076a006f8235801be0746006f81dc801be0f62006f81d6801be06a2006f820b801be070a006f81de801be015e03b28036c065400db08610036c0a7c00db05c30036c0e6400db03cb0036c27dc00db07af0036c1b8c00db08650036c27f400db0dc10036c0bec00db03690036c0d9400db03610036c0d7400db01d50036c098400db0d950036c389400db09510036c384c00db01a10036c08a400db07d5014e401a61bfe0069816d801a60b86006981cc801a60796006984fc801a613b60069860d801a6057a006986be801a61a0600698034801b60b2e0bea8035c387c00d704ed0035c0dac00d703670035c0d8c00d7035f0035c387400d70dff0035c388400d70e230035c234c00d70e270035c06ac00d7006d0035c01ac00df006f004ac094c012b049f004ac09bc012b0271004ac0e9c012b01f9004ac0d74012b02db004ac251c012b0361004ac0d94012b0a07004ac299c012b0a0b004ac283c012b0a11004ac3074012b0369004ac37bc012b0a5f004ac265c012b0225004ac0684012b0855004ac0ae4012b0231004ac384c012b0095004bc3834012f0df3004bc09ac012f0c23004bc1b3c012f0041004bc025c016300b10482c24141a470d230714c064c0899) (ReplayFast.packedGroup 3 0x9182db8024613ba0091805c8024600ba00918014802460332009180d48024610da0091843880246124a00918272802461742009184ef802461bc20091824e802460e120091816b80246057a009185d98024608a600918228802460a0a0091817a802460346009181ec802460122009780ea8025e1906009786a18025e18f6009781998025e07ee009780c88025e012a009783ac81e6a012b028f004ac04fc05210091822d802460b22009183b880246014a0091804e802460546009181528024607da0091805580f0a009b06d50026c170c009b0dff0026c0a04009b03990026c0f2c009b03690026c25cc009b09f70026c27f4009b03650026c249c009b03610026c0d74009b03590026c16b4009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91855b802460332009184ee8024600ba00918032802460122009780e08025e13ee009786d08025e0796009783408025e0e720097824e8025e0e120097816b8025e057a009782298025e08a20097817a8025e07c60097804b8027606ea009d84308310a012f02bd004bc0b5c012f00a5004bc196c012f05e5004bc292c012f02cd02dd4024606b2) (ReplayFast.packedGroup 0 0x24606b2009182db8024611b2009182e18024618ee))))
def a0 : List (Nat × Nat) := [(38,0xaa80f007001c00c002e), (52,0x15502020ff07802b812208403000c005e01f), (53,0x2aa04041e00ae04201c40c002f), (54,0x10107f83c01c00ae04882100e006001680a003e019), (55,0xaa810107f83c015c09e042018006002f), (70,0x17e01fe0e406a02bc108031), (72,0x2fc15501fe0f0070035015e09004201c00c2030016808003e019), (74,0x7e03e01e00b604081c00c2036)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22585cc80896093e0225813a808961bc2022585b68089616ba022586988089606ba022581398089606c20225809f833c203f3086d00fcc277c03f30ba100fcc13fc03f301f90112c27f4044b0a070112c1a04044b03610112c0dc4044b035d0112c1274044b02bd0112c0834044b03750112c1654044b02fb0112c04fc044b07c7063640836117a020d84308285a03f3086d00fcc277c03f30ba100fcc217c03f3019f00fcc249403f30de100fcc2db403f30b5d00fcc34c403f3001300fcc277403f302b900fcc00e403f3045f00fcc098c03f302a500fcc029413390119855b8046601220119842f80466033e0119843680466124a0119827f804661256011984fb80466125a0119847c8046614ce0119834080466162e011985a0804661666011981b0804661b42011986d98046606ba011983848046606e2011981ac80466093a011982db8046616da011985ae80466132a011983208046605ae0119815c804660d7a0a4a8048c21b4012304ff0048c024402330101008cc0d640233035d008cc0d8402330a07008cc299c0233094100d2404061122010184368040614d2010180d38040610e2010184928040609fe010182e1804060b620101863b80406030a0101808c8040613fa0101844f8040611f20101845780406140e0101834080406163a010186198040616360101858b8040606c201018080807e6173201f985e8807e6093601f9824c807e60dda01f985a6807e605ca01f982d7807e60a4201f98016807e6057e01f9804382c420233086d008cc0614023305b1008cc224402330925008cc13fc023305c3008cc2504023301a5008cc24ac023309f7008cc24b40233083b008cc233c02330a67008cc05c40233011900fcc2bcc03f3068100fcc0d8403f3037500fcc040403f3035d00fcc04fc03f3049f00fcc1c9c03f30c9d00fcc20d403f30d5500fcc2b8c03f302e700fcc02dc03f300bd00fcc16d403f30193024240696112201a5857c8069616360d64808cc21b402330185008cc170c023305b1008cc31dc02330891008cc27dc02330171008cc1a0402330375008cc046402010185838c806160e26018584398260a02e3092b00b8c22f402e3086100b8c299402e3093f00b8c29e4110d0119827f8046614ce011981b08046606ba01198496804661256011985798046613ee011982d8804661122011982e180466027e011985218046601560119864e8046614960119824e804660176011980508046617da011985b28046612a20119838881262020308910080c21b4020301d30080c0dc402030b030080c36cc020308db0443402ae125a00ab8495802ae15e600ab84fb802ae0b8600ab809f802ae148600ab864e802ae149600ab8081811ca0123086d0048c13fc01230ab70048c0244015709fd0055c227c015708f90055c22bc01570a070055c1a0401570b1d0055c2e84015709df0055c2c5c015703610055c2e64015703710055c0d74015703590055c1274015705f90055c16c4015705b70055c33fc01570b4d0055c02e401570cd90055c2dec01570ae50055c1654015705b50055c0dd4015708730055c2184142d0091855b8024610da0091827f8024606d6009181b38024606c6009181af8024606b6009182e180246012200ab81ae802ae06c200ab81b2802ae14ce00ab8507802ae157a00ab81b4802ae163a00ab85d0802ae13be00ab86f0802ae131200ab81b7802ae0d0200ab81b8802ae0c3200ab809f802ae013e00ab81d3802ae074a00ab82ee802ae199a00ab80d0802ae0d6600ab8055804060bf60101843980406062201018058804060416010184d580406123e01018239804060d9a0101808080466031e05168058c230c016302e50058c06cc016306290058c037c01630b890058c0464016301930227402ae027e00ab817d802ae0f8e00ab82ca802ae009609b4804fc170c013f0365004fc0da4013f04ff004fc283c013f0989004fc17e4013f05b7004fc284c013f00b9004fc32e4013f0a4d012a40246156e009184368024610e2009180e980246124a0091827f8024606b2009182fc802460b62009182db802460122009f824f8027e106a009f841c8027e18ba009f858e8027e1276009f84f18027e172a009f81ed8027e1ae6009f81b08027e1256009f84968027e15c6009f824d8027e02ce009f858b8027e0326009f82f68027e06f2009f85e58027e134a009f81838027e0606009f80198027e0dda009f824c8027e0052009f801e8027e122606948048c0d64012305b10048c16dc012308d90048c170c01230c770048c1b54012305ad0048c0d5c012305f90048c2adc0123086d0048c06a401230091004fc16d4013f009f0055c2e84015709df0055c37840157049d0055c33fc0157003d0055c0174015700b90055c0454015700b10055c07540157045b0055c0cec015701710055c0dd4015702a50055c1a04015706830055c3364015700ab00c2c26ec030b04c10519405c6057a01718306805c6015e0171804d805c6137601718314805c60152017181b8805c60d060a328058c37840163086d0058c350c01630c7b0058c02c402e3037500b8c0a3c02e3029500b8c1a0402e309f9067a402c6057a00b18306802c6015e00b181b4802c613f200b184dd802c606ca00b18314802c60dda00b1824d802c6195e02908057c170c015f06810057c3704015f013f064e4027e0b86009f82d88027e18ee009f80e98027e13ee009f83408027e013e00af8430802be160600af804e80dd2013f04ff004fc299c013f0361004fc24ac013f092d004fc2c5c013f09f7004fc1a04013f0331004fc170c013f05b1004fc31dc013f06d5004fc16b4013f0357004fc2504013f086d004fc21c4013f0c83004fc025c013f0371004fc0274013f0375004fc1a8c013f0b97004fc126c013f0471004fc1bb4013f0499004fc2e34013f0caf004fc00f41349009d84fb802760b86009d852180276027e009d852580276193a009d805c81e32012f0873004bc2314012f0db3004bc23741529) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xba7008cc27dc023305c3008cc127402330cff008cc0af40233005d008cc26440233060d05254024610e2009184368024601220119842f80466023201f98448807e610aa0648808cc02440233086d008cc2494023304ff008cc0dac02330367008cc0d8c0233035f008cc0d6c023305c3008cc2adc0233011900fcc2c7403f30ba100fcc277c03f301f90112c0d64044b03a50112c0e9c044b035d0112c0d84044b03650112c281c044b0a0f0112c2af4044b03690112c2d04044b0b330112c3784044b036f0112c2624044b05350112c1864044b013f0112c3334044b05bf0112c14dc044b005102a0407e6174201f9858e807e610be01f980cf807e610da01f98492807e609fe01f982db807e603f2) (ReplayFast.packedGroup 2 0x23309f7008cc0f2c023301c1008cc1ce402330993008cc04ec023101f981ae807e606b201f982d8807e6119e01f9841f807e6124a01f98424807e6109a01f985b2807e6160a01f9823d807e6093201f98378807e6031e01f981a0807e6004609c2808cc06a4023304ff008cc299c02330361008cc0d740233))))
def a1 : List (Nat × Nat) := [(72,0x55407f83c01c00af04201c00c2030), (75,0x4001fe0fd078038015e099), (78,0xaa80f007281f40f207003081780a0030016808003e011), (79,0xcba5d02aa03c01580a804f024010007d03801840a0030), (85,0x3c01ca07d03c81c00c205e01680a404001f), (87,0x6af0b003fc1e00e406a02f80f2070030814004001f), (88,0xfc070035014009d04a01f40f206102680c005a024), (128,0x1740aa80ff078038015e09e04882100e0061), (140,0xaa80f007282a00fe07903801840a0030016808002200e), (184,0x3fc1f20e506a02f8160091), (194,0x174017c0af04f02440c2021), (210,0x3901bc0d405f02bc122084), (252,0x31a15501ca0af054827810807f03080c0022004), (262,0xff07c83c01aa0a8)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e300c0c09cc030305af00c0c060404eb02750146c0754051b033b0146c116c051b01bb0146c06e4051b02810146c16d4051b09c10146c1f3c051b03110146c2514051b0309059440a06125e0281832a826ea04eb0927013ac0a0404eb087301374060611860181836b806060d5e018181b48060606ca018181b08060606ba0181824e80606057a0181827f80606156e018182fc806060b6e018181128060600ba0181801e8060613fa018184fc806060352018182d88060611b2018182e18060618ee0181836a806060b5a018181ab80606012201818492806060686018181528060604ea018180c080a3603aa028d846e80a360622028d86ec80a360e82028d80478126a04e702bd0139c0da404e703650139c0d8404e702e30139c004c04e705550139c115404e701a70139c0be404e70ad50139c09cc051b01a30146c015c051b09f301ec40a06118a0281837180a060d06028181b080a0606ba0281824e80a06057a0281827f80a06156e028182db80a06044a0281803280a0600ba0281801e80a0600520281801c80a060b620281846c80a060b860281863b80a060b6a0281838480a0605ae028183f480a06161a0281822880a060b5e028180d180a060502028d845e80a360302028d819a80a360d62028d813080a361aa60b008140c06b4050308c50140c0a9c0503008f0140c1bc4050302950140c2234050303150140c2f0c05030ac1034e409d60dae02758357809d606d2027581b2809d606c2027581ae809d6093a0275815e809d609fe027582fc809d60b6e02758112809d600ca0275802e809d6007a0275801c809d60b62027581a1809d6054a0275845e809d6030202758137809d60b5e02758171809d600260275853f809d60aaa0275822a809d60936027580d3809d605f20275856a809d604e602758423809d6034603d88139c36e404e709bb0139c1d1404e70be10139c00ac04e702c902b0409be1186026f846e82a520303036100c0c0d740303049d00c0c16dc030305b100c0c2364030305b500c0c1c24030302d700c0c195c03030b0d00c0c1144030302f500c0c023c030306f100c0c024c030301a300c0c0e340303049b00c0c0604184d026b8026809ae0122026b855b809ae0232026b82fc809ae0b62026b82e1809ae18ee026b8129809ae0352026b82db809ae11b2026b836a809ae0b5a026b81ab809ae124e026b8492809ae09fe026b8340809ae06e6026b8135809be109a026f84ef809be1866026f80d6809be04da026f80e8809be0272026f8138809be06c2026f824d809be13e6026f83a3809be1a56026f8137809ce0b5e027384ea809ce1b8e05b48138c38241ab5026f809c809be0daa026f82d6809be06ae026f866e809be0936026f83a3809be1a56026f82d7809be13aa026f8575809be0676026f8461809be0b6a026f84e0809be0372026f80dd809be12ae026f8188809be0a12026f8452809be02a60b288136c249404db0b650136c0dd404db08bd0136c249c04db095d0136c0dc404db0b070136c231404db03350136c1ac404db02610136c2a5404db08a50136c354c04db0dad0204409ae0d02026b81ba809ae0122026b81b9809ae0352026b82e1809ae0b62026b863b809ae0b6e026b82fc809ae156e026b827f809ae044a026b805c809ae04c6026b80e8809ae1286026b809c809ae13aa026b82d7809ae15d6026b819d809ae0b6a026b84e0809ae1186026b8188809ae0372026b80dd809ae1b8e026b8699809ae0a1a026b80a982ca204c703750131c22f404c709270131c249404c7095d0131c0dc404c70a170131c231404c703350131c1ac404c70a950131c098404c708a50131c354c04c70dad020440986117a02618462809860d620261819a80986150e02618400809861172026184208098611d6040a8129c16dc04a709270129c249404a702530130c213404c309df0130c2d9404c30c330130c098404c703690131c27e404c703650131c0d8404c7049b0131c27cc04c70cb10131c00f404c70b8f0131c13ac1375026180d68098611b20261827f809860d02026181148098606e60261865c809860aa6026184d2809861352026181b0809860936026186598098609e2026184f980986010207608129c16dc04a708d90129c13fc04a702250129c017404a700650129c02e404a701150129c08a404a703690129c0d9404a703610129c0d7404a7049d0129c0af404a7060d0129c26ec04a706290129c06a404a705b70129c08c404a706830129c005c04a7033b0129c116c04a700a90129c026c14650017800b8094e03660253815e8094e0352025380ea8094e0276025380538094e05520253836e8094e0672025384628094e0376025384768094e0da2025382708094e0636025381668094e152a025384ce82702046301b30118c0734046305b70118c1f7c046303710118c0cec0463045b0118c1b24046308c50118c06ec046300a50118c16bc046309c10118c16d4046303110286408a6039a022982e1808a60d02022983ef807e2044b01a90112c33fc044b0cb90112c0d8406b901f9801e807e6017201f98575807e6067601f980dc807e6014a01f9825e807e60b6a01f98056807e605de01f982d7807e6088a01f980cb82b1202330ab7008cc013402330091008cc13fc0233092b008cc24b40233083b008cc233c02330a67008cc2c0402330b17008cc0d840233035d008cc0d64023305f9008cc16c4023305b7008cc2364023301f9008cc0464044b049f0112c26b4044b08350112c2b8c044b062d0112c35d4044b01930112c0544044b049b0112c2694044b03790112c023c044b003d0112c00cc09710119827f8046614ce011981b08046606ba011982e180466174e011984fb804661312011983408046611f2011980d48046619fe0119805c804660232022580bd80896138e0225809c80896130a0a4a80bdc0dd402f7083b00bdc23e402f7092b00bdc0cc402f7037100bdc257402f70a0500bdc231402f70b9300bdc2dfc02f70c2d00bdc05ec0d4d) (ReplayFast.packedGroup 3 0x18182e18060618ee01818026806060bf20181808c80606124e0181855b80606124a0181827f80606044a0181824e8060600ba018180328060601720181815e806060302025381728094e19b2025384dd8094e15ca025382e78094e110a025382da8094e098a025385ce8094e0346025383758094e07b2025380d38094e08aa025385c68094e001e0253818680de2030304ff00c0c2adc0303004d00c0c17e4030305b700c0c0894030300b900c0c01940303005d00c0c00e40303026b00c0c0da40303036500c0c0d840303035d00c0c12740303011900c0c25b4030304ad00c0c27f4030309f900c0c0244030305b100c0c170c03030c7700c0c094c0303092700c0c24940303026300c0c1a0c0303))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7700c0c16dc0303004d00c0c17e40303011900c0c249c03030ab700c0c24940303026b00c0c0da4030309f900c0c0d940303036100c0c060404a7084d0129c277c04a70c330129c27cc04a7049b0129c1cfc04a7003d0129c2e3c04a704eb04dd4060604d6018181b48060606ca018181b08060606ba018184fc806060b6e018182d88060611b2) (ReplayFast.packedGroup 0 0x30305c300c0c16c40303))))
def a2 : List (Nat × Nat) := [(11,0x2e805802580fe078039015e08103e01e40e006102f014009a03001680a4040011), (140,0x15501e00e507002bc13c09004201c006002e), (189,0x76b07283800f8078), (192,0x2e815501e00e0057827812008403800c005c02d), (252,0x70235797402220fe04001e40c205e028008003e00e), (274,0x6b02aa044015005001800b4040011), (276,0x6af2e804441fc0f003c81c00c205e028008003e00e), (280,0x3b597402c00fe056024010807c03c81840bc05002680c004000e), (304,0x8003f41f20ee072035019208e), (305,0x3b583f81e00e407002bc15009e04802100f8078), (310,0x1dac1fc0e407002bc15209e04802100f8078), (311,0x10005c02bc13a099), (312,0x65d2aa03f81f80f007202000e005001f008003e00e), (313,0xe7c6ae2aa04b025011c07702bc11c06101800b805a029010007c03a011), (320,0x6ec357058010006102f0140040019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x910146c2af4051b036f0146c150c051b03650146c0da4051b07390146c283c051b0a570146c2834051b0a070146c2494051b036b0146c0d9c051b03630146c0d7c051b05c30146c0734051b04250146c32fc051b01270146c04a4051b02750146c0e9c051b0b850146c1ff4051b07fb0146c111c051b09ff0146c065c12bd027585ab809d6062202758461809d603520275815e809d604d60275848f809d617ca027583d5809d60a1a0275845482c6204d701cd0135c21cc04d706cd0135c0ddc04d7018f028b4097e0622025f84618097e123e025f83a78097e0f56069c8108c13fc0423035d0108c0d8404230a070108c0dac042303670108c0d8c0423008f0108c024c042302010108c2d140755020780268081e01220207827f8081e013e020781ac8081e06ba020781b08081e157a020781b78081e0a86020781b28081e06d20207839c8081e0d02020785078081e14ae020785068081e1c120207808c8081e156e020782e18081e040e021180f5808460422025f84ef8097e035a025f81298097e04da025f809c8097e0cba025f80988284a04a703650129c0da404a70a0d0129c283c04a70a070129c04ec04a701810129c04c4197d021180f58084604a6022c8103c0134040f00910103c13fc040f009f0103c0d64040f035d0103c0d84040f0abd0103c0dbc040f05430103c0d94040f03690103c1ce4040f06810103c283c040f0a570103c2834040f0a0b0103c3824040f01190103c2adc040f09250103c0dac040f03670103c0d8c040f05c30103c2d34040f02070108c277c04230b650108c06b4042303ab0108c326c0423065d0108c1d9404d9020780268081e01220207827f8081e013e020781ac8081e06ba020781b08081e157a020781b78081e0a86020781b28081e06d2020785078081e14ae020785068081e1c120207808c8081e156e020784928081e06d6020781b38081e06c6020781af8081e0b86020781d28081e04a6020781088081e0276020781038097e1952025f81d38097e170a025f80988097e1af60c948108c13fc0423035d0108c0d8404230a0b0108c2d3404230abd0108c0dbc042305430108c0d94042303690108c1a0404230a0f0108c295c04230e090108c249c04230ab70108c24940423036b0108c0d9c042303630108c170c0423020f0108c098c042301d10108c04e4042302710108c333c04230a130108c06b4042300930108c0804042303ab0108c210c04230c330108c0c5404230c310108c05b4042301630108c2fa404230ab90108c17b40423019b0108c073c042307250108c17fc03bd0207815e8081e06ba020781b08081e06ca020781b48081e0e720207827f8081e141e020785038081e0706020785068081e1416020781b58081e06ce020781b18081e0b860207809d8081e199a020786548081e04220207805e8081e0176020780988081e0182020780618081e118a020783b28081e197e020781d58081e035a020780478081e04020207818a8081e040e025f80eb8097e168a025f80ef8097e04aa025f800c8097e0022025f84d58097e0b1603d6812ac0b8c04ab0455012ac18f404ab01a7012ac1444070d020781008081e062a020784628081e111a020786088081e09fe020781b58081e06ce020781b18081e06be020781ad8081e0ec6020783f48081e040e025582a08095618ce025585e1809560e4a02558454809560d3a025582f68095602b209ce8129c024404a704ff0129c2af404a7036f0129c150c04a703650129c0da404a706810129c283c04a70a570129c2adc04a705c30129c293404a700b90129c060404a702630129c04e41425018181b28060606d20181809d806060f720c50804fc0464013f0927004fc2adc013f0925004fc0134013f05c3004fc17e4013f05b1004fc16dc013f0c77004fc0604013f009f0129c213404a709df0129c30cc04a70253012ac0da404ab09f9012ac0d9404ab0361012ac126c04ab035d012ac27cc04ab073f012ac127c04ab003d012ac20d404ab09b1012ac269404ab05b5012ac064c04ab0749012ac11e40bd90253808c8094e013e025384ef8094e035a025384928094e124e025384268094e1866025380c08094e0b6e025382d88094e11b2025382e18094e18ee025380268094e0bf20253855b8094e0122025383408094e06e6025381298095606ea025581368095603a20255809c8095604e2025581b0809560936025581ae809560e8e0255824f80956198205ae8129c1a0404a703730129c06b404a708d90129c13fc04a705c30129c08a404a7013b0129c269404a70cb50129c32cc04a700bf0129c049c04a70ca90129c2bac04a703610129c126c04a704bd0129c1df413e5009f80c08027e0b86009f82d88027e18ee009f82db8027e009a009f82fc8027e0232009f84938027e156e009f84928027e013e025381b48094e13f2025381b28094e06c2025381ae8094e135a0253824e8094e18660253858d8094e09360253824c8094e0e7e0253801e8094e13360253837d826ea013f0181004fc16dc013f05b1004fc2364013f004d004fc17e4013f0119004fc2adc013f0091004fc1a04013f0373004fc094c013f0375004fc098c013f01d1004fc04e4013f0255004fc027c04bf0d7b01384095603a2025582db80956124e025584928095606c2025581ae80956135a0255824f8095618660255858d8095613a6025586bd8095609360255824c809560e8e02558662809560b5e025586e48372a04a7004d0129c024404a706810129c0dcc04a708d90129c170c04a70c770129c1b5404a705ad0129c0d5c04a704ff0129c073404a702290129c04ec04a709a50129c32d404a701930129c095404a70a4d0129c33cc04a700050129c094c04bf0361012fc16bc04bf05b5012fc109404bf09ad051340956124a0255827f809560b860255812a8097e093a025f841c8097e1642025f86bd8097e06ba025f858d8097e04be026b81b0809ae04ba026b8695832a204a7018f0129c33cc04a700050129c32240b5d) (ReplayFast.packedGroup 4 0x6784398019e04de006780488019e039a006782128019e03aa006781888019e03d60067827f8019e06ba006781b08019e157a006781b78019e0a86006781b28019e06d20067839c8019e141a006785078019e1416006785038019e06d6006781b38019e06c6006782e18019e03520067815e8019e04ea006780948019e00ce020f865f8083e041e0211811c808460eae021180458084606f2021181d58084606020211812f80846080206cc8107c21cc041f026f0107c0754041f04ff0107c281c041f0b570107c0c44041f01eb0107c230c041f0b450107c2974041f02370107c01fc041f07c10107c1eec041f023b0107c1434041f0be50107c22a41631020b827f8082e06d6020b81b38082e06c6020b81af8082e013e020b81d28082e06b6020b80268082e040e020b83598082e1186020b80d08082e0122020b81ac8082e06ba020b81b08082e157a020b81b78082e0a86020b81b28082e06d2020b839c8082e0d02020b85068082e141e020b85038082e1c12020b808c8082e124e020b80258082e0bf6020b81088082e051a020b81078082e04c6020b86ed8082e0cba020b86e28082e1a66020b80958082e074e020b82ee8082e0326020b81728082e0c66020b822a8082e089e020b810580a3e034e028f817c80a3e038e028f851280a3e1992028f81be80a3e0b820a708146c21cc051b026f0146c0754051b03110146c13fc051b03590146c0d74051b03610146c282c051b0b4d0146c0134051b))
def a3 : List (Nat × Nat) := [(51,0x2fc95501e00e407002bc1500a004f027413209004201e40e006101800b405201e), (79,0x1740aa80f007002bc13c09004201c006002e), (192,0xe046b032e85800fe0790308178040011), (259,0x15501e00e0057827812008403800c005c020), (261,0x2aa03c01c00af054027812008403800c005c01f), (297,0x1d00e046b032e81fc0f206102f00f8040011), (298,0x70236c84b017c0bc05d82c810006102800e806002d012007c03a00c), (303,0x1fa0d406482dc1580a004e8264120084), (309,0x68832e84a01c00d4064028013209403c80c0052024), (314,0x68832e84a01fa0e4070035015e0a004e826412008403c80c005a029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3410147c1a7c051f017b0147c2954051f0b4d0147c1264051f06f10147c008c051f065d0147c049c1475028d849280a3616ca028d844880a36124e028d861980a36040e028d814680a3e06c2028f824d80a3e06ba028f824c80a3e06b2028f82da80a3e190a028f82d780a3e17a20dee8146c277c051b01ad0146c2494051b0b650146c2244051b09270146c30cc051b06a50146c2124051b05c30146c31dc051b04ff0146c0d94051b0e090146c281c051b0a0b0146c283c051b0abd0146c2834051b0a190146c0da4051b0af90146c297c051b0b4d0146c0dbc051b06810146c1ce4051b08e90146c239c051b0c9b0146c150c051b06190146c1974051b0b550146c0dc4051b03350146c0984051b07370146c2cd4051b0bd30146c352c051b08b90146c1b2c0d39023d804f808f60b86023d863b808f6009a023d827f808f6047a028d80e080a361256028d84fb80a36125a028d847c80a3611ee028d846780a3614ce028d85d380a360992028d834080a360e72028d858080a36162e028d857980a3606c2028d834f80a3602f6028d81ba80a3614aa028d81ae80a360272028d845e80a3606b2028d824e80a36051e028d84c180a36051a0291823580a460b5e029182da80a460e8e0291815c80a4605ae0291860480a460936029183ce80a4601760291805f80a4612420c048147c2d34051f03610147c06b4051f08470147c27cc051f065d0147c126c051f0127038540a3606c2028d81ae80a3606b2028d80ca80a361306028d86db80a360b5e028d842180a360e8e049a811ec2244047b0925011ec249c047b0c33011ec2c6c047b0207011ec08f4051b03610146c126c051b035d0146c1264051b03590146c16d4051b0c850146c16bc051b0bd106f7408f6040e023d8352808f609fe023d81b5808f606ce023d82e1808f606ca023d8704808f6140e023d8505808f6157a023d850c808f606d2023d86f7808f6169a023d81b7808f60d02023d8235808f60a86023d830c808f60232023d80e8808f60272023d8138808f6199e023d81cf81bc2023308bd008cc257402330371008cc231402330335008cc098402330b35008cc0c7402330d39051f4027e0b86009f863b8027e1122009f80268027e09fe009f80e68027e013e011981ac804660232023d80e0808f61256023d84fb808f6125a023d847c808f614ce023d85d3808f60d02023d839c808f61602023d858b808f615e6023d81b0808f60fbe023d8107808f60422023d82da808f607de023d86a3808f60932023d8047808f6111a023d824d808f61306023d8421808f6062a0bf48108c21cc0423087501054083e169a020f81b08083e035a020f84238083e13e6020f865f8083e0936020f809381c2a041708870105c20c4041708c502124046611220119849280466124e011986198046616360119808c8082e06c2020b824d8082e0932020b81038082e0b6a020b86428082e0b5e020b85e8837ba040f08750103c357c040f0af906fb40466039a0119827f804660b86011981b2804661aae011985038046614160119850780466157a011985068046606d2011982da8046606de01198340804660e72011982a1804660fbe01198671804661a8e0119804780a2a013f0925004fc13fc013f036b004fc0d9c013f0363004fc170c013f035d004fc0d84013f0e09004fc299c013f0a0b004fc2af4013f0a19004fc249c013f0c33004fc2c6c013f0b4d004fc0dbc013f039f004fc0eac013f0543004fc023c013f0c9b03b24019e009a006780488019e124a0067836a8019e09fe006781b58019e06ce006781b18019e06be006781ad8019e0b860067808c8019e124e0067804f8019e06b2006781ae8019e06c2006781b28019e1c12006785038019e1416006785078019e157a006785068019e06d20067852b8019e06de006783408019e0e72006782a18019e040e006780d08019e0d66006784618019e00ce020b84248082e109a020b84ef8082e16ca020b854a8082e1866020b80d68082e0756020b80ea8082e073e020b861c8082e057e020b80968082e0416020f82d48083e03d6020f80288083e07ba020f86f68083e03a2020f86ed8083e04da020f816a8083e01ea020f835b8083e0912020f80cb8083e0682020f80a48244a041705c30105c0d640417035d0105c0d84041703650105c0da4041707390105c13fc04170abd0105c0dbc041705430105c283c0417036b0105c0d9c041703630105c0d7c0417035b0105c1acc041708c30105c0684041708490105c2a54041701d50105c2494041709270105c213404170c330105c0e7c04170a0d0105c277c041701ad0105c30e40417012f0105c04b404170b650105c0eac041706810105c295c04170a070105c38240417004b0105c17ec04170ded0105c074404170c5b0105c09b4041703a70105c1da4041702dd0105c2dcc15a50067827f8019e06d6006781b38019e06c6006781af8019e06b6006780268019e040e006783598019e1186006780d08019e01220067804f8019e06b2006781ae8019e06c20067855e8019e06de006782a18019e06ca006781b48019e0d02006785058019e140e0067808c8019e156e0067836a8019e074a006781058019e0b52006780f58019e06ae006784ca8019e00a2006781ee8019e00ce020f81218083e04c6020f86ed8083e1b8a020f86998083e1bb2020f81d38083e0bba020f811c8083e0a16020f811e8083e136a020f8004819ba00cf04ff0033c0dac00cf03670033c0d8c00cf035f0033c0d6c00cf004d0033c081c00cf06b30033c1b5400cf020b0033c16a400cf01eb0033c014400cf03dd0033c21cc00cf026f0033c075400cf03110033c027c00cf03a50033c068400cf03590033c0d7400cf03610033c0d9400cf03690033c1a0400cf00910033c283c00cf0a570033c382400cf01190033c249400cf01cd0033c0b6400cf04250033c019c041f03a70107c2e14041f0d590107c35ec041f07fb0107c08dc041f09ff0107c0afc041f095f0107c065c0d6d) (ReplayFast.packedGroup 4 0x19e009a006780488019e124a0067827f8019e06d6006781b38019e06c6006781af8019e06b60067803380a3e1122028f802480a3e0b62028f812380a3e06b2028f81ae80a3e06c2028f81b280a3e1aae028f870480a3e140e028f853380a3e1432028f81b480a3e042e028f857c80a3e1bde028f849380a3e1866028f858d80a3e047a028f834080a3e0a72028f823580a3e0d4a028f811c80a3e046e028f804580a3e013e028f812180a3e117a028f814680a3e048a028f85aa80a3e12ba028f808c80a3e118a028f819a80a3e04c2028f839b80a3e17a6028f859a80a3e1172028f86a580a3e0d96069c8146c2394051b00b702b44027e11ca009f809d8027e014a009f807a81be20093004d0024c13fc0093036b0024c0d9c009303630024c0d7c0093035b0024c027c009300490146c08f4051b0a670146c0d84051b035d0146c0d64051b01850146c16d4051b07190146c223c051b08470146c21cc051b08c30146c0c44051b06a5055a408f61122023d8492808f6124e023d8619808f61636023d8103808f60b96023d85e8837ba013f0891004fc2494013f004d004fc13fc013f05c3004fc027c047b023d0146c2124051b0b650146c0a34051f01c10147c24ac051f083f0147c27dc051f092d0147c23e4051f08cf0147c299c051f0ba70147c11ec051f04c90147c1a04051f07390147c2c04051f0b170147c0d84051f))
def a4 : List (Nat × Nat) := [(36,0x15501fc0f007002bc13c09104201c005c01f), (51,0x554078038015e09e04201c006002e), (79,0x7f03c81b80c205001f00dc03a019), (140,0x1dac1fc0f907703901a80ba05902c015009404882380f8078), (259,0x7202d816009e04c824411c084), (261,0x7f03e01e00e005f02e01600a0), (263,0xe807023579970aa80d405f82bc10007f03c81900c2054017008003e004), (264,0x7f03e01e00e005f02c0132091), (286,0x2e9039015e09e04882100c2021), (326,0x7f03e81b80c205001d80dc04001d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x187813d8061e044e018784e08061e19ce027e8048c0134012304ff0048c0dac012303670048c0d8c012303a90048c0d64012305f90048c08d4012304970048c0d8401230a0b0048c07f4012309950048c170c01230a0f0048c0d94012303690048c262401230a190048c096401230a4d0048c00f40123009100c3c06b4030f0d3500c3c3354030f0e0900c3c21ac04f10091805c8024610e6009180268024609fe009181b58024606ce009181b1802460752009181ac802460bf20091811a80246092e009181b0802461416009180fe80246132a009182e180246141e009181b28024606d2009184c480246157a009181b78024614320091853380246140e0091803380246050a009184a680246051200918704802461a6a009180478024601260091813d8024604f20091842180246168a0091811380246189a009180ea802460b120091843c80246178a04208033c02e400cf00af01144005e009a001780338005e10ae0017800b802461122009185ac8024610aa009185af8024611f20091848d8024616960091844b81922002f0857000bc067c002f0091000bc13fc002f0ab7000bc005c030f092b00c3c27dc030f092d00c3c23e4030f0a6700c3c1a04030f0b0100c3c2c5c030f0b3300c3c246c030f036100c3c30ac030f035d00c3c3684030f035900c3c1274030f070900c3c16dc030f07f900c3c16d4030f0bbd00c3c32d4030f099500c3c0b5c030f02b900c3c02e4030f05e500c3c250c030f00a500bd4005e10ae0017827f8005e06d6001781b38005e06c6001781af8005e06b6001785af8005e01e60017800b8061e0fea018780d08061e0b7e018781ac8061e06ba018781b08061e162a018782a08061e00a20536800bc215c002f0b5f000bc03cc002f0927000bc2ff4002f0ab7000bc067c002f06d5000bc005c030f036100c3c0d74030f035900c3c127c030f049d00c3c1c24030f05ad00c3c16dc030f05b500c3c267c030f02bd00c3c0b5c030f005d00c3c0194030f045100c3c068c030f09cd00c3c069c030f017300c3c26f4030f03df00c3c28f4177901738009805ce05c60454800bc0244002f0ab7000bc005c02e7085700b9c2d7c02e700f300b9c249c02e7019f00b9c249402e704ff00b9c0dac02e705c300b9c0d9402e70a0700b9c282c02e70a0f00b9c2af402e7036900b9c2ba402e7036f00b9c150c02e7061900b9c22f402e7017300c3c16dc030f05b500c3c0a4c030f0bbd00c3c2654030f0c8700c3c0754030f058900c3c02e4030f033500c3c0984030f037700c3c1ffc030f067d00c3c02b4091501738048805ce156e0173800b805ce09fe0173855e805ce06de0173830c805ce117a017382a1805ce10ae017385af805ce01e601738503805ce166601738235805ce06ca017381b4805ce0d020173848d805ce124e017385fe805ce147e01738492805ce06d6017381b3805ce06c6017381af805ce06b2017381d2805ce074e017382ee805ce06ba017380b98061e073e018780c38071e05ae01c781478071e03aa01c7809c8071e0b1201c784628071e066a01c781308071e063a01c782748071e114a01c783ff8071e0d4a01c781928071e1b5201c784ac8071e178e096a80c3c0b74030f036500c3c0da4030f073900c3c1a04030f04ff00c3c283c030f0a0700c3c0e0c030f0abd00c3c0dac030f036700c3c0d8c030f035f00c3c0d6c030f05c300c3c075c030f053700c3c2934030f001300c3c00e4030f006500c3c02e4030f045500c3c113c030f05c900c3c250c030f01a700c3c0be4030f01c700c3c0e1c030f037d00c3c2814030f032900c3c242c0839017385af805ce124e017385fe805ce09fe017381b5805ce06ce017381b1805ce06be017382ee805ce074e017381d2805ce06b201738048805ce156e0173800b805ce157a017381b7805ce0c320173845e805ce0a860173842b805ce01e601738503805ce166601738235805ce12360173851f805ce033e01738492805ce129201738619805ce165e017385df805ce117e01738168805ce030e01738147805ce0b120173819a805ce04c2017382e9805ce0ffe01738274805ce114a01738193805ce08ee017380b982d9a051f04ff0147c0dac051f03670147c0d8c051f035f0147c1774051f03a70147c0d94051f03690147c0f2c051f0a0b0147c2adc051f035b0147c170c051f0c2f0147c322c051f00bd0147c02ec051f00c10147c030c051f01df0147c19ec051f079f03904061e06ca018781b48061e0e72018783408061e09fe0187855e8061e06d6018781b38061e06c6018781af8061e06b6018780eb8061e137e018785268061e0026018781718061e00ca0187805c8061e08aa018782278061e12860187817c8061e038e018781b88061e06fa0187819a8061e030e04308079c21cc01e708590079c318414c1001784938005e17fa001785af8005e10ae001780e68005e01e6001781b08005e06ba001781ac8005e093e0017824e8005e0b6e0017816c8005e057a0017867f8005e00520017802e8005e00ca0017805c8005e0c1a001781478005e0e12001782da8005e0a0a001780528005e15d2001785788005e0fbe0017809f8005e002e02918340826ea051f019f0147c0664051f08730147c2164051f0c6105ae403ce039a00f38493803ce17fa00f385af803ce10ae00f3827f803ce06d600f381b3803ce06c600f381af803ce0b8600f381b2803ce140e00f38507803ce157a00f38506803ce06d200f38599803ce123600f381b7803ce0d0200f3839c803ce185600f382a1803ce0fbe00f38654803ce017a00f38098803ce017200f3865f803ce051e00f38149803ce074a00f38148803ce149a00f3803f803ce01e6029580ef80a5603ae029585df80a560c460ad28149c16dc05270c8b02da40a4609fe029182e180a4619520291808180a4601720291805e80a4606d6029181b380a4606c6029181af80a46074a029181d380a46149a029183a180a4603be029180eb80a460ea209aa8147c1c240de9) (ReplayFast.packedGroup 3 0xe0900e3c0a24038f009100e3c0134038f04ff00e3c0dac038f036700e3c0d8c038f03a900e3c0d64038f05f900e3c08d4038f0a0b00e3c07f4038f099500e3c2af4038f036f00e3c2864038f0a6700e3c281c038f05c300e3c089c038f0cef00e3c3574038f00b900e3c024c038f0c4d00e3c09e4038f01d500e3c1624038f033500e3c1e84038f070504ff4061e002e0187824b8061e06c2018787048061e0512018780cc8061e09fe018785058061e132a018782e18061e141e018780268061e06ca018781b48061e13120187850c8061e140e018781b58061e06ce018781b18061e0752018781ac8061e0a66018780e68061e0302018781298061e0452018780648061e011e018786b48061e1372))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x187827f8061e06d6018781b38061e06c6018781d48061e06b2018782fc8061e046a0187824b8061e06c2018785058061e03fa018784ca8061e06ca018781b48061e0d020187850c8061e14ce018785038061e0512018780c38071e050a01c780e38075e11ba01d786ed8075e17b601d783f08075e04f201d78049809c2038f049700e3c0d84038f) (ReplayFast.packedGroup 0 0x61e002e018780488061e009a))))
def a5 : List (Nat × Nat) := [(11,0x2aa03c01c00af04201c006002e), (51,0x1abcba011107803901a80be03c81c00c205e028008003e00e), (72,0x15501e00e005702a013c09904801c006002e), (121,0x17c0a804f8264120084), (185,0x4b006002d015009003a011), (195,0x15501fc0f0070027813209004201c006002e), (329,0x3811ac0cba5d02aa02601200800308140060020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6048138c281c04e309410138c299c04e3093d0138c253404e30ba90138c0dd4028b013f0666400660122001984a38006609fe0019800b80066092e001981b08006614ce001985038006615f20019861b800661aae0019840e80066032a001981b58006606ce001981b18006607520019843a800661b2e00198439800661416001985da80066046a001982e180066141e001980268006606ca001981b48006613120019834080066143200198506800660a6600198144800661c120019800c80516050a014580a2809c6035a02718460809c619360271832e809c6050e027185aa809c61756027186e6809c604c209fe80a2c005c028b004d00a2c08d4028b04ff00a2c125c028b036100a2c281c028b009100a2c0654028b036b00a2c0d9c028b036300a2c0ea4028b087500a2c365c028b094700a2c299c028b0af900a2c30dc028b0d5700a2c2074028b001900a2c0a14028b0e0900a2c0a24028b087300a2c282c028b0bb500a2c170c028b0a0f00a2c0d94028b036900a2c2624028b068100a2c2864028b025500a2c051404e302270138c376c04e302870138c09c4051f0ccf0147c024c051f027b0147c2d1404f1025580ea809560fc2025584628253a028b001700a2c125c028b036100a2c3824028b028900a2c13fc028b0a0b00a2c0dac028b036700a2c0d8c028b0bb500a2c08d4028b009100a2c170c028b0a0f00a2c0134028b036500a2c0da4028b098900a2c2864028b0c7500a2c02fc028b00c300a2c0324028b0145012ac28c404ab0bf902214051609fe0145824b8051606c20145850380516032a014581b58051606ce014581b18051607520145843a805161b2e014584a38051614ce0145857c80516186e014586ab80516103a0145815e8051610960145843980516141e014581b28051606d2014581c180516143201458505805160b86014580478051601260145813d8051604f2014584218051618220145818a8051604aa014580c9805160022014585148051606f2014580a580516028a028f83ba80a3e1be2028f838a80a3e0c1e0c26800cc125c00330361000cc382400330289000cc0af4003304ff000cc281c00330a0f000cc0d9400330369000cc0e0c003305c3000cc262400330a19000cc283400330a0b000cc14cc0033013b000cc32a400330ccd000cc04c4003300c1000cc030c00330287000cc32fc00330765000cc2314003301ad000cc023c00330279000cc09ec00330315000cc2d1400330227000cc0954003300190147c0044051f09ab0147c162c07ad0091800b80246092e009181b08024606ca009181b48024609fe0091850680246141e009185038024606d6009181b38024606c6009181d48024606b20091829980246009a009180fe802460122028f84b380a3e1236028f814780a5603420295869880a560ff2029583fa80a5616d20295859780a56035a0295843480a5604f20295813d80a5605120295870480a5605220295814280a56030e0295840980a5602720295832e80a5604fe029584ff80a5602560295809b80a560aca029583fb80992052304970148c0d8405230e090148c0a24052303650148c0da4052306810148c13fc05230a0d0148c283c05230a070148c14cc052305c30148c07340523013b0148c03d405230d630148c32fc05230d510148c3234052301350148c096405230743013e40a3e09fe028f800b80a3e092e028f81b080a3e140e028f804880a3e1236028f850580a3e03fa028f84ca80a3e06ca028f81b480a3e0d02028f802680a3e1432028f853380a3e06d6028f81b380a3e06c6028f81d480a3e06b2028f82e180a3e038e028f810c80a3e0526028f864380a3e03aa028f801480a3e0172028f814780a4603a60291843480a46127a029185d480a46027e06788147c0754051f01c70147c0864051f04ff0147c125c051f03610147c281c051f091b0147c259c051f0a0f0147c0d94051f03690147c0e0c051f05c30147c2624051f06810147c2864051f0a670147c0a24051f07df0147c1f84051f013b0147c04e4051f08c50147c0cd4051f0bab0147c0984051f027d0147c2294051f00070147c028c051f067d0147c354c051f04290147c089c051f01970147c02b4051f0b670147c1eb4070d01c7827f8071e092e01c781b08071e140e01c7848d8071e12ce01c782e18071e141e01c781b28071e06d201c784c48071e143201c785068071e0a6601c785a08071e16d601c781448071e1c1201c780d68071e04a601c780c38071e027201c7832e8071e02620a1280c3c0a14030f04ff00c3c125c030f036100c3c281c030f091b00c3c259c030f0b6b00c3c2d04030f036500c3c0da4030f068100c3c299c030f028700c3c2574030f0bab00c3c2aa4030f0dcd04524024609fe0091800b80246092e009181b0802461416009180fe80246132a009182e180246141e009180268024606ca009181b4802461312009183408024614320091853380246140e009181b58024606ce009181b1802460752009181ac80246046a009182fc8024601220187810c8061e0526018786438061e03aa0187801e8061e188e018780d68061e00ce018781428061e117a018784a68061e0512018783f08061e011e018780498061e118a018786b58061e04f60187813c8061e10ee018782048061e1bd2018786f2810820123004d0048c13fc0123036b0048c0d9c012303630048c005c012303a90048c0d64012305f90048c08d4012304970048c0d8401230a0b0048c07f4012309950048c170c01230a0f0048c0d94012303690048c2624012306810048c286401230a670048c281c012301990048c0244030f018700e3c071c051f003d0147c075c051f094d0147c019c06e901d7824b8075e06c201d781b28075e06d201d7827f8075e141e01d785058075e0b8601d780d68075e10d601d7866a809e2038f04ff00e3c125c038f036100e3c282c038f099500e3c0dac038f036700e3c0d8c038f03a900e3c0d64038f0cb900e3c35a4038f026500e3c27041c1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x28f824b80a3e06c2028f850580a3e06d6028f81b380a3e06c6028f85da80a3e046a028f853380a3e140e028f804880a3e15f2028f84a380a3e032a028f850780a3e06ca028f81b480a3e0706028f82e180a3e009a028f84c480a3e0796028f850c80a3e141a028f81d480a3e0a66028f80e680a3e07de028f809d80a3e04f2028f86a380a3e185e028f844680a3e011e028f805e80a3e0176028f805f80a3e0186028f813d80a3e1086028f818a80a3e129e028f821280a3e051e029586f780a5612a2029583df80a560f9a0295837280a56070e0295813e80a560fae0295870d81112051f02790147c09ec051f03150147c0b6c051f00a50147c08d4051f05c30147c13fc051f04970147c0d84051f0a0f0147c0d94051f03690147c2624051f0a190147c282c051f0a670147c281c051f02270147c0ae4051f07b30147c10dc051f0d370147c205c051f0b4f0147c0994051f02590147c0af40f3d0019800b8006609fe0019824b8006606c2001985058006606d6001981b38006606c6001985da80066046a0019853380066140e001980488006615f2001984a380066032a001982e180066141e001980268006606ca001981b480066131200198340800660daa001981d48006606b2001982d68006606ae0019843a800661aae001986cb80066186e0019840e800660032028f813880a3e035a028f843180a3e10d6028f813d80a3e0d12028f813c80a3e0ce2028f804080a3e010e028f840180a3e0066) (ReplayFast.packedGroup 0 0xa3e002e028f814480a3e0032028f810c80a3e09fe))))
def a6 : List (Nat × Nat) := [(12,0xaa80f0070027813208403800c005c020), (72,0x2aa03c01c009004201c006002e), (162,0x6b032e81f40f206102f00b4052020), (195,0xf0057027c13208403e01e00e002e), (227,0x1e00ae04f826410807003080b8040011), (235,0x2aa04781fe0f005f82b80e0061017008003e011), (298,0x1dac1fc0be05c0244102061), (312,0xed66b032e83fc17c06102f00b4052020), (327,0x2aa03f81e00e005f027810807903800c005c020), (328,0x1fc0f0057027c13a09904201e40e006101f00ec06e02e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf900a5c251c0297036500a5c0da4029703cb00a5c28640297028300a5c089c0297046b00a5c0a340297028700a5c2b74029708c500a5c0cd40297083300a5c0c74029708370402404a60b860129827f804a60a660129824b804a606c201298144804a6140e012985a4804a610aa012984a3804a61236012985ea804a604f6012981b5804a606ce012981b1804a60fa60129802f804a6050a01298704804a604f20129850c804a614ce012985b5804a6030e012986e9804a6051a0226802fc0d9400bf0369002fc283400bf0a0f002fc281c00bf013b002fc32a400bf0131065f4006609fe0019800b80066092e001981b08006614ce001985038006601220019857c80066128e001980ca800661416001981b58006606ce001981b1800660752001981ac80066009a0019811a80066176a0019800c8017e0342005f838c8017e105e005f83898017e1c4a005f81888017e16ae005f815e8017e00be0129849e804a601820129813f804a613fe012980a5804a615f6012984bd804a6145201298475804a60326012980a7804a61a820129845c804a606f20129813d804a6036208088060c21cc018303110060c251c01830aaf0060c27bc01830a9b034e4017e09fe005f81b58017e06ce005f81b18017e002e005f81d48017e0122005f80ca8017e092e005f81b08017e14ce005f85038017e0032005f80d08017e1c4a005f84178017e057a005f80268017e06b2005f83898017e0e32005f81888017e1186005f85558017e1416005f85da8017e046a005f857c8017e128e005f81b28017e06d2005f83408017e141a005f85078017e0a66005f82e18017e0512005f80608017e00be012986e9804a61182012981ba804a60fbe0129865f804a6025201af8095806be026e01af8135806be035e028f80a580a3e15f6028f84d580a3e0c96028f863280a3e085a028f836f80a1a00bf0497002fc0d8400bf0e09002fc21cc00bf08c3002fc13fc00bf0aab002fc299c00bf0a07002fc2be400bf05c3002fc283c00bf004d002fc0d9400bf0369002fc262400bf0681002fc1b5400bf036b002fc0d9c00bf0363002fc0ea400bf0359002fc16b400bf0357002fc282c00bf094f002fc095400bf005f0147c0a14051f0ddb0147c2f74051f01270147c04bc051f01550147c09e4051f01770147c2294051f03d50147c3534051f019b0147c375404f5017780bb825ea02ab08c300aac251c02ab06e900aac05540c9500c1811a8030609fe00c181b58030606ce00c181b180306075200c181ac80306011e00c180498030604f600c183e4809e200bf0497002fc0d8400bf0e09002fc0a2400bf0311002fc13fc00bf036b002fc0d9c00bf0363002fc0ea400bf0195002fc299c00bf0a07002fc389400bf0af9002fc251c00bf0365002fc0da400bf0681002fc073400bf02d9002fc109400bf05a1002fc27fc00bf014b002fc2bec00bf095f002fc192c00bf0a5d002fc065c00bf0279002fc1a2400bf0093035b40066002e0019827f80066092e001981b0800661416001981b58006606ce001981b180066176a0019811a8006614ce001985038006601220019857c80066128e001981b28006606d20019834080066141e00198026800660b860019800c8017e0432005f80608017e03a6005f849e8017e1282005f80618017e035a005f84328017e10c6005f84358017e188e005f813d8017e0d12005f813c8017e0102005f80438017e003e005f86428017e05a6005f803d8017e00fa005f81138017e0396005f817b8017e1bde005f851a8017e1792005f81fa8017e15be005f840e8017e039e005f802f80a3e05ba00828061c13fc018704970061c0d8401870a070061c250401870a670061c24f4018702190061c2be4018709470061c0654018705c30061c283c018703650061c0da4018709890061c1a0401870a190061c0dac018703670061c0d8c018703a90061c253401870ba90061c0dd401870ce50061c02bc018702270061c040c01870def0061c254401870bc90061c207401870c6906ca40306002e00c1800c80306043200c1827f80306092e00c181b080306141600c181b58030606ce00c181b180306176a00c1811a80306012200c184a3803060b8600c1850780306009a00c181b28030606d200c184c4803060d0200c181e580306143200c185068030614ce00c1850380306075200c181ac803060a6600c18144803061c1200c180608030e035a00c386238030e193600c3801f8030e017e00c3832e8030e185e00c381438030e03aa00c383ef8030e027600c384628030e066a00c3845e8030e175600c385aa8030e04c200c3813e8030e114a00c380518030e0cfa00c386a98030e037600c381138030e0e2200c385bb8030e0c4e00c3813c8030e0dfe02588060c005c018302890060c0064018302190060c13fc018304970060c0d8401830a0b0060c0dac018303670060c0d8c01830bb50060c08d401830a670060c281c018300910060c2be4018309470060c0654018303650060c0da4018306810060c0f2c01830a0f0060c0ea4018302830060c0134018305c30060c0a3c018302850060c22f4018302550060c30bc018300bb0060c02fc018300c10061c030c0533011d014cc311c0533008f014cc024c0533027b014cc09e405330843014cc0c540533094f014cc2b7405330147014cc37bc053308db014cc254405330bc9014cc207405330d95014cc0af4053302d7014cc0a540533027f014cc26ac053306ab014cc120c053301a3056040a5605ca0295842180a560f86029581f580a56039e029580d3805d2028f027900a3c09ec028f021900a3c08d4028f04ff00a3c125c028f036100a3c299c028f0a0700a3c2be4028f094700a3c283c028f036500a3c0da4028f038300a3c170c028f098900a3c2864028f0a0b00a3c0dac028f036700a3c0d8c028f03a900a3c0d64028f022700a3c0ae4028f07dd00a3c147c028f079d00a3c0964028f019300a3c0acc028f06cf00a3c28a4028f037900a3c051c1031) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x55802a806c6025601b1828180f5a035f085500d7c21a4035f093d05ff404a609fe0129824b804a606c201298503804a616920129842a804a6128e0129848d804a617aa01298352804a604f60129813c804a606d6012981b3804a606c6012981d4804a6032a01298533804a61c4a0129857c804a61696012981b2804a606d201298340804a6141a01298507804a6141601298299804a60b8601298144804a61c12012983e9804a600be01298142804a6025201af810c806be029601af858a806be1bde01af833a806be179201af8460806be103a01af813f806be13fe01af8406806be0cba01af8143806be1756026080a5c0a14029708bd00a5c13fc0297049700a5c0d8402970a6700a5c281c0297) (ReplayFast.packedGroup 2 0x156057a0055827f8015606d6005581b38015606c600558144801560fa60055824b8015606c2005587048015604f2005582e180156141e005581b28015606d2005584c480156141a0055850580156140e0055829980156027600558148801560c0e0055865f80156044e))))
def a7 : List (Nat × Nat) := [(12,0x2aa03c01c009e04201c006002e), (42,0x2aa03f81e00b6057027c13208403c81c00c203b01800b805a029), (47,0x7403811ac0cba07f03c818407c020), (96,0xee06a034019a0a004e8264122084), (97,0x7f83c017c0ae04c024410807003080b804001f), (148,0x2aa03f81e00ae04f824410807003080c005c020), (163,0x2aa04601e00be05c02b813c09c04c024410808003e81c00c203f01d00d805c020), (165,0x1e00b205702a014009c04c024410807f03c01c00dc06101d80dc05c020), (170,0x1f20d406802dc1620a004e8264122084), (187,0xf90648274132091), (215,0x1fe0e406a034013e091), (330,0x17c09602f81760b204001f40c204d01d00c005a024)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbef0156c304c0c1102a381b080a8e06ba02a381ac80a8e0b6e02a382d880a8e11b202a3834080a8e06e602a3855b80a8e124a02a382e180a8e163602a3849380a8e04c602a3837880a8e093202a3861980a8e027202a3824d80a8e0aba02a3815080a8e131a02a3865681232054306810150c0dcc054303cb0150c134c054301170150c049c054309a7064a40a7e0d02029f81b980a7e0e72029f855b80a7e124a029f80d580a7e09fe029f81b580a7e06ce029f81b180a7e0b86029f853380a7e141e029f850680a7e1c12029f858d80a7e124e029f861980a7e04c6029f809c80a7e1426029f809880a7e0cba029f80d680a7e1af6029f837880a7e13be029f81cf80a7e0c12029f804580eaa04c7026d01314083e0d02020f81b98083e0e72020f855b8083e14d6020f860f8083e10e6020f800b8083e0356020f80268083e09fe020f82e18083e039a020f809d8083e00aa020f81b08083e06ba020f81ac8083e0b62020f82db8083e11b2020f81148083e1a1a020f814c8083e0382020f85d38083e041e029f810580a7e11ba029f86ba80a7e0c12029f824f80a7e160a029f80c78154a05330361014cc0d7405330359014cc16c40533013b014cc249405330b1b014cc249c053306f1014cc126405330c33014cc0b54053300f5014cc126c053304b7014cc1c2c053300ff014cc049c05330a59014740156124a005580d58015606d6005581b38015606c6005585338015600be0055858d80156124e005580d6801561af600558378801561866005584ef80156073e0055830480156011603aa800bc0134002f04ff000bc005c00ab0973002ac2e9400ab084f002ac20f400ab08f5002ac282400ab0681002ac0d8400ab035d002ac125c00ab0359002ac249c00ab0055014cc215c0533091b014cc2ebc053305b7014cc0a64053f0373014fc3784053f0ba9014fc0dd4053f013f014fc0a74053f05b5014fc1fd4053f018b014fc2654053f097f014fc25f4053f0af3014fc25cc053f05c3014fc0244053f00b904ea40a7610e6029d842c8329a0533018b014cc13fc05330a09014cc0d840533035d014cc0d640533083d014cc213c05330055014cc2ebc053305b7014cc265405330857014cc067c05330129014cc2edc053305c3014cc25cc053304c9014cc1a7c053303cb014cc134c0533097f014cc25f405330af3014cc1ce405330681014cc2874053308f5014cc2e9405330a55014cc0984053307f5014cc16d405330091014cc00a405330121014cc197405330371014cc23140533028f014cc186405330add014cc22f405330335014cc2a5405330a83014cc26f40533049d014cc1c24053304e9014cc0ae4053302d7014cc06e4086d028f809d832fa04c303610130c0d7404c303590130c20f404c3084f0130c2ebc04c305b70130c2e9404c3091b0130c215c04c3085b0130c23ec04c3097d0130c066404c308730130c216404c30c570130c30d404c30df90130c329c04c309550130c330c04c304990130c126c04c3004f0130c1a9c04c306b90130c0cb404c3028d0130c247406e10055827f8015602520055847a80156124e005585db801561412005581b08015606ba005581ac8015612fe005584be8015615e6005584b9801560d020055841e80156109e0055847d80156119a005585d28015603160055817e801560b86005582d88015618ee005585a68015600aa0261844880986112a026186fe8098614520261857e809860e26026182da809861116026182d780986188e0261805f809860f4e026180ea809860362026180e98098610da02618057819e2036307df00d8c1f84036308bd00d8c35ac036308c500d8c0cd40363088f00d8c211c036306a5018e404a6115a012984558324200ab018b002ac13fc00ab0a09002ac0d8400ab035d002ac0d6400ab05b1002ac2d3400ab05c3002ac31dc00ab06d5002ac16b400ab0bb7002ac25fc00ab097d002ac2bcc00ab0973002ac1a0400ab08f5002ac20f400ab084f002ac23ec00ab0ba5002ac16dc00ab05f9002ac04a400ab03dd002ac37e400ab005500d8c00640363086d00d8c37840363006701ba404a60316012985a6804a612fe012984be804a615e6012984b9804a60b8601298048804a6007a0129805c804a6188e01298459804a6116203388048c25fc0123097d0048c2bcc012304e30048c16e41805005584b980156079600558269801560a86005580c580156169a005582e18015618ee0055827f801561412005581b08015606ba005581ac8015612fe005584be8015615e60055834080156107a005584278015611f6005585d2801560332005586fc8015600320055801c80156007a0055805c801560452005582ea8015614620055864b8015612860055830c801560936005580cd801560932005581b8801561086005586d582cb200330a2b000cc26bc1805001780268005e09fe001781b58005e06ce001781b18005e002e0019824b800660a66001981d48006606c2001981ac8006606ca001985038006614ce0019850580066141e0019855e80066141a001981b48006606de00198340800660122001980ca80066128e0019857c8006600320055848d8015610aa005585a48015617aa005587128015604f20055813d80156035e00558144801561c1200558094801560fa6005584178015600aa01b1810c806c60be601b1858a806c61bde01b1833a806c6118201b1813f806c613fe01b18406806c60cba01b1864a806c6050e01b183ef8061e14de0260802ac13fc00ab036b002ac0d9c00ab0363002ac0ea400ab0195002ac125c00ab0361002ac299c00ab0a07002ac215400ab0e25002ac2be400ab01af002ac04a400ab082f002ac0af400ab0b49002ac251c00ab091b002ac2f5400ab027b002ac0a2400ab07d3002ac382400ab0279002ac0d9400ab0369002ac283400ab0a0f002ac282c00ab0533002ac2dac00ab005500c3c0a14030f018700d8c374c0363013900d8c04240363065d00d8c089c0363078100d8c202c1355) (ReplayFast.packedGroup 3 0x810053c27ec014f096d0053c21cc014f07690053c0acc014f03730053c1a0c014f0a330053c02a4014f01d50053c029c015b026f0056c0ce4015b00ad02d7402a6067600a983de802a6015209ba8159c0b54056702bf0159c1d940567013b0159c03d40567077d0159c23cc056708f10159c1b04056703d3003d4083e156e020f85358083e183e020f800b8083e0356020f80268083e09fe020f82e18083e0992020f83408083e0e72020f834f8083e06e6020f810780ace053e02b3815180ace038202b385d380ace02f602b3852a80ace027202b3815680ace0cba02b3809880ace138e02b384c28292a055b03610156c0d74055b03590156c16c4055b01ab0156c1bc4055b00930156c023c055b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa985b9802a607e600a9807d80f1a014f03690053c0d94014f03610053c1264014f09f90053c0d74014f03590053c16b4014f03570053c32bc014f01270053c02fc014f) (ReplayFast.packedGroup 0 0xa9836a802a609ca00a9809c802a605c200a98084802a6158e00a98360802a61746))))
def a8 : List (Nat × Nat) := [(11,0xaa80f007001c006002e), (12,0xaa811007802140e0030010007402200e), (42,0x7403811ac0cba0af04f024010807f03c8184062020), (72,0x15502200f004281c00c2030010006402200e), (83,0x6ae07f03c016c0af04c81e40e006102f014007c03b011008003e011), (84,0x5540bf04e80fe07d03201840bc05401f00ec06e01f), (148,0x1ac010a055), (195,0x4001fa0f9072035019208e), (216,0x3b583f81600af0520250102061), (263,0xd5e55407f03c01c00d4057827813209004201c005c020), (304,0x1daccb80e0057827c13208503f81b80c2050), (305,0x1dac1fc0f0072038015e09e04802100f8078), (327,0x1d00e046af0bf03500fe07903201840a803e), (332,0x1d00e046af32e15501c80d405802bc13c08403f81e40c205e028008001c004), (334,0xf8070027c132085), (335,0x1abccba0fe078038015e09e04802100f00700308178062020), (336,0xd5e11f07f03c010007d038015007c03b), (337,0x35799701fc0f007203801600af04f024010807803801840bc020), (342,0x32e039415e09e04801fc07e031)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83805f8020e0206008381058020e04f20083813d8020e1382008384218020e062a0083843c8020e084a008380288020e088a008383a28020e032e008384d58020e02de008383428020e0142008380e58020e0716008380678106200a308430028c066c00a3002f0028c1aec00a3018901c340126009a0049827f8012606d6004981b38012606c6004981af8012606b600498056801260092005183898014606b2005181ae8014606c20051853380146047a005182fd801460096005180288085a009300ad0024c2494009300170024c06ac0093004d0024c1b54009304ff0024c0dac009303670024c0d8c0093035f0024c0d6c009305c30024c020c009300490054c16c4015302470054c0904015305a90054c0d640153069f0054c0d740153037f0054c0d84015303650054c281c01530a670054c286401530e090054c0da401530b1b0054c249c01530af90054c37bc015306810054c08dc01530c330054c11ac015303df0054c1a94015302390054c0a340153008b0054c09140153005f0054c2314015302430054c04640153095d0054c22f4015303350054c1cdc015301870054c1ac401530b350054c2f4c01530d4b0054c2a84015306cb034e4020e124a008380d58020e09fe00838041802a613fa00a9844f802a611f200a98457802a615de00a98503802a6079600a9839c802a6163600a98493802a6054600a985d8802a6160200a981b0802a6132600a9824c802a6186600a9809d802a606ba00a983c7802a606b206868041c2adc010709250041c06ac01070a6b0041c307c010700550041c0d840107035d0041c0d64010705b10041c16dc010705b50041c054c0107096d0041c27dc010709fb0041c12b401070b1b0041c249c010704990041c30cc010706870041c0b4c010706ed0041c126c010709650041c3214010702bf0041c00fc010700810041c021c010700bf0041c049c010705af0041c01ec0107007d0041c072c010701a30041c0bdc010704130041c069c0107020f0041c02a4010703730041c150c010702a70041c1a0c01070ad50041c0a04010701d50041c09dc010702a90041c0b840107010b0041409de117a02778461809de066a027780c3809de0d62027786a982292015304ad0054c02a404ef00fd013bc098c04ef0683013bc1b8c04ef0a33013bc15ec04ef003701f24083e06b2020f82da8083e0b6e020f81f78083e153e020f83e28083e0a86020f814d8083e1436038c80a9c29ac02a70c1f00a9c015402a7036100a9c0d7402a7035900a9c16dc02a705b100a9c236402a70ab700a9c06ac02a704ff00a9c170c02a703cb00a9c1a0402a7073900a9c0dcc02a701530107c0a8c041f01c10107c24ac041f092d0107c2e9c041f017b0107c0ab4041f09930107c2c5c041f0c470107c04e4041f012702b94054e0d02015381b98054e0e72015381b08054e06ba015381ac8054e0b6e015382d88054e11b2015380d58054e09fe015382e18054e0452015380528054e0276015386868054e15d60153814c8054e017e015385d38054e055a0c46802ac13fc00ab05c3002ac0d9400ab0abd002ac0da400ab036f002ac1ce400ab029f002ac01540a8500ad800b802b6035600ad8026802b609fe00ad81b5802b606ce00ad81b1802b606be00ad81ad802b60b8600ad8439802b602a600ad80568083e0342020f83598083e0bf2020f86c78083e1186020f81378083e06b2020f85358083e1062020f80ea8083e06ba020f860f8083e035a020f84478083e108e020f81b08083e073e020f81d58083e06ca020f85338083e1416020f85078083e157a020f85068083e1c12020f815f8083e06d2020f81b78083e0796020f82648083e0d02020f864a8083e0a86020f80968083e026a020f809b8083e02fe020f830c8083e15ba020f86ed8083e1566020f86f68083e0336020f86e28083e144a020f81d38083e09e6038080bfc0d9c02ff036300bfc0d6402ff03ab00bfc0d7402ff036100bfc0d7c02ff01cd00bfc0b5402ff00f500bfc1adc02ff048900bfc065c02ff034100bfc244c02ff095f00bfc052402ff037700bfc1d0c074900ad80a9802b6124a00ad800b802b6035600ad8026802b609fe00ad82e1802b6015a017f80da805fe13fa017f844f805fe11f2017f8457805fe15de017f8503805fe0e72017f8151805fe1636017f8493805fe1762017f858b805fe1602017f81b0805fe0932017f8619805fe0de2017f809d805fe06ba017f824d805fe1872017f81ac805fe024e017f82d8805fe19aa05b680a9c13fc02a70db100a9c012402a7036100a9c16c402a7035d01ac402b614d600ad860f802b610e600ad8492802b6002e00ad80d5802b6009a00ad836a802b6156e00ad8107802b606d200ad84b6802b613ee00ad84fc802b606ca00ad8256802b6163600ad8493802b606c200ad824c802b6186600ad81ae802b61b6a00ad8376802b6093600ad81ac802b6132a00ad82d6802b60b6200ad81ab802b6195e00ad8020802b6010e00ad805f802b6014e00ad80568054e0a86015381538054e016e015380ea8054e04de015382d78054e05be015380168054e0cb2015385478054e09420153856a8054e06f6015380e18054e1192015383348054e0d42015380bf8054e04ee0153831a80aa2016f0369005bc0d94016f0361005bc0d74016f0359005bc0664016f0af1005bc0cec016f0bf3005bc06e4016f01bb005bc0aa4016f00b700a9c02d402a709c100a9c16bc02a707cf00a9c128402a7031100a9c054c165100ad81b4802b606ca00ad824d802b613f200ad836a802b606c200ad81ae802b606b200ad82d6802b606ae00ad82d8802b6195e00ad8093802b6010e00ad815f802b6132a00ad84fb802b612da00ad8256802b613f600ad855b802b610e600ad8054802b604c600ad8341802b60dc600ad84f4802b6015a02b380ea80ace04de02b382d780ace0cb202b3823280ace151e02b384dd80ace146602b3856a80ace01320a908056c331c015b04490056c044c1465) (ReplayFast.packedGroup 3 0x11d0054c02a4015b09ab0056c02b4019f05ff0067c00ac019f0c590067c133c019f05530132402b604f600ad818a802b6108600ad827f802b6092e00ad81b0802b6157a00ad8299802b6039e00ad8083802b6178200ad80ba802b606fa00ad80cd802b602d200ad831a80992015304ff0054c125c015303610054c282c015300150054c1d14015306530054c3164015300df01324020e10e6008380cc8020e09fe0083824b8020e06c2008385038020e06ca008381b48020e141e008381c18020e157a008381448020e11ca008381b58020e06ce008381b18020e0752008381ac8020e0a66008381578020e0b86008380e68020e04a6008380c08020e0276008380d68020e0126008380478020e017a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ff0054c0dac015303670054c0d8c015304970054c0d8401530a0b0054c2ed4015300830054c0a14015308730054c0d94015303690054c1a0401530a190054c281c015302890054c2394015305c30054c06b4015300930054c023c01530d6b0054c09e40153027b0054c0a1c015307e10054c2d1401530a130054c089c015300bd0054c02e40153) (ReplayFast.packedGroup 0 0x54c01240153004d0054c005c015301ab0054c08d40153))))
def a9 : List (Nat × Nat) := [(36,0x55407f03c01c00af04f02100e002e), (40,0x3811b64cbc63507e82f81760b201d007c03a01b), (42,0x65d07f03c01c00af04f02401080700308178062020), (65,0x1fc0f007002c015c09903c81c00c202e010007c02200e), (84,0x2aa03f81e00e004f026410807001f80b8040011), (91,0xd5c16007f03e41e009904001f80e006102f0140040011), (191,0x3b59a20ba25540bc04d81fc0b604e826410808003f81e40dc06102f00f8064004), (315,0x2000fd07c83b81c80e006a027411c084)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa190056c282c015b08e50056c170c015b01810056c04ec015b00a50056c0b6c015b07b30056c02ec015b057d0056c1664015b04370056c065c015b03410056c09f4015b018f0056c1c24015b08ef0056c058407fd00a98024802a603fa00a9824b802a606c200a981b2802a606d200a98340802a609fe00a98503802a6123600a98704802a614ce00a98144802a611ca00a981b5802a606ce00a981b1802a6075200a981ac802a612ce00a980d5802a6122e00a980e3802a61afe00a985b5802a604f200a983fc802a604f600a980d6802a6144e00a98148802a6050a00a983f7802a61bda00a986e581822009301ab0024c215c009300490054c215401530b590054c2d7c015308f90054c246c01530b4b0054c225c0c91004980d580126009200a981b0802a606ba00a981ac802a6010600a98051802a611f200a986d0802a6166600a986ba81822014709270051c2d7c01470bfd03044020e10ae008380cf8020e0332008380798020e16ba0083847c82d7a009308570024c259c009301ab0024c13fc0093036b0024c0d9c009303630024c170c009303650024c281c00930a670024c283c00930abd0024c283400930e090024c3174009303690024c246c00930b330024c2c6c009309270024c2d7c00930a9d0024c26240093036f0024c1a0400930c2b0024c11ac0093033d0024c0f6c009306090024c28fc009305430024c068c009301a70024c0d74009303ab0024c06c40093039f0024c022c009306b50024c3254009302bf0024c22f400930d6b0024c04bc00930603029a40046002e001180d580046009a0011827f8004606d6001181b38004606c60011802480046092e001181d48004606c2001181ac800460022008380d08020e0e2600838555817e2002300490008c125c002303610008c0d94002303690008c1a04002304ff0008c0dac002303670008c0d8c00230a0b0008c2ed400230e090008c013400230a190008c283400230a0f0008c299c00230a070008c0a24002308e50008c08d4002305330008c005c002301ab0008c170c002300830008c251c00230d570008c37bc002302190008c089c002302b90008c00440147005f0051c311c01470c9b0051c0a140147003f0051c02fc0147065d0051c0a1c0147095d0051c2314014703350051c061c014703770051c18bc014706270051c19f4014702790051c0964014701bb0051c1bfc16ed0011802480046002e001180d58004609fe0011824b8004606c200118041800461aae0011810c8004614ce0011850380046128e001186f780046044e0011815c8004606ca001181b4800460d02001181e580046009a0011850c80046141e001185058004605120011847280046046a001182e180046035a0011804980046011e0011813c8004604f6001184468004610860011812a8004610f200118617800460176001180a38004612ba001180528004605b6001183d980046086e0011869b800460042001185a78004604ca0011856980046002200a38171818f2010700490041c125c010703610041c0d94010703690041c1a04010704ff0041c0dac010703670041c0d8c01070a0b0041c2ed401070e090041c013401070a190041c283401070a0f0041c299c01070a070041c0a24010708e50041c08d4010703a90041c14cc010700170041c06ac010705c30041c07f4010700830051c0864014700a30054c017c01530c470054c326c01530d350054c0a140153065d0054c22f4015302870054c2574015308c50054c35ac015303350054c20cc015304090054c02a4015b042d0056c3794015b04910056c0994015b06090056c1a74015b05530056c379c015b000701bb402a6066a00a980d5802a6117a00a986b5802a6007e00a981b4802a611ca00a981b5802a606ce00a984ac802a61bd200a9852d802a60c1200a98384802a60b3600a98225802a6070200a9826e802a61a0e00a985fd811f2014700490051c020c014702190051c07f4014704970051c0d84014703650051c0da4014703cb0051c13fc01470a070051c283c014703830051c0dac014703670051c0d8c01470a0b0051c2ed401470e090051c013401470a190051c2af4014702890051c2394014705330051c0abc014702350051c0a0c014700170051c06ac014705c30051c0db4014701ad0051c024c0147008f0051c09e40147027b0051c2234014708430051c0c54014708310051c21e4014709310051c102401470c2f0051c02ec014700c90051c040c014700a90051c0a1401470add0051c35ac014700ad0051c06cc014709ab0051c001c014700a3005ac18ac016b0429005ac0e5c016b0197005ac060c02dd00ad810c802b6092e00ad81b0802b606ca00ad81b4802b6079600ad82e1802b6002e00ad8446802b604f600ad8421802b6126200ad8617802b6018e00ad805c802b6062a00ad80fe802b609fe00ad8026802b6143200ad8503802b606d600ad81b3802b606c600ad81d4802b6035600ad81c0802b6016a00ad80568033e04ca00cf870a8033e0dc200cf83848033e0bda00cf80c68335a015b04ff0056c0e04015b001b0056c154c015b068f0056c139c015b09030226402a6062a00a98421802a6111a00a980e6802a6014a00a98212802a608fa00a985e1802a6068200a981eb802a60d3a00a981c3802a602b200a98483802a602de00a98342802a6113a00a980e5802a6071600a9817981062010700490041c07f4010704970041c0d84010703650041c0da4010706810041c13fc0107036b0041c0d9c010703630041c282c01070bb50041c38240107004d0041c286401070a0d0041c283c01070a670041c281c010702890041c2394010702350041c0ea4010705330041c005c010701ab0041c170c010708730041c020c015302850054c02a4015b0c9b0056c34d4015b065d0056c0a1c015b095d0056c376c015b0d6b0056c2eac015b02270056c373c015b06090056c0964015b000d0056c3414015b044b0056c1474015b027f0056c1a5c015b03790056c0c2c1b59) (ReplayFast.packedGroup 3 0x9670056c0134015b00170056c0124015b01fd0056c02a4015b02190056c13fc015b036b0056c0d9c015b03630056c0ea4015b03590056c1fd4015b04970056c0d84015b0a070056c067c015b0bbd0056c02d4015b02b90056c0a24015b01ab0056c2234015b00ad0063c35ac050900b5815c802d6092e00b581b0802d606ca00b581b4802d60d0200b5827f802d6140e00b5848d802d6009a00b5850c802d6051200b58472802d6050e00b583f0802d619a200b58173802d60a3e00b583ce802d6017600b582bf802d60f6e00b580cd802d6135600b582fe802d6032e0b668056c13fc015b036b0056c0d9c015b03630056c0ea4015b03590056c1fd4015b02190056c07f4015b04970056c0d84015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3610056c281c015b02890056c259c015b019f0056c06ac015b05c30056c06b4015b0bbd0056c02d4015b00ad0067c09e4019f007f0067c031c019f02850067c22f41ad500c781698031e057200c7850c8031e11ca00c780c08031e027600c780528031e08ce00c7805e8031e017600c7827b8031e0afa00c781678031e15b20ad28056c0044015b) (ReplayFast.packedGroup 1 0x56c0134015b04ff0056c0dac015b03670056c0d8c015b00170056c0044015b00490056c0ea4015b03590056c02a4015b07f50056c0864015b01fd0056c125c015b))))
def a10 : List (Nat × Nat) := [(8,0x2aa03f81e00e004f02100e002e), (36,0x7f03c015e09f04201c00c2031), (65,0xba00af04f8264120084), (81,0x17e01c80af04f8240108031), (84,0x3f81e00e004f8264120084038018406202e), (86,0x55407f03c01c009004201c007e02e), (90,0xaa80fe07e03c01c00ae04f82380e002e0100074032011), (99,0x7023581974aa807f03c81d80c20370100074032011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b0033c068c00cf02f70033c072c00cf0adf0033c0e2c00cf00250033c0a1400cf08bd0033c019c015b0ae50056c09f4015b0a7b02b84019e117a0067824b8019e06c2006781b28019e06d2006783408019e09fe006781b58019e050e006785be8019e0a0e006784cc80dda004b06d50012c16b4004b03570012c0294004b07690012c1544004b06930012c2b4c004b02cd0249400560daa001582d68005606ae001584a080056129a001585d48005606ea0015806f80056014a0015809f8005605f60015805d80056017e00158081800560d260015857381ea2001b03650006c0da4001b03cb0006c2504001b004b0006c074c001b09590006c2cfc001b09d70006c0754001b0b030006c0dd4001b0c2f0006c0294001b02fb0006c0b6c001b00bb0006c040c001b047d0006c1604001b06370006c0d04001b01c50006c072c001b02f10006c0e2c001b01650006c23f4083d0003827f8000e009a0003800b8000e0022000380448000e092e000381b08000e157a0003811a8000e03fa0003846c8000e0096000382e18000e18ee000382998000e156e0003855d8000e0356000381b58000e06ce000380018003604f2000d800680056035a001584328005610c6001580eb80056144e0015813d800560d120015802080056010e001581138005605be0015801680056151e0015832c8005616220015856f8005606fa0015813f80056034e001580e1800561192001583348005614e60015835080056050e0015831a80992001b08730006c125c001b03610006c0d94001b03690006c1a04001b04ff0006c281c001b09410006c283c001b0a670006c0dac001b03670006c0d8c001b03a90006c0d64001b05c30006c2534001b0ba90006c0dd4001b013f0006c284c001b00a90006c02fc001b01030006c09ec001b061f0006c210c001b0ceb0006c23741add000380cc8000e009a0003800b8000e0022000380448000e092e000381b08000e06ca000381b48000e0d020003827f8000e140e000384a08000e141e000385058000e14ce0003811a8000e03fa0003846c8000e0096000382e18000e18ee000381b58000e06ce000381b18000e0752000381ac8000e156e000380e98000e0356000384ac8000e167e000384358000e13ae000380ea8000e1606000381ba8000e19520003817d8000e00ce0003805f8000e02060003808e8000e001a000380018005604ca001587078005606260015870a8005613820015823a8005604f6001582308005606820015828d80056004a048c8001c125c000703610001c0d94000703690001c1a04000704ff0001c281c000709590001c004400070a670001c2504000709d70001c0dd4000701d30001c2cfc00070b030001c21ac000708730001c282c000700170001c06ac0007004d0001c290c000705530001c09fc000709ab0001c063c00070003000ac247c002b05a7000ac0d04002b0317031c4003610e6000d80cc8003609fe000d81b58003606ce000d81b1800360752000d81ac80036092e000d81b08003603fa000d80d5800360c12000d812c80036106a000d80068005608e6001586b7800560896001584d580056002a09c08044c2adc01130abb0044c24940113086d0044c02b4011303610044c0d7401130089005ac23e4016b0b1d005ac27840c110089855b80226015a008981b08022606ba008981ac802260bf2008982db802260b62008980d5802261576008984928022610da0089819e802260346008981ed8022609fe008982e180226011a008984958022613ee0089849680226174e0089858b80226016a0089824c802260112010b866a8042e007e010b80408042e017e010b8085804660b6a01198343804661b42011981698046600fa0119824e80466058607768085c27dc021703cb0085c134c021704ff0085c2e9c021705c30085c31dc0217036d0085c21cc021700970085c14d4021700df0085c1864021708610085c24e402170a650085c072c021703970085c009c148100df809f83272012f086f004b4022606c20089824c8022606ba008981ac802260b620089837680226011200df85c18037e02d600df83048037e02ba05ec805ac0cc4016b01ab005ac2fbc016b0bcb005ac059c0c1100ad8436802b6124a00ad855d802b6035600ad827f802b606d600ad81b3802b606c600ad81af802b606b600ad82e1802b606ca00ad8503802b614ce00ad8507802b6157a00ad862e802b606d200ad8046802b61bc200ad858d802b6174200ad8614802b613c200ad81b7802b60d0200ad81ae802b6075600ad81ba802b61bea00ad829a802b6073e00ad80ea802b6015200ad80d0802b60bf200ad8359802b6074e00ad81d2802b6118600ad8038802b61ade00ad8439817ea015302fb0054c0d94015303690054c262401530a130054c158c0153010303d440046002e001180d580046009a0011827f8004606d6001181b38004606c6001182e180046002200a984b3802a6009200a9824b802a60a6600a981d4802a6051200a981b0802a606b200a98503802a614ce00a98704802a6015200ad842a802b61aae00ad85a4802b61bde00ad8597802b614be00ad813c802b60be600ad813d802b60d4a00ad83e9802b600be014a8054c0134015300170054c0044015300490054c125c015303610054c0d94015303690054c1a0401530e090054c13fc01530a670054c0a24015308e50054c0dac015303670054c0d8c015303a90054c0d64015305330054c06ac015305c30054c02a4015b02190056c1fd4015b00ad005ac017c016b0285005ac02d401bf0853006fc033c01bf07e1006fc2f7401bf013106684033e117a00cf84628033e11a60832805ac0134016b0017005ac0044016b0049005ac170c016b04ff005ac125c016b0361005ac0dac016b0367005ac0d8c016b03a9005ac0d64016b00a9005ac1fd4016b0533005ac0a24016b00ad005ac017c016b0285005ac22f4016b0219005ac07f4016b0a07005ac259c016b019f005ac06ac016b0bbd005ac35ac0169) (ReplayFast.packedGroup 3 0x67842e8019e10b2006784b38019e140e006785338019e1bc2006782358019e1636006785af8019e153a006786fa8019e08d20067851f8019e0d4a006784718019e11c2031c8001c2adc000700170001c004400070abb0001c0134000704ff0001c0dac000703670001c0d8c000705c30001c0224000704970001c14cc000703a90001c08d4000701fd0001c0d84000702af0001c0d6400070c770001c012c000703650001c281c00070a670001c282c00070a0f0001c2af4000703690001c1a04000700030033c086400cf000d0033c09e400cf06870033c0b4c00cf00150033c06b400cf08650033c218c00cf01d70033c09ec00cf06890033c00fc00cf00810033c021c00cf00bf0033c01f400cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8984348022600ce0089824b802260752008981b08022606b2008981b280226140e008985338022615b6008982d78022616ba008981b480226129a0089859e802260d02008981ba8022619fa02868033c217c00cf0abb0033c06ac00cf0b310033c216400cf085d0033c35cc00cf0db30033c019c011303610044c0d74011300a30044c36840c11) (ReplayFast.packedGroup 1 0x3800b8000e00220003855d8000e09fe000381b58000e06ce000381b18000e0b860003800180226033e))))
def a11 : List (Nat × Nat) := [(1,0x15501e00e004802100e002e), (6,0xed672c38b9c08cba55407f83b81c80e006a02dc10806100f8064022004), (8,0x15501fc0f007002100e002e), (10,0x3b59c08d5e5d02aa03fc1dc0e406a02f813c09804801840a805001b808003e019), (18,0x3811974ba055409d04d82300b604f0260120079035818407c03b01b808003e019), (51,0x6b007f83c01c00af04f8240108031), (75,0x1fe0fd078038015e099), (84,0x1c08cba08003e81e40c205402800ec06e020), (103,0x7e83e41600a0), (111,0x70235785800fa079030814004001f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa50026c0dd4009b004d005ac2b0c016b00b5005dc0e7c0177008f005dc311c01770d47005dc1f8c017701d5005dc37740a8100b58447802d6111a00b5827f802d606d600b581b3802d606c600b581af802d606b600b58635802d61b0600b580ef802d60cf600b5868580e02014b0a670052c2c6c014b0a0b0052c2d34014b0a070052c2c7c014b09630052c0d94014b03690052c283c014b01bf0052c37fc014b036b0052c0d9c014b03630052c0d7c014b035b0052c22ec014b0b630052c3774014b08c70052c028c014b008f0052c311c014b003d0052c1f8c014b0cb902a04028e163600a384478028e111a00a384ac8028e124e00a384928028e073e00a3818a8028e186200a380b68028e02c600a3862f8028e0a2200a382f68028e061e00a3834e8028e18fe08b88026c13fc009b0a0b0026c2d34009b0abd0026c0dbc009b05430026c0d94009b03690026c1ce4009b0a070026c299c009b0b1f0026c258c009b0a0d0026c283c009b01bf0026c37fc009b05c30026c01340147008f0051c311c01470d470051c00f4014707e30051c075401470cb90051c377403bd004d80e68013605ae004d827f8013614ce004d858d801361562004d844780136111a004d850580136169a004d81ae80136141e004d81b28013606d2004d82e180136157a004d81b7801360a86004d84c580136140e004d81c1801360332004d81b58013606ce004d81b18013606be004d81ad80136073e004d84218013618d6004d818a801361b06004d823580136063a004d81c08013608d2004d800b80136003a004d82a0801361a22004d8002801360cae004d80328013609ea004d806880136059a004d82dd82b7a003b039f000ec2d34003b07e3000ec01440889001784ac8005e032e0017800e8005e175a001780b180d02000704ff0001c170c0007004d0001c005c000701ab0001c000c014702fd0051c25cc0147097d0051c25fc01470ba50051c213c014708f50051c2824014706810051c2bcc014703610051c0d74014704970051c0d64014709270051c028c014b09410052c21b4014b0de10052c2ea4014b03750052c04fc014b02fb0052c0294016b0dfd005ac2dbc016b0afd005ac16d4016b01a1005ac16bc016b09d5005ac0ae4016b095b005ac2744192100a580018029611ea00a585d28029609fe00a585048029606c200a5824b80296014600a586f08029612e600a5834080296124e00a5843680296128200a585d48029603a200a582348029606ea00a5817d80296009a00a5809f80296176e00a581ae8029606b200a584be8029612fe00a5857980296025200a5841e80296109e00a5847d80296119a00a580c58029605fe00a5800b802960b8600a5805a80296033e00a5805680296053a00a5824c802960fea00a582da8029613aa00a58052802ee020600bb808e802ee0ba200bb83d4802ee039600bb83aa802ee149200bb85dc802ee039e0752805ac0d84016b035d005ac0d64016b05b7005ac2654016b05c3005ac16c4016b05f9005ac02bc016b00bf005ac3354016b0c47005ac28c4016b0499005ac37e4016b002d005ac2484093500a380018028e09fe00a385048028e06c200a3824b8028e176e00a381ae8028e06b200a382e18028e12e600a380268028e025200a384c48028e12fa00a384bf8028e15e600a383408028e107a00a384278028e11f600a384668028e031600a3817e8028e002e00a380d58028e036200a38051802d61bfa00b585b7802d615fa00b585d7802d60b6a00b580d0802d60b5e00b582d8802d60f4e00b585a6802d6017e0c468051c170c014700030051c25cc014704c90051c1a7c014704ff0051c28740147097f0051c25f401470b010051c29540147004d0051c2334014706810051c2824014703610051c125c014708fb0051c005c014701ab0051c06c4014708f50051c249c01470bb70051c0d74014703590051c0f2c014704d30051c04a4014709890051c2bcc014707390051c0bfc014705b70051c028c016b019f005ac215c016b085b005ac0984016b033d005ac16d4016b01a3005ac02b4016b00b5005dc1864017708bd005dc35ac0177096f005dc14d4017705af005dc15cc0177013104a1402d606c200b5824c802d60c0e00b5804f82ee2015b01ab0056c215c015b085b0056c0cf4015b0c3b0056c2f2c015b09e303044028e031600a3827f8028e141200a381b08028e06ba00a381ac8028e0b6e00a384ca8028e0b8600a384b98028e099200a3834f8028e143a00a384bf8028e12fa00a385808028e14aa00a384668028e0d0200a3847d8028e035600a380d88028e176e00a380948028e131200a385798028e0b6200a382fc8028e014600ad82da802b6188e00ad805f802b6024e00ad826c802b6164e00ad8224802b605da048c8051c13fc01470a090051c0d840147035d0051c0d64014705f90051c16c4014705b70051c170c014709730051c13240147069f0051c28740147097f0051c25f401470b010051c2954014708cd0051c1a04014708fb0051c06ac014701b10051c23d4014709270051c2edc014707390051c0abc014703cb0051c0e2401470af30051c04a40147083d0051c213c01470ba50051c062c014701990051c21cc01470df90051c00440147049b0051c2e0c01470b710051c18240147001b0051c0b8c01470cbd0051c298c0147015f0051c18f4014704990051c0e2c0147048d0051c335401470a89054840046079600118269800460b860011841683252000700170001c06ac0007004d0001c13fc0007036b0001c0d9c000703630001c004400070abb0001c000c014709470051c028c015b04970056c0ea4015b03610056c0d64015b0a070056c299c015b0d570056c37bc015b0af90056c0864015b02270056c17cc015b01af0056c16c4015b00c30056c218c015b086b0056c09ec015b0c85013c4028e09fe00a380448028e06c200a381ae8028e06b200a380808028e10be00a3842a82cc20113086d0044c281c01130a670044c25040349) (ReplayFast.packedGroup 4 0x2ee09fe00bb855e802ee06de00bb82a1802ee012600bb8505802ee169a00bb81ac802ee06ba00bb81b2802ee06d200bb8507802ee124a00bb8001802ee037e00bb86ff802ee033200bb81b5802ee06ce00bb81b1802ee06be00bb81ad802ee0b8600bb8623802ee008200bb801f802ee007a00bb8093802ee190e00bb805a802ee03be00bb833d802ee0eba00bb84d5802ee0bb200bb81cf802ee170a00bb848a802ee0fc603a4805ac13fc016b0a07005ac299c016b0b1f005ac3824016b08c3005ac3774016b0b87005ac075417b9004d81ac8013606ba004d827f80136141e004d81b28013606d2004d82e180136157a004d81b7801360a86004d84c5801360d02004d8503801360006004d853380136163e004d870480136124a004d80df801361bfe004d80cc8013606d6004d81b38013606c6004d81af8013606b6004d858d8013616ca004d857a8013615ee004d81d280136009a00b580d0802d60b9a00b58023802d616b600b586ee802d619f200b5829a802d603aa00b5845d802d6073e00b581e7802d606ea00b5809a83612009b04ff0026c282c009b0b4d0026c0d74009b0abd0026c0dbc009b05430026c0d94009b03690026c1ce4009b06810026c281c009b0a670026c2c7c009b09630026c2834009b0a0f0026c06fc009b0dff0026c0664009b036b0026c0d9c009b03630026c0d7c009b035b0026c170c009b))
def a12 : List (Nat × Nat) := [(1,0x55407803800e002e), (8,0xd5e55407f03c010007003201840a803e01d807c03a011), (11,0x18d8bf255405d82dc15e08400f806402e004), (14,0x1c08db265e31a95501fa0be059017807403001680a404001f00e806402c004), (38,0xcba5d12aa03f81e00b7057827812008403800c005c01f), (68,0xd6065d07f82bc122084), (81,0x32f18d41f20e406f03501a00bc05b82bc10803a), (82,0x7023581974c6a55407c838416e0af04802100fe03001680a404001f), (86,0x2fc03b816e0af04f8240114031), (90,0x65d0bf03f81e00e104e82100e003e), (93,0xcba5d12aa03f81e00af04802100e003701800b804001f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0d0030c06fc00c30dff0030c0dac00c303670030c311c00c300410030c00fc00c301270030c02d400c3004d0030c0d6400c305b70030c16bc00c30061003ec186400fb08bb003ec2d8c00fb08e7003ec01f40177028b005dc1cf40177002d005dc0b7c01770625005dc0fc4017702d7005dc1dac01770379005dc064c0177049d005dc11e4093d007d81ac801f60b5e007d815c801f60b6e007d80cc801f60d0e007d8169801f60eba007d8231801f60db2007d837b801f606ee007d81a0801f6031e007d80ae801f602fa06768030c16bc00c302b90030c13fc00c30a0b0030c170c00c30a0f0030c0d9400c303690030c2d3400c30c470030c00fc00c300410030c066400c302db0030c1dec00c3073d0030c1e8c00c309ab0030c0a2c00c30e110030c12ec0e21004d8043801360102004d81b28013606d2004d81b18013606ba004d81d580136073e004d816980136003e004d815f8013600fa004d803d801360346004d807e801360aea004d82098013615a6004d80d380136006e03e48005c13fc00170a0f0005c0d94001703690005c170c00170abd0005c0dbc001705430005c262c00170a670005c249c00170a070005c000c00170b1f0005c382400170a0b0005c2494001701bf0005c37fc001701990005c0dac001703670005c0d8c0017000b0026c16dc009b05b10026c17dc009b0ac30026c2654009b0c870026c34d4009b01ad0026c024c009b008f0026c35ec009b09e10026c013400c303ab0030c0a2c00c302670030c097400c307090030c210c00c302d70030c342400c30ddd0030c2e1c00c309770030c07541c0d004d827f8013614ce004d849380136124a004d8005801360b6e004d8561801361c12004d85078013606ca004d81b4801360b86004d855e8013606de004d82a1801361316004d800180136037e004d86ff801360332004d82fb801360b62004d850580136132a004d8643801361a6a004d80d68013613c2004d8503801361b3a004d80478013600ca004d801e801360052004d801c80136163e004d84b18013606d6004d81b380136009a0061830c801861176006186ee8018616c6006182d780186118e006180518018606ba006184d6801860fd2049c8026c249c009b09250026c06b4009b09e10026c35ec009b01bf0026c37fc009b01990026c17dc009b05b10026c16dc009b0b1f0026c258c009b01cd0026c0b6c009b000f0026c127c009b07090026c3424009b08c30026c3774009b0b870026c07541c0d000f84ca8003e0332000f81b18003e06ba000f81cf8003e18d6000f800b8003e0b5e000f83868003e005604448005c13fc00170abd0005c0dbc001705430005c299c001709270005c382400170a0b0005c281c001709250005c000c001701bf0005c37fc001701990005c0dac001703670005c0d8c0017035f0005c0d6c001703590005c0d740017004d0005c07ac001709950005c02ec001702370005c003c001701a10005c17340017000b0030c2d6c00c30ddd0030c091400c301d50030c246400c30a7d0030c03d400c3039f0030c2e1400c30c730030c245400c305dd0030c08b400c308070030c340400c30a0104da4003e09fe000f85058003e132a000f85618003e06b2000f81ae8003e14ce000f84938003e140e000f84928003e0006000f80df8003e1bfe000f80cc8003e06d6000f81b38003e06c6000f81af8003e06b6000f86438003e0072000f80148003e00ca000f8007801861232006186ee801860a72006182ed8018608c6006181eb801860c8e006181cf80186170a0061863980186122a006182ee81e7a001f00030007c06fc001f0dff0007c13fc001f0a0b0007c2654001f0c870007c0484001f02d30007c2b0c001f0abd0007c0dbc001f05430007c299c001f09270007c0d94001f03690007c3824001f0a070007c2494001f01990007c0dac001f03670007c0d8c001f035f0007c0d6c001f05c30007c03d4001f000f0030c367400c30c330030c06b400c302390030c02d400c309230030c14e400c305db0030c12ec00c309b302f24003e0006000f80df8003e1bfe000f827f8003e1416000f84ca8003e190e000f80328003e00ba000f85618003e141a000f81b58003e06ce000f81b18003e109a000f84888003e15ea000f857b8003e0cb6000f83cd8003e0dce000f84da8003e001e006183188018601b60061803081042017704ff005dc282c0177004d005dc07ac01770995005dc299c01770a07005dc249401770003005dc06fc01770dff005dc06640177036b005dc0d9c01770363005dc0d7c0177035b005dc2c6c01770b65005dc244401770af5005dc2bdc01770005005dc02ec018701a10061c173401870b5b0061c3774018702450061c0754018709190061c3404018707d90061c2804136900bb80df802ee1bfe00bb8002802ee05ae00bb8447802ee09fe00bb8505802ee132a00bb8561802ee141e00bb81b2802ee06d200bb82e1802ee157a00bb81b7802ee0a8600bb84c5802ee0e7200bb8157802ee0d0200bb8533802ee124e00bb8503802ee163e00bb8704802ee124a00bb8643802ee0ca200bb8090802ee00ba00bb8032802ee01c200bb808a802ee038a00bb8228802ee034600bb817a802ee07b200bb81c5802ee034e00bb84b0802ee02e600bb834e802ee044200bb80bc802ee118600bb8440802ee1bba00bb85c3802ee1a9200bb80ea802ee123200bb8122802ee0c760e048026c0d64009b04ff0026c283c009b03650026c0da4009b05c30026c2af4009b036f0026c150c009b098b0026c1a04009b0e090026c282c009b0a670026c281c009b00030026c06fc009b0dff0026c0664009b036b0026c0d9c009b03630026c0d7c009b035b0026c2d34009b004d005dc0eac01770093005dc0b4c0177001f005dc02ec018701a10061c173401870b5b0061c3774018700b50061c14d4018701d50061c22ec018701270061c04d4018701370061c1adc018703750061c111c018702c10061c0b14018706210061c1ed40975) (ReplayFast.packedGroup 3 0xca0803ec03d400fb02bf003ec13fc00fb0a0f003ec0d9400fb0369003ec170c00fb098b003ec0cdc00fb0923003ec044400fb048d003ec2b7c00fb005703c94018609fe0061853380186124e006184928018618660061858d8018606ca006181b4801860d020061870480186140e006180df801861bfe006180cc8018606d6006181b38018606c6006181af8018606b600618030801f60342007d82e6801f6008e007d85ad801f61bba007d81f4801f60402007d845d8358a00c304ff0030c282c00c30b4d0030c281c00c30a670030c367400c301ad0030c249c00c309250030c30cc00c30b1b0030c283c00c303650030c0da400c305c30030c2af400c3036f0030c150c00c3098b0030c1ce400c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36b000dc0d9c00370363000dc0d7c0037035b000dc0664003705db000dc14e400370927000dc2494003701ab000dc30cc00370239000dc07ac003701a9000dc006c0177081b005dc2f4c0177023b005dc26d4017708b9005dc247c01770cf7005dc229c017703fb01ce401f605be007d8169801f60b86007d8002801f600fa00bb8092802ee0246) (ReplayFast.packedGroup 0 0xdc13fc0037))))
def a13 : List (Nat × Nat) := [(5,0x1974aa80fe07802bc13c09004201c006002e), (7,0x65e2fc9740aa811e08c03901bc0d406802dc15e08402f00e807002000f8064022004), (13,0xaa830007803901bc0d005782a413c09c04a0240108079038014006202d010007803200e), (38,0xe8070232f1974bf211f07702e816c0b005782380fe06402a00f803e019), (48,0x32e95501fc0f007082c015e09e04802100e001f), (62,0x19741e007f03c81c00dc03e01d80dc05202000e8064028011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7183b5801c613c2007184e9801c60f3202508030c002c00c303610030c0d7400c303590030c16dc00c305b10030c236400c300030030c06fc00c30dff0030c066400c305f70030c249400c30a6b0030c258c00c30b1f0030c00e400c305af0030c230c00c308810030c377400c30b870030c075400c308bb0030c01c400c30061006dc06ac01b70d9d006dc2c6c01b701ad006dc27cc01b70687006dc036c020306190080c0dd4020302a70080c0a94020306810080c23540203096d0080c146c020304ad0080c049c020309e9019f4036e057e00db81698036e11b200db80688036e06e600db82a18036e055200db83408036e0d0600db84fc8036e12a600db839f8036e153e00db80408036e01fe00db808b8036e137600db83308036e0efe0ad48068c0afc01a308d50068c03d401a3051b0068c020400f5006184a48018606c2006181ae8018606b2006182d88018611b20061800180186037e006186ff801860332006182e18018600c200d1824c803460dda00d1834380346018600d181b98034606e200d1805d8034606ea00d1815f8034605a600d1807a80346146e00d1869e801ea018706810061c1a0c018709f90061c26c4018709530061c00f40e7d00b3846a802ce01ea09288030c236400c3035d0030c000c00c301bf0030c37fc00c309590030c223400c3088f0030c2d9400c30d610030c127400c302bd0030c02cc00c302a90030c0a9c00c307d90030402ce057a00b380df802ce1bfe00b3816b802ce05ba00b3846c802ce09fe00b3846a802ce011e00b3805d802ce016600c3859c8030e044a00c3801e8030e00ba00c38032832da017705c3005dc27e4017708ff005dc240401770b0b005dc1ce401770121061c402ce011e00b3846a802ce057a00b380df802ce1bfe00b3816b802ce05ba00b38059802ee136200bb801e802ee00ba00bb8032832da0167008f0059c2354016701bf0059c37fc016706810059c0dc4016703cf0059c2c8c016701230059c049c0167012b0059c04bc0167052b0603401c61bba0071845d801c603aa00718461801c6163e007185c3801c612c6007181b0801c606ba007181ac801c60b6e007182d8801c611b2007180df801c61bfe007180cc801c60bee00718493801c60936007185c1801c6122a00718635801c6093e00718304801c600e200b3830c802ce06ea00b38153802ce09a600b38340802ce11aa00b38378802ce161a00b3801e826c200e304990038c0d7400e3049d0038c0d6400e305b10038c236400e306e50038c018400e308d50038c1bc400e300f504944018606e60061814d8018605520061834080186123e0061866c8128200730361001cc0d7400730359001cc16dc007305b1001cc236400730199001cc17dc00730927001cc2494007302b9001cc006c00730949001cc32140073002d001cc0b7c007309f3001cc3674007309e1001cc06ac007309ad001cc1c2400730013025a4006e06c2001b81ae8006e06b2001b82db8006e0b62001b846c8006e0332001b82fb8006e0936001b84238006e1706001b848a8006e093e001b83048006e093a001b83848006e0026001b81718006e05ae001b815e8006e0c9e001b84c78006e0346001b80328006e07b2001b80d381152001700030005c13fc00170a070005c299c00170b1f0005c249c0017000b000dc21440037085705564002e06ca000b81b48002e0d02000b827f8002e14ce000b84938002e1c12000b84928002e0006000b80df8002e1bfe000b81b58002e06ce000b81b18002e06be000b81ad8002e0016001b80d58006e1636001b86198006e00c2001b80f58006e046e001b811c8006e0062001b82c38006a00630a070018c299c00630b1f0018c230c00630ddd0018c2e1c006308bb06b14006e09fe001b85338006e0016001b80d58006e1636001b80018006e00c2001b811b8006e124e001b84928006e1866001b811c8006e057e001b80df8006e1bfe001b81698006e1416001b80f58006e132a001b85618006e0b62001b83528006e140e001b86ce8006e035a001b855e8006e06de001b82a18006e163e001b84b18006e1c12001b85068006e0332001b836a8006e06d6001b81b38006e06c6001b81af8006e06b6001b82358006e0a72001b82ed8006e05be001b800d800c6123200318121800c60062003981d2800e60072007181d3801c60f96007183b9801c617e2007182a3801c60682007180e4801c607820462801cc0d9c00730363001cc0d7c0073035b001cc14e4007302d3001cc249c00730925001cc30cc00730b1b001cc0664007301a9001cc2f4c007308b9001cc34ec00730377001cc001c00730553001cc00e400e300290038c18940d190031827f800c606d6003181b3800c606c6003181af800c606b60031829c800c605a6003182d8800c6141600318533800c6140e003180cc800c600e200318002800c6074e0031803e800c6048a00318018802ce024a00b38091802ce0c4a068c8018c0424006304ff0018c283c006303650018c0da4006305c30018c262c00630a0d0018c0cdc006309c50018c03ec00630ad30018c18c4006304d50018c00c4016700b3005dc242408fd007d819a801f6030e007d83f982292003704ff000dc299c00370927000dc2494003701ab000dc30cc00370061000dc08e40037036b000dc0d9c00370363000dc0d7c0037035b000dc14e4003702df000dc06fc00370dff000dc0664003705db000dc281c0037046b000dc258c00370e09000dc0e8400370a0f000dc0d9400370369000dc170c00370abd000dc0dbc00370543000dc262c003703af000dc0d5400370b1f000dc07ac00370ac3000dc0efc00370353000dc2c6c00370237000dc0afc003702d3000dc282c00370995000dc16c4003706a5000dc3674003701ad000dc1a04003701cd000dc358c003708c5000dc21f400370b5b000dc0eec003708d1000dc0edc0037034f000dc0d2c00370349000dc01f4003703a5000dc006c017703a7005dc380c01770d77005dc349c0d35) (ReplayFast.packedGroup 3 0xdb802081cf200e3035d0038c127400e303590038c16dc00e309210038c2e6c00e304990038c182417990061800180186124e00618030801c610a200718517801c610ae0071858f82ab200c3000b0030c0d8400c3035d0030c0d6400c300030030c13fc00c300610038c0c8400e308990038c228400e3089f0038c22bc00e30b010038c2c5c00e30071006dc16bc01b708c3006dc220401b70427006dc280c01b7042f006dc054401b70acd01e4401c606c2007181ae801c606b2007180df801c61bfe007180cc801c60bee007182d8801c6124e007182db801c6124a0071815c801c600360071853f801c6129200718642801c6005a0071816f801c600820071801f801c613e600718257801c60eb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49d006dc233c01b7083b006dc06fc01b70dff006dc211c01b70977006dc2e6c01b70375006dc1f9401b7049f006dc182401b706e5006dc33641495007181b0801c606ba007181ac801c60332007182fb801c60b620071824e801c605ae007182db801c60daa007182d6801c608d6007181ef801c60572007180388036e093600db80478036e14fe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9f7006dc1a0401b70003006dc230c01b708f9006dc258c01b70c7d006dc0dc401b7035d006dc0d6401b705b7006dc13fc01b7092b006dc24b401b70b17006dc265401b7) (ReplayFast.packedGroup 0 0x1b7))))))
def a14 : List (Nat × Nat) := [(5,0x65d2aa03f81e00af04802100e002e), (13,0xcb80ee07082bc13c09004700e803a019), (24,0xed66b032e83f81c209d04201b8076037), (28,0x19701c80e106a02bc13c09004200b803a019), (48,0x55407f03c01c80af04802100e002e), (56,0x32e15501e80ec06a02a014809e04e024010807f02800b803200e), (62,0x10007e83e41c80e106a02b411c084), (89,0xb603f81e407c037014807c032011), (93,0x3c010007f03800f8076030010004401c005), (97,0x3b51b0caa80f003800ec06e030010007c032011), (104,0x2d80fe07901f00ec070037010007c02c00e), (109,0x6342aa03f81e00e505d82bc15009d04801c005c020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358440829d2006700030019c13fc00670a090019c0d84006704970019c23d4006709270019c31bc006701290019c170c006709730019c062c00670bb70019c2654006701bf0019c37fc00670c470019c00f40067002b0019c2524006700410019c0d74006703590019c00640067073d0019c3214006701ab0019c0b5c006709f30019c126400670c3d024e400ae06c2002b81ae800ae0936002b848a800ae17060cfe8005c000c001701bf0005c37fc001701990005c13fc0017036b0005c0d9c001703630005c002c005704970015c0ea400570e1f0015c0d84005703590015c0d9400570a070015c299c005703690015c3774005706810015c089c005702b90015c00cc005707170015c00ac006b0195001ac21ec006b0e01001ac3894006b0b63001ac2d6c006b0265001ac0a14006b0287001ac1f94006b07db001ac203c13550033824b800ce06c2003381b2800ce06d200338340800ce1c120033827f800ce14ce00338503800ce10a200338597800ce1686003385b1800ce16b60033813d800ce1ac602788015c000c005701bf0015c002c00570e1f0015c13fc005704970015c0d8400570a070015c299c00570ddd0015c0dac005703670015c0d8c005703a90015c0d6400570dff0015c0664005701fd0015c169400570a0b0015c265400570ac30015c089c005702b90015c283c005702890015c170c005703650015c0da40057098b0015c2c7c005709630015c3824005702350015c00cc0057002b001ac023c006b0a7f001ac00b4006b02df001ac3574006b0041001ac00fc006b04af001ac1714006b076b001ac06ac006b0799001ac09fc006b0265001ac0964006b091f001ac2a14006b0e190701400ce046a0033827f800ce092e003381b0800ce1416003380fe800ce132a00338001800ce037e003386ff800ce057200338507800ce0b86003381b2800ce06d2003384c5800ce0d02003381b5800ce06ce003381b1800ce0752003381ac800ce03320033813c800ce0d0e00338169800ce01260033864b800ce0b3e003383d1800ce008200338040800ce0e1200338003800ce0ab600338424800ce04fa00338160800ce05ce003385c0801ea0057027b0015c210c005702350015c000c005701bf0015c387c005704ff0015c125c005703610015c281c00570a670015c37740057036b0015c0d9c005703630015c0ea4005703590015c37fc005701990015c07f4005705a50015c282c005709950015c089c005703650015c0da400570a0f0015c0e0c005705c30015c25640057088d0015c2114005703150015c21e4005701ab0015c321c0057003d0015c00cc005708170015c11140057002f0015c00ac006b03d7001ac0de4006b018d040c400ce0006003380df800ce1c3e0033827f800ce092e003381b0800ce140e00338533800ce1bba003381b5800ce06ce003381b1800ce0752003381ac800ce1bfe003380cc800ce03fa003382d2800ce1416003384ca800ce04f600338421800ce108a00338446800ce10f2003380d5800ce190e00338014800ce12b20033811a800ce141e003382e1800ce04b200338210800ce05ae0033869b81bca001700030005c06fc00170dff0005c13fc001705c30005c002c0067087f0019c036c0067032f0019c07040067092b0019c20fc006709f70019c24b4006708f90019c23dc0067083b0019c233c00670a670019c2e9c006706810019c1ce400670b010019c2c5c00670c210019c00cc006b0b4b05ac400ce06c2003381ae800ce06b2003381e5800ce1326003384b1800ce10fe00338448800ce10f600338522800ce032600338492800ce081e003382d8800ce169a00338081800ce11860033860a800ce159e0033863e800ce029e00338181800ce06e2003381bc800ce006a0033824d800ce164a003380198042e16a6010b824c8042e0fca0ab2801ac230c006b0963001ac31f4006b035d001ac0d64006b05b1001ac0e0c006b0847001ac25dc006b0d8d001ac1054006b0375001ac1f94006b0319001ac2234006b01a7001ac12c4006b06f1001ac0e1c006b0cbf001ac00d40217090702404040e06c2010381ae8040e06b2010382d88040e169a010380c98040e037e010386ff8040e0332010382358040e0e2e010382d78040e02020103824d8040e011e010381f88040e00820c468080c2494020308470080c245402030b9b0080c24840203072901fe4036e112200db843f8036e10f600db84928036e033200db827f8036e124e00db858d8036e186600db86528036e0bea00db80d68036e00c200db84fe8036e113200db84518036e113e00db84578036e140e00db85168036e079600db83408036e0e7200db82068036e176200db85808036e06c200db824d8036e03aa00db845d8036e132600db80de8036e06ba00db824c8036e06b200db83438036e05a600db815f81ada00c3087f0030c21ec00c30a450030c103c00c309630030c2b8400c30aff0030c297c00c30d1b0030c22e400c308a70030c0c1407cd000b84928002e0006000b80df8002e1bfe000b80cc8002e09fe000b80058018606c2006181ae8018606b2006182db8018600c200db81978036e038200db84958036e107e00db84fb8036e125a00db847c8036e11ee00db86d08036e079600db83408036e0e7200db86128036e160200db84b18036e093a00db83848036e132600db86108036e05ae00db806d8040610a2010186518040610ae010185a1804060806010187058040609360101824c804060dde010185a980406032e0101859d80406057e06b6806dc002c01b70361006dc0d7401b70359006dc16dc01b704ff006dc018401b7092b006dc24b401b70b17006dc265401b70003006dc06fc01b70dff006dc066401b70da1006dc1c2401b70b01006dc309401b70ba7006dc233c01b7083b006dc23dc01b708f9006dc27dc01b705c3006dc16c401b705f7006dc01c401b708c3006dc036c0203049b0080c023c02030c470080c00f402030cff0080c112c020308390080c064c15c5) (ReplayFast.packedGroup 3 0x3f0020c0674008308c30020c320400830c7d0020c25c4008304990020c0dc4008307e50559400fe0336003f81ae800fe06b2003f82db800fe092e003f80cc800fe0b5e003f8237800fe0646003f8236800fe111a003f8056800fe0c8a0d66801ac067c006b0361001ac0d74006b0359001ac16dc006b0497001ac2ee4006b049b001ac2fdc006b0915001ac2dc4006b06090322400ce03160033827f800ce1412003381b0800ce06ba003381ac800ce0b6e003384ca800ce18de0033847a800ce092e00338493800ce176e00338094800ce12e600338001800ce037e003386ff800ce0332003382e1800ce0b62003382fb800ce188e0033801e800ce0056003384a4800ce0066003582d7800d61186))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9730020c1ce400830a1d0020c25fc0083097d0020c2c04008303cb0020c264c008300030020c2e94008309630020c3084008306810020c20f4008308cd0020c062c008302ff0020c0bf4008301bf0020c37fc008305b70020c31bc008309950020c00cc008308510020c215c0083085b0020c2a5c00830cc30020c066c008300350020c25240083) (ReplayFast.packedGroup 1 0x20c002c008308f50020c13fc00830a090020c0d84008304970020c249c0083035d0020c0d640083))))
def a15 : List (Nat × Nat) := [(5,0xaa80fe07802100e002e), (21,0xcb855408803b81c20af02800e8040011), (25,0x15501e009e04802140e002e), (26,0x65c072038414809f04802300a003a017006803200e), (31,0x18d01dc0ba050027c13809b04b824011408602800b803200e), (32,0xaa80fe07802400e002e), (48,0xee07203841a80b004c024411c084), (128,0xc680f407603841980bb05802bc14809c04a023410802e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49b002ac023c00ab00550053c2704014f05af0053c0c44014f026f0053c0754014f01030053c06ac014f0b1b0053c1264014f010b0053c029c018b061b0062c098c018b0ddb0062c1c74018b02e10062c0424018b0ded0062c1c04018b07030062c264c018b056f0062c021c018b098d05194029e011e00a7846c8029e11ca00a780538031601ea00c5816a8031601a200c5815d80316161200c582c2803160c0e00c580dc80316018a0ac88085c002c021703610085c13fc0217036b0085c0d9c021703630085c000c021705f10085c302c0217035d0085c0d640217072b0085c27dc021708270085c184402170ab70085c1cec021705430085c2394021706150085c17e4021705b50085c00cc0217049b0085c023c021707350085c0154021709c10085c16bc021708730085c09bc021701d50085c040c021701ab0085c2c6c021704990085c230c021708310085c236402170bd70085c2094021706090085c1bac0217010b0088c186c02230ddb06e54042e0622010b80478042e039a010b80688042e084a010b80cb8042e0ff6010b84af82292020703110081c230c020708d90081c1d040207003d0081c02fc0207043b0081c116c0207018f0081c06e4126d005580478015611b2005584fb8015611ca0055853f801560e8e0055832c80156017e005581318015613760055809d81ef2006708730019c209c006706150019c2364006706110019c0d74006703590019c17e40067072b0019c27dc0067073b0019c150c006708e50019c2adc00670c0b0019c2f5c006708430019c211c00670acd0019c277c0067049f0019c1824006708250019c00cc00ab08dd002ac2d1400ab0311002ac09bc00ab06f1002ac075400ab0741002ac00f400ab059d002ac252c137500338605800ce06b200338395800ce13ee00338423800ce13be00338412800ce159a00338304800ce093e00338413800ce0c2a0033846c800ce0c22003382fc800ce0e76003382a1800ce11ca0033855b800ce0e6a00338309800ce1022003385e7800ce0012003384a1800ce1376003381188098a00170ab70005c000c001706110005c209c001704ff0005c0dac001703670005c0d8c001705f10005c302c00170bd70005c0d7c001703650005c299c001703690005c249c0017072b0005c002c006700490019c246c00670b330019c2d7c00670c2b0019c2ff4006706130019c2094006708230019c0e9c0067004f0019c0ae4006702e30019c272c006700050019c1e5c1355000b81b28002e06d2000b839c8002e0796000b827f8002e14ce000b80018002e0e76000b82a18002e0c22000b84728002e156e000b84138002e06d6000b81b38002e06c6000b82f88002e0e6a000b86058002e0b86000b830a8002e11b2000b80258002e00aa000b80198002e035a000b80478002e13be000b80058040e104a010385c88040e0172010380c08040e185e0103809c8098a006703650019c0da400670e090019c283400670a0f0019c299c006708e50019c094c006702630019c04e40067065d0019c04c41425000b80018002e0b86000b81b28002e06d2000b82658002e0bde000b827f8002e06d6000b81b38002e06c6000b81af8002e06b6000b81e58002e0e72000b826b8002e0b56000b81c88002e10e6000b83088002e1816000b82f88002e0e76000b82a18002e11ca000b84138002e0c2a000b80258002e00aa000b846c8002e0e56000b81ac8002e06ba000b87048002e141a000b85078002e14ce000b855b8002e124a000b839a8002e17ae000b85c28002e073e000b84218002e108e000b8005800ce1052003381c9800ce168e0033843b800ce0622003381d5800ce03aa00338049800ce04a6003383a0800ce04c6003380938197200170a670005c2394001700130005c10e4001700b90005c06040017094301314000e09fe000380018002e001600338081800ce1412003381b0800ce092e0033851c800ce1b2600328081c002c020700030081c042c02070a3900814042e0006010b80058042e10ce010b80df8042e1bfe010b827f8042e06d6010b81b38042e06c6010b824b8042e0752010b81b08042e06b2010b85038042e14ce010b86c08042e163e010b859f8042e1bba010b849e8042e04f6010b813c8042e044e010b86428042e0b62010b84288042e10d20aac8081c2224020708670081c06fc02070dff0081c0664020704ff0081c170c02070d930081c21c40207086d0081c101402070da50081c0d840207035d0081c0d64020705b70081c16c4020700db0081c0cc40207092b0081c24b4020708f90081c368402070b170081c3094020701030085c25240217010b0088c230c022308810088c2e2c022309f50088c0c640b1d010b824e8042e05ae010b81ac8042e0b6e010b82d78042e05be010b83318042e0356010b86ba81822020704ff0081c21b402070da50081c0d840207035d0081c1274020703590081c16dc0207092b0081c24b402070c250081c27dc020706810081c23e402070d930081c16c4020708d90081c0664020705f70081c21c4020701d30081c126c02070d150081c2e0c02070bbb0081c0dd40207049f0081c182402070cd90081c196c149500db84368036e1b4a00db81b08036e06ba00db81ac8036e0b6e00db86c98036e0b6200db846c8036e037e00db86ff8036e033200db82fb8036e10e200db84928036e111200db84338036e163a00db84e48036e093e00db83848036e093a00db83048036e05ae00db80208036e00f600db818f8036e064200db80da8036e13fa00db84518036e113e00db84578036e13b200db81558036e144600db858b8036e0b5e00db86848036e0fc60a8c803dc252400f70361003dc222400f70867003dc2cfc00f70ddd003dc1bb41525004181b08010606ba004181ac8010610e2004186c9801061112004184338010609360041800d8010618f6004182d78010611020a208005c000c001704ff0005c002c00830a090020c0d84008304970020c010400f7087b003dc224416dd) (ReplayFast.packedGroup 3 0x5584b280156017e09c68010c23640043043b0010c270c0043003d0010c0adc00430021002ac26340d51002980cc800a606b200298395800a613ee00298493800a6104e00298605800a6124a00298423800a60d5a002984ef800a6035600298412800a60e120029816b800a60876002980148015600ba005583af8015609be005582f7801560b5a03568019c000c006708270019c1854006708d90019c18440067000b0019c0d840067035d0019c0d64006705f90019c1cb40067069f0019c0dfc0067072b0019c27dc0067096d0019c1cec006705430019c239400670ab70019c13fc0067036b0019c0d9c006703630019c17c4006707350019c302c00670bd70019c16d4006708730019c00cc00ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7830a8001e00160007827f8001e06d6000781b38001e06c6000782f88001e156e000781b08001e06ba000783088001e06b2000782fc8001e104e0007846c8001e0066000780148001e0936000780478001e0332000783958001e13ee0007839a8001e1816000783848001e000e005584ef801561376005584f98015607de005583438015604c6) (ReplayFast.packedGroup 0 0x1e00060007839d8001e0a86))))
def a16 : List (Nat × Nat) := [(1,0x2aa03c00e002e), (3,0x7f03c01c009e04801c005c009), (5,0x19741fc0f007002400e002e), (16,0xf003901c00c205402800f8076030010007c032011005002000c004), (20,0x17e0aaa0f005d82bc120070028008003200e), (25,0x7f03c01c009e04801c005c018), (32,0x65c07f83901c20af0480238074019), (61,0x19701fe0ee07203841a809e04c024010803b), (109,0x70235815501fe0e407082bc120084), (129,0x50027413208003081780a003e018008003e011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x586f0800160c36000584a080016124e0005839a8001617520005858e80016104e000584928001609fe000582e1800160c220005855b8001600520005830a8001600ce00058599800161682000583098001610460005802780016000a0033867e800ce1022003381b080d72005306110014c170c00530c770014c23640053004b0014c002c005303610014c0d74005303590014c127c0053072b0014c33640053059504dd4002e0e6a000b827f8002e06d6000b81b38002e06c6000b81af8002e06ca000b81388002e06d2000b81d381caa000f04ff0003c0dac000f03670003c0d8c000f00030003c17c4000f001f0003c249c000f0c0b0003c2f5c000f00070005c002c00530b1f0014c21440053085705564007e09fe001f84fb8007e14ce001f83958007e06c2001f81ae80d62002709630009c2c7c12d5000b80018002e17ae000b80038002e12c6000b839d8002e0a86000b84138002e09fe000b81b58002e06ce000b81b18002e0be2000b839a8002e1816000b830a8002e11b2000b80058004e06c2001381ae8004e06b2001383958004e0e5a0013836d8004e0e62001383998004e13ee001384fd8004e0026001f824d8007e011e001f800f800a61046002982fb800a60072002982d7800a61186002986ee800a618fa002980ea800a61176002981b8800a60c3600298170800a602120029817d800a60e0600298587800a6010e002982c6800a6131a06a8800fc000c003f073b000fc150c003f000b000fc126c003f008f000fc0d84003f035d000fc0d64003f072b000fc27dc003f04ff000fc0dac003f0367000fc0d8c003f05f1000fc1cd4003f0d8b000fc36ec003f0371000fc1f94003f061b000fc0b84003f0109000fc1c0c003f0087000fc04bc003f0a7f000fc294c003f05af000fc27cc1b7d001381b08004e06ba001381ac8004e0e56001384fb8004e104e001386318004e0c2a0013846c8004e18160013848a8004e159a001383048004e0026001f84118007e0bee00288009c0d840027035d0009c302c002703590009c1cac002709f70009c2b340027049f0009c2454002708250009c0af400270a3f0009c211c002708430009c2f5c00270b1f0009c249c0027096d0009c318c002707330009c1cc4002706db0009c1cb4002708d90009c1cec002705430009c1cd400270d8b0009c33ec00270d9b0009c36ec002703710009c1f94002706130009c36f40027061b0009c0b94002702fb0009c010c0027078b0009c004c003f0499000fc14a4003f066b000fc190c0789000b80018002e0e76000b82a18002e11aa000b846c8002e1816000b827f8002e06d6000b81b38002e06c6000b82f88002e124a000b82e18002e06ca000b85338002e141e000b85068002e06d2000b84938002e0e56000b839c8002e06b2000b80058007e1292001f80478007e0066001f84118007e008e001f80248007e0356001f858d8007e0756001f80268007e003e051a8024c000c009304ff0024c0dac009303670024c0d8c009305f10024c002c009300330024c208c009300470024c1cec009305430024c023c0093035f0024c0d6c009303650024c0da4009307390024c0f2c009304d70024c16ac009305c30024c132c009305ef0024c1cac009303590024c3824009308d50024c2364009307350024c302c0093003d0024c0e4c009308c30024c00c4009300b50024c35e4009301210024c213400930b910412400f6008e003d81b2800f606d2003d8507800f611b2003d862a800f614ee003d801e80126134609aa8019c1cec006705430019c023c006709490019c13fc0067036b0019c0d9c006703630019c0d7c0067035b0019c0d94006703690019c1ce4006703cb0019c135c006705ab0019c170c006704cb0019c17bc0067072b0019c0d6400670c0b0019c2f5c00670a670019c2c7c00670a0f0019c258c006707350019c362c006708830019c36ec006703710019c1f940067061b0019c0a8400670ddf0019c29fc00670bd901c94002e0006000b81b28002e06d2000b83958002e06b2000b81ae8002e09fe000b81b58002e06ce000b81b18002e06be000b81ad8002e0e72000b81e58002e09ae000b82d58002e0b86000b82658002e0bde000b86058002e17ae000b85338002e163e000b82f88002e124e000b846c8002e0e76000b82a18002e124a000b85c28002e073e000b86398002e108e000b848a8002e0d5a000b84128002e0bba000b80d58002e001600338411800ce008e0033816b800ce000a003385c8800ce02420033802e800ce00ca0033837e800ce0346003381ec800ce034e003380b9800ce07260033805a800ce19f20033804980eaa001704ff0005c299c001709270005c211c00170c0b0005c2494001706ad0005c06ac001709150005c2094001708430005c0d94001703690005c1cac001703590005c1ce4001703cb0005c135c001705c30005c132c00170bd70005c2c7c00170e090005c283400170a0f0005c1cec001705430005c2354001707350005c0dac001703670005c0d8c00170d8b0005c33ec00170dbb0005c0dc4001707e50005c186c00170dbd0005c375c0017066d01d54001e0006000784138001e09fe000781b58001e06ce000781b18001e0be2000786058001e17ae000783088001e156e000780058001e06c2000781ae8001e06b2000783958001e13ee000784938001e000e00338024800ce10ae0033848d800ce1666003385af800ce185600338698800ce17fa0033838482042000f00030003c002c000f03610003c0d74000f03590003c1cac000f09fb0003c27dc000f07330003c1cc4000f06db0003c1cb4000f0ab70003c1844000f073b0003c150c000f08270003c13fc000f036b0003c0d9c000f03630003c17c4000f07350003c302c000f06150003c17e4000f08d90003c00cc000f01990003c00a4000f049b0003c023c000f0007002ac008400ab01ab002ac2c6c00ab0499002ac0fbc00ab0687002ac098c00ab0965002ac0b8400ab0109002ac021c0e05) (ReplayFast.packedGroup 4 0x5849380016108e00058492800160d5a000580d58001613be000580cc800161bfe0005846b800160006000584498001606ca000581b480016079600058269800161c12000581b58001606ce000581b180016170a000581af8001606b6000581d2800160a82000586a2800161356000581c0800160f060005806b80016000a003380ea800ce02820033809e800ce042a0033830e800ce1b5604768002c249c000b08470002c2494000b06ad0002c06ac000b0e090002c10fc000b00e70002c03bc000b0daf0002c31d4000b026302634000e09fe000381b58000e06ce000381b18000e0006000585eb800161816000582f880016124a0005800f80016124e00058002800ce11220033857c800ce1bde0033858d800ce1866003386fd800ce0c2600338411800ce00520033830a800ce16960b588014c13fc0053036b0014c0d9c005300070014c0d640053072b0014c0da4005303650014c0d840053049b0014c32140931000781b18001e06ba000781d58001e190a039e8002c13fc000b036b0002c0d9c000b03630002c000c000b05f10002c007c000b09270002c302c000b0bd70002c001c000b09410002c21b4000b0ba10002c001400530b1f0014c219c00530d930014c360400530da50014c377400530c830014c2afc0053049b0014c36440053007b0014c220c16a10005860580016003e000584368001613be000584128001617ae))
def a17 : List (Nat × Nat) := [(1,0x3c00e002e), (2,0x3581974ba255407f03c01c80e005d82bc13c09c04c824010803a017008003e010), (3,0x1978bf20ba05b007c03a019), (5,0x1974aaa0ff07802f81580700308178052020), (9,0x3901c20d4065031815e084), (15,0x2aa83c01ca070), (20,0x2aa83c01740b6038007c03a019), (30,0x1c08d6065d02f00f807603000f8074032011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d81b18017606be005d850680176141e005d81b28017606d2005d863a80176017e005d80778017615da005d8638801761af603a68017c2834005f0a0f0017c235c005f03650017c0da4005f013d0017c023c005f07470017c2bb4005f00bf0017c049c005f0c490017c098c1925000580cc800161bfe0005846b80016000600058449800161c1200058002800be094a002f81af800be06b6002f8359800be018a002f846c800be0222002f82d7800be00ba002f81f0800be098e002f81b9800be027a002f8019800be017e002f8098800be0172002f8697800be00ca002f80d5800be1636002f808a800be13be002f80d6800be0972002f84b2800be19da002f845b800be005e011784f98045e05d60117852880e7a022b04a5008ac0d7c022b0593008ac096c022b0d7b06764019601720065805f8019619be006585e780196193e006581cf80196135a0065858d81bc200bb0199002ec37fc00bb08d7002ec0d9400bb0369002ec0f2c00bb04d3002ec0dac00bb0a0b002ec0d9c00bb039f002ec0d7400bb005d0032c06ac00cb00750032c37ac00cb00770032c2c6c00cb08350032c35ec00cb049d0032c31e400cb04990032c1d2400cb05ed0032c064400cb01670032c312c00cb060b0032c02fc00cb03810032c02d400cb076f02a24017606d6005d81b380176073e005d81ae80176140e005d846c8017611ae005d844980176124e005d81b28017606d2005d81e58017609a6005d834c801761c12005d8492801761ad2005d802e8019600ca0115805c80456016a011581b980456098e0115863a804561a6a011580ea804560286011580a080456035a011586bd80456052e011581a18045613be0115813480456030e0115824e80456057a011580b98045606ee011580d38045601ae0115826280456034603d88088c12940223035f0088c066402230dff0088c0d640223035d0088c0e7c022303670088c0dac022303e10088c131c022303730088c04f40223010b0088c01d4022300770088c0e9c022303a50088c35ec02230c5b066d4042e06ce010b81b58042e07c2010b82638042e06e6010b809e8042e149e010b850f8042e1a5a010b86f18042e181a02628062c1294018b08d70062c224c018b05b70062c0814018b01dd0062c080c018b03590062c04f4018b069f0062c0d74018b039f0062c0d9c018b0a4f0062c29b4018b0a150062c0dac018b0d190062c2d34018b03e10062c02fc018b00ef0062c14bc018b0d130062c06b4018b03e90062c277c018b0043058d400160332000586ff8001611ae000580018001611260005849380016124a0005842380016159a000583568001613be000580d580016000a00c582db803160bf200c582d78031611b200c580628042e07c2010b82638042e06e6010b809e8042e0d92010b80198042e0172010b85e78042e1a5e010b84d78042e04a2010b845a8093a018b08d90062c249c018b08470062c2494018b06ad0062c06ac018b01990062c37fc018b08d70062c0d94018b03690062c0f2c018b04d30062c1a64018b0a070062c35a4018b00b90062c02d4018b03730062c131c018b0c750062c0754018b01430062c0504018b061d0062c0d0c018b01870062c36ac018b04770452402d6027a00b584a1802d6189a00b58624802d604c604c68002c249c000b08470002c2494000b06ad0002c06ac000b09df0002c0664000b0dff0002c235c000b00030002c224c000b0e090002c0014016b08d9005ac012c016b0087005ac02d4018b00470062c0384018b0de30062c0d8c018b035f0062c2bd4018b099f01d2402d6033200b586ff802d6009600b58449802d606ca00b581b4802d6079600b58269802d60d3200b581b5802d6140e00b581b3802d6170a00b58112802d6017200b58070802d6014e00b580ea802d6028600b580a0802d6027a00b58115802d6068600b580c3802d61b5600b5823b82292014f08d90053c0d94014f03690053c1e14014f0d4f04d54021e108e008784ef8021e124e008784928021e0d5a008780018021e1126008787048021e00aa008781f08021e008e008782638021e01de008781b98021e027a0032802ac06ac00ab036b002ac35a400ab0367002ac017400ab0065002ac0d8c00ab0b85002ac0d7c00ab0af7002ac0b8c00ab03a5002ac1db400ab0173002ac26ac00ab01a7002ac035c00ab04c5002ac068c07b1000584238001613be00058566800161086000580cc800161bfe00058439800161c120005800180016000a005580d0801560d660055802280156152a005581ad801560956005582548015603aa005586cc801560332005586ff801561126005581af8015606c6005581b38015606d60055860b80156020a00558073801560266005581f080156098e0055853680156149e0055850f80156057a005580f280156124e0055842380156124a00558356801560356005584218015611ae00558439801560daa00558272801560092005580f18015604c600558172801561b46005583a6801560cda005580d380156056a005582538015618be005581ec8015606f20055818a801561822005580ad801560d3a005583538015602ae005580c18015618fe042a8024c0d7c009303630024c0d9c0093036b0024c293c009308930024c0354009302d90024c1d94009305490024c171c009304a70024c1254009301a30024c0c5415810005849380016108e00058492800160d5a000580d5800160332000586ff8001611ae000580018001611260005870480016000a004981f080126098e004981b980126027a004980238012601de004984f2801260066004982a08012606b6004981af8012606c60049850f801261a5a004986708098a008f00030023c0f84008f04c70023c0dcc008f013d0023c13f4008f09270023c211c008f09250023c1ab4008f01ab0023c277c008f08930023c2b44008f00430023c0d8c008f0a4f0023c34b4008f0c0d01314010e0356004381af8010e15ea0043839180e9200670c3f0019c2fcc0e5d) (ReplayFast.packedGroup 3 0xbd81ad802f606be00bd81b1802f6142a00bd868b802f619b600bd8669802f602620c408016c235c005b02df0016c00b4017b0033005ec02f4022b00bf008ac2f7c022b093305a6404460b6e011184a4804460332011186ff8044611ae0111844980446124e011181b28044606d2011181e58044609a6011184928044606d601118503804461416011181b380446169a011181b18044606be011181ad804460a82011180178044606e6011182638044600ca0111863a8044600ba0111805f8044603560111865880446163603e88032c075400cb01430032c050400cb061d0032c085400cb01870032c0cd400cb08c50032c229400cb0da70032c232c00cb089b021140176098e005d81b58017606ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x893007dc016c01f705df007dc0b4401f70115007dc098c01f704fb007dc2acc01f700fb008bc00ec0a590115809e804560d22011585b981c3a022303670088c0dac022303e10088c131c02230a1f0088c348402230c0d0131402f6033200bd86ff802f6112600bd8088802f607c200bd8263802f606e600bd809e802f6011e00bd8016802f60a82) (ReplayFast.packedGroup 1 0x1f702bf007dc06ac01f70b1b007dc0f8401f704c7007dc023c01f7013d007dc235c01f7))))
def a18 : List (Nat × Nat) := [(2,0x1974aa80fe07803901c00af04f027013209004200e805c01f), (22,0x1ac4aa80e004001840a003e01d808003e01d), (23,0xd6065d07f03c01c80e0057827812008403f81c40c203b010007c03a00e), (25,0x6b10b0038010006102f014004001d), (33,0x75638198d8ba217007202c415008003881b80a002e), (35,0x35897442e00fe07803901c00bb0578278120084037018405c020), (36,0x5fb0bf05e01a80be05d82e010007f03c81c40dc06101800a404801f), (42,0x6b032e9744aa80ee05f02c415e0a804701c407402e010007402200e), (46,0x76a3581974ba20fe072038015e0800388140076030010007c03a00e), (50,0x1cfc1fc0ee0720350174099048023810808103f01c40c2010), (67,0x32e9744aa80fe07803901c00bb0578278120084030817807402e010007402200e), (83,0xd6065d0b805801c008003881b80a0030016808003e011), (90,0xd6065d0b003f81e00e407002bc13c09004201fc0e206102f008003a011), (94,0x65d2aa03f81e00e407002bc13c09c04c824010807101d808003e010), (98,0x2aa03f81c80ba057827012008403881b80c203a017008003e010), (125,0x1d58d621780b804e81fc0f0072038015e09e04802100fe071037018407603701880a404201f), (133,0xcbe55407f03c01c80e0057827812008403881b80c205e018008002200e), (136,0xcbe17007f03c01c80e0057827812008404001c40dc030)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13f80ea804fe11ba013f80cc804fe1bfe013f846b804fe0006013f8449804fe06d6013f81b3804fe027e014b80258052e029e014b80818052e0296015180d6805461af6015181b9805460272015184ef8054619760151805c80546149a025680a7c21cc029f026f00a7c2374029f08c300a7c0664029f092700a7c2494029f01ab00a7c01d4029f007700a7c30cc029f083100a7c0e7c029f035d00a7c1274029f0c7900a7c127c029f078906e84052e0332014b86ff8052e027e014b80258052e06d6014b81b38052e06c6014b85058052e169a014b85038052e10e6014b80028052e04de014b80ea8052e11ba014b84618052e11ae014b80018052e1126014b80818052e035a014b80498052e1af6014b84ef8052e1062014b80a58053e028e014f865d8053e135a014f824f8053e073e014f85a280eaa029701d500a5c235c02970e0900a5c012c029700bd00a5c136c0297069f00a5c281c029708dd00a5c230c0297089300a5c07440297042500a5c34cc0297019300a5c148c029700b900a5c038402970d6d05094051e06d6014781b38051e06c6014785038051e10e6014781378051e03aa0147846e8051e1c12014781318051e06e2014783c18051e1356014781bb8051e0f0a0147812f8051e0756049e809fc0dac027f0367009fc0d8c027f035f009fc2834027f0a07009fc21cc027f0005009fc09bc027f01d5009fc2374027f08c3009fc0664027f0dff009fc235c027f0003009fc224c027f0927009fc0d94027f0369009fc3824027f0925009fc16dc027f0359009fc2e14027f035d009fc0e7c027f0847009fc1ab4027f0b45009fc277c027f01ab009fc2bdc027f03e9009fc0e94027f0125009fc04cc027f00e5009fc048c027f0487009fc0dcc027f0213009fc175c027f013b009fc0744027f02e5009fc1094027f056b009fc064c1a65013b8503804ee06d6013b8439804ee04de013b846e804ee06ca013b81b4804ee0796013b8269804ee042a013b813a82f9a02730373009cc131c027301d5009cc0d9402730369009cc0f2c027304d3009cc32a402730a1305f3404961c120125821e804960b46012586388049601ba02628091c024c02470a0d0091c283c02470e090091c1124024705010091c2a8c0247003b05ba402f613d600bd84f6826aa00770093001dc1b54007704e5001dc14940077066d0131400160332000586ff8001611ae0005800180016112600058704800160daa00058002800ee007600bd8025802f6017a012381f08048e098e012381b98048e027a012380478048e198e012380168048e07be0123808e8048e03560123803a8048e00ee0123858d8048e0242012381318048e06e2012380918049618b601258255804960a62012582d5804960a4a012581c980496024e0c988091c16bc024703a50091c25e40247035f0091c332c06c5012180258048611ae0121844980486130e012182ae80486006e04be808ec224c023b004b008ec0f84023b04c7008ec0dcc023b013d008ec023c023b002d008ec16bc023b0359008ec2364023b08d7008ec3824023b0925008ec1b54023b010b008ec0d8c023b035f008ec0d6c023b05ab008ec0e4c023b0119008ec0e94023b0b65008ec0eac023b0c99008ec038c023b012706554046607c2011982638046606e60119804780466027a0119827e8046611ae0119844980466022a0119813180466079e01198099815da022b004b008ac224c022b01cd008ac168c022b00e3008ac03bc19d100bd8001802f6000a00bd801d802f6129200bd80cc802f61bfe00bd8493802f606ca00bd81b4802f6079600bd8269802f60d3200bd8492802f6140e00bd805e80456022a011980ea804660286011980a0804660c3a011981a180466118a011980c380466066a01198452804661b4e011984658046611360422808ac0dcc022b04c7008ac0dac022b0367008ac0d8c022b035f008ac282c022b0199008ac37fc022b004b008ac235c022b0893008ac249c022b0365008ac0da4022b03cb008ac134c022b0925008ac0454023305af008cc045c02330075008cc01dc023303a7008cc088c023305e9008cc316c02330cb1008cc1514023300bf05094045e06b2011782638045e06d6011781b38045e06c6011781af8045e0096011784498045e1976011781d38045e15ea011786bd8045e16360117866e80eaa022b036b008ac0d9c022b0363008ac0d7c022b08d9008ac3134022b00b9008ac1934022b0d69008ac06b4022b0d7b008ac277c0b2500bd81b5802f606ce00bd81b1802f6141a00bd8507802f6141600bd80cc802f61bfe00bd8001802f6000a00bd801d802f6009600bd846c802f611ae00bd8493802f606ca00bd81b4802f61c1200bd8492802f6027a00bd8047802f6005e00bd82d7802f6008a00bd803a802f600ee00bd82f4802f6196200bd8093802f6126a00bd8649802f60a4a02628022c0d64008b00030022c04f4008b036b0022c0d9c008b03630022c0d7c008b004b0022c224c008b0e090022c2494008b00bd0022c0eac008b0b1b0022c2d94008b0af50022c0e94008b0045065d402f6011e00bd8506802f6141600bd8025802f611ae00bd8658802f619ba00bd809381e92008b0e090022c2934008b01210022c0384008b09350022c168c04c5003b84a4800ee0332003b86ff800ee11ae003b8449800ee124e003b8704800ee124a003b805e800ee0d66003b8022800ee06b6003b80f0800ee03ca003b81af800ee0d3e003b809e800ee011e003b81b1800ee06ce003b8527800ee1a2e003b81b5800ee025a003b8097800ee0266003b809a800ee0222003b80d5800ee1636003b81f4800ee057e003b807d800ee0952003b808a800ee05c2003b8559800ee0c06003b85b9800ee0076011780d38045e097e011782098045e01fa011780d18160a022b0111008ac06ac022b0367008ac0dac022b03e1008ac131c022b0a1f008ac0784022b069f008ac13bc022b053b008ac098c022b0c5b008ac1fc4022b01db008ac018c0881) (ReplayFast.packedGroup 3 0x15380ea8054e0332015386ff8054e11ae015380018054e02a6015782528055e073e015780f98055e06be0157850f8055e149e015786908055e05b20157806a8055e0266015780728055e020a015782a48055e0bce0157801d8055e092a015786bd8055e07d2015780ab805660bba0159848980566031e045280a9c237402a7087300a9c318402a705b700a9c0f8402a704c700a9c0dcc02a704fd00a9c09bc02a701d500a9c000c02a7089300a9c249c02a7092500a9c211c02a706ad00a9c2d1402a703e900a9c024c02a7079500a9c044402a7036300214054603ee015180f98054605ca0da280a5c376c029708dd00a5c223c02970b4500a5c370c0297025f00ff404fe10e6013f8002804fe04de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c300a9c000c02a7019900a9c37fc02a7089300a9c21cc02a70c6100a9c054c02af037500abc098c02af0ddb00abc34cc02af0dc500abc064c02af015100abc211c02af0cc900abc143402af03f900abc105c02af032b00abc0ca415ad0153846e8054e10e6015386308054e0b6e015381ac8054e06ba015381f08054e098e015381b98054e04de) (ReplayFast.packedGroup 0 0xa9c0f8402a704c700a9c0dcc02a7031100a9c237402a7))))
def a19 : List (Nat × Nat) := [(2,0xcba55407f03c01c80e00578278138099048021005c01f), (29,0x3b595502fc0fe07803901c00af04f024010808003f81c40dc06402f015006e01f), (34,0x1ac0cba5d12aa03f81e00e407002bc13c09004201fc0c203b01800b803e011), (94,0xd6065d0bf82000e206e0308178060020), (138,0x35882000f2071037018407c03b01800a403e011), (139,0x1da8d6065d2e895501c80af04202000e206101800b803e011), (140,0x6b107f03c01c80e0057827812008403881b80c203b01800a403e011), (142,0xd6265d2aa03f81e00e407002bc13c09c04802100e206101d80c003e011), (144,0x6b103f81f40e206102b00ec03e011), (145,0xd6065d2aa05f81fc0f0072038015e09e048021010007f038817806e01f), (146,0x65d0b803f81e00e407002bc13c09004202000e206402800c005a029), (156,0xd6065d0b004041fc07e03081780a0020), (157,0x6b032e84a01fc0e407002bc13a09904802100fc07c01800b4052010), (159,0x1ac0cba55407f03c01c80e0057827813209004200e805c01f), (163,0x1dacd6065d07f03c01c80e005782b013c09d04c824010807c03881840bc036018008002200e), (165,0x7e83801a80b705782741320900420120074010), (167,0x32f03c01c80e0057827413208403880e8062011), (168,0x5d02b015009003f81f40e206e02800e802000c), (169,0x1ac4aa80fe07803901c00af054027813a09904802100dc03a01800b803e010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd81b5803f606ce00fd858d803f60d1600fd81f4803f606c600fd81af803f6140e00fd81b2803f606d200fd8507803f6070600fd8505803f609de00fd81ab803f60b6e00fd8137803f603aa00fd8188803f6033200fd86ff803f611ae00fd8493803f61c1200fd8492803f6024600fd8093803f6025600fd8096803f6025e00fd809a803f6026e00fd80ab803f602b200fd8263803f606da00fd80ad803f6074e00fd816e803f600c600fd85b9803f60b6600fd81c3803f6004e00fd807e805761656015d82c1805760a5a015d80c9805760346015d81638057608ae015d80d38104a02b70b4d00adc2d5c02b7031100adc237402b7019900adc37fc02b707fd00adc1b0c02b7019700adc009c02b7095f00adc2b1402b7039700adc229402b7032500adc30040e3d015984398056604de015980ea805660332015986ff8056602fe026280abc042402af0ab300abc152c02af019b00abc28940701013b8505804ee169a013b8506804ee141e013b8503804ee0126013b84a4804ee10e6013b8002804ee04de013b80ea804ee0622013b846e804ee0332013b86ff804ee11ae013b8001804ee1126013b8493804ee06ca013b81b4804ee124a013b80ab804ee06e6013b8263804ee06da013b809d8056613be015985b280566035a015981f48056602b2015b80e88056e084a015b86608056e0e3a015b80fd8056e114a015b806e8056e18e2015b85128056e023e015b80cd8056e0a9e015b82458205202b3094900acc0dac02b3036700acc1a2c02b303e900acc0dcc02b30a0b00acc2d3402b30a0d00acc283c02b304ef00acc0d5c02b301d500acc066402b30dff00acc224c02b3036500acc0da402b303cb00acc134c02b3021500acc2f9c02b30c5b00acc07ec02b30c7100acc038c02b300e900acc03ac02b3076900acc16cc02b3003700acc1b0c02b3060500acc008c07ad013b81b9804ee06d6013b81b3804ee06c6013b81af804ee140e013b82db804ee10e6013b8137804ee03aa013b846e804ee1186013b80cc804ee1bfe013b8449804ee06ca013b81b4804ee1c12013b80fa804ee0276015980e8805660af20159817080566084a01598073805661a66015986e2805660326015980fd805660bba0159806e8113a02770a0b009dc2d3402770873009dc09bc027701d5009dc0c44027708dd009dc066402770dff009dc224c02770365009dc0da4027703cb009dc134c02770215009dc2f9c027705a3009dc038c027700e5009dc04ec02b301fb00acc35ec02b307fd00acc1fec02b306c300acc27fc02b3019704af4055e06d6015781b38055e06c6015781af8055e1416015785a68055e000a015785038055e16ae015785068055e141e015782db8055e0126015784398055e04de015780ea8055e06220157846e8055e0006015780cc8055e1bfe015784498055e06ca015781b48055e011e015780ab80566098e015986498056606da0159809380566026601598638805661ab2015981d38056607d2015983fe805660d86015980cb80566004e015984af80566158a015981cb80566114a01598192805661802071e80abc023c02af036b00abc0d9c02af036300abc0d7c02af0a0d00abc283c02af0a0b00abc281c02af05b700abc252402af087300abc09bc02af01d500abc066402af0dff00abc235c02af0e0900abc249402af015300abc2d9402af03e900abc1a2c02af012300abc37b402af012d00abc04d402af01d100abc05fc04d9015384398054e04de015380ea8054e11ba015384618054e0332015386ff8054e1126015381d28054e027e015381ba8054e04c6015386ed8054e1a66015386e28054e05c2015380c98054e1b4603a6809fc35c4027f05a3009fc04cc0965009384398024e000a009381378024e03aa0093846e8024e1186009380cc8024e1bfe009387048024e00060093809f8024e02a6009380258024e0126015780d58055e029e015784188055e1b1e015780d68055e19a6015786ed8336a012701990049c37fc012701530049c012c012708d90049c0f84012704c70049c0dcc012708730049c09bc012701d50049c2374012708c30049c235c012700030049c224c012701030049c042c012701ad0049c024c02af0d7b00abc277c02af0d9900abc20c402af015700acc347c02b301cd00acc376c02b30d3300acc098c02b3019300acc037402b3052300acc0384136d015781b18055e135a0157824f8055e073e015785a280eaa02a703e100a9c131c02a7037300a9c13f402a7087300a9c09bc02a701d500a9c0c4402a708dd00a9c230c02a7019900a9c37fc02a708d700a9c000c02a7089300a9c249c02a7092500a9c16dc02a7035900a9c0d7402a7015300abc06ac02af0b1b00abc30cc02af083100abc363c02af03e900abc0e7c02af01ad00abc287c02af0a4f00abc29b402af003b00abc2d3402af012700abc04b402af013100abc04cc02af013500abc055c02b3015900adc074402b7042500adc330402b7071d00adc07dc02b708a500adc128c02b700dd00adc289402b7044100adc066c02b7088500adc1b0c02b706d300adc009c16f1015982db8056606b2015981ae80566124e015984928056603560159861980566073e0159850f80566098e015981368056606e2015983f88056618b6015982208056600c601f680abc237402af087300abc230c02af01ab00abc20c402af01ad00abc2c6c02af03e900abc363c02af092700abc249402af0c3300abc09bc02af01f300abc016c02af007300abc07dc02af015700acc074402b30dcb02124055e06e6015784398055e04de015780ea8055e06220157846e8055e06e2015781318055e0ff60157807a8055e114a015783328055e032e095e80a9c16dc02a7035900a9c0d7402a703e100a9c131c02a7037300a9c21cc02a7026f00a9c075402a7019900a9c37fc02a708d700a9c249c02a7092500a9c000c02a7015300abc213402af0b6500abc30cc02af03e900abc0e7c02af0a1f00abc293c02af011100abc04cc0075) (ReplayFast.packedGroup 3 0x370011c1b0c004706050011c008c07ad008184498020610e600818220802060ece00818065802060412008181c580206029a05e2802dc0d9400b70369002dc0f2c00b704d3002dc21cc00b7026f002dc2f9c00b70215002dc0dcc00b704c7002dc0db400b70213002dc237400b708c3002dc06ac00b70831002dc06b400b70b1b002dc0fa400b70a0d002dc283c00b70a0b002dc281c00b701d5002dc0c4400b70199002dc37fc00b70893002dc016c010300730040c07ec0103015b0040c1fec01030081006cc038c01b300ff006cc27fc01b30381006cc177c01b3095f006cc036401ef0197007bc130c01ef00f70332403f611ba00fd8439803f6118600fd80d5803f6106200fd80d6803f61292))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ad0011c25240047036b0011c0d9c00470b1b0011c1a2c004703e90011c282c00470b4d0011c2af400470a0f0011c13bc004703570011c09bc004701d50011c066400470dff0011c0f2c004704d30011c085400470be70011c016c004701f50011c316c004701fb0011c018c004700810011c038c004700e90011c03ac004707690011c16cc0047) (ReplayFast.packedGroup 1 0x4703650011c0da4004703730011c19cc004702af0011c2374004708730011c230c004701ab0011c20c40047))))
def a20 : List (Nat × Nat) := [(17,0xd6065d2aa03f81c80af04e826412008403f01f00e206e01d80c403e010), (73,0xcba55407f03c01c80e0057827813209004200e805c01f), (126,0x1ac0cba55407f03c01c80e0057827813a09904802100fe07101d80c403e010), (157,0x3581974aa80fe07803901c00af04f026412008401800b803e010), (159,0xaa808003f81e40e206e03201780a805001f00ec060029), (169,0x76b2fd1744aa80fe07803901c00d405782a013c09d04c824010807f03881b80c805e02a00f8076030), (171,0xd606870be027413208003f81f40e206e0308178076037)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5382528014e00b6005380ec8014e11860053846e8014e00c6005380d58014e1636005384188014e07d2005380d68014e0f4a0053809b8014e00a600738084801ce1566007382a5801ce033600738512807a200a7053f0029c0d6c00a7035f0029c0d8c00a70a1f0029c076400a708dd0029c21cc00a708c30029c066400a70dff0029c018c00a701ab0029c20c400a701ad0029c07bc00a703e10029c04f400a708e50029c2c6c00a703e90029c1e9400a7012d0029c0afc00a7026f0029c0c4400a70a150029c29b400a704c70029c07b400a702630029c234c00a70ccb0029c1d8400a7065f0029c1d2c00a702b10029c065c00a700530039c0d0400e7095f0039c244c00e704330039c052400e701b703e84018e0a7e006381ad8018e06be006381b18018e07c2006382638018e03de006384728018e027a006380888018e0266006380738018e023e006385528018e035a006386bd8018e010a006384ef8018e0956006382ab8018e08ba006382898018e1502006380788018e01f2006381318018e16f20063806e8106a00b7053f002dc0d6c00b7035f002dc129400b70363002dc287c00b703e1002dc131c00b701ef002dc239400b7013d002dc224c00b7005b0031c06ac00c70b1b0031c0fa400c7008b0031c0afc00c707a50031c04b400c7012f0031c04c400c701370031c119400c705e10031c294400c70b130031c026c00c700990031c0b2c00c702630031c146413cd005b829f8016e06b6005b81af8016e06c6005b80f78016e027a005b80888016e0266005b85528016e035a005b86bd8016e13be005b82558016e0aae005b80118079a0097053f0025c0d6c0097035f0025c0d8c00970a150025c293c00970a1f0025c0f84009704c70025c066400970dff0025c07bc009708e50025c000c0097013d0025c249c009709250025c211c00970acd0025c1ab4009709df0025c12ac009705570025c06ac0097081f0025c0444009701330025c0394009700e70025c0414009700230025c076400970b450025c0fa4009705eb0025c121c0097007f0025c2a040097045d0025c1c6c009701070025c1a4404c50023809e8008e0222002380778008e11ca002384498008e1b3e0023860c8008e0bc2002381318008e014209e68002c000c000b01990002c37fc000b08930002c21cc000b0e090002c235c000b00050011c23740047026f0011c0754004700930011c008c0097004b002dc016c00c703e10031c131c00c703730031c023c00c70cc70031c040c00c701210031c06ac00c700750031c01dc00c703710031c098c00c70b1b0031c363c00c70c790031c018c00e70ccb0039c0d8c0755005b80cc8016e1bfe005b80258016e11b2005b84398016e04de005b846b8016e1126005b87048016e06d6005b81b38016e06c6005b81af8016e00b6007381b9801ce027200738263801ce017e0073805c801ce01920073828d801ce032e007385fc801ce122600738518801ce031e007380d6801ce1af600738293801ce13be0592802dc0dac00b70367002dc0d8c00b70199002dc37fc00b7004b002dc21cc00b7026f002dc075400b708dd002dc235c00b70893002dc249c00b70925002dc023c00b70103002dc06ac00b70075002dc01dc00b70b1b002dc009c00b703ab002dc127400b70c79002dc127c00b7078902124009e14160027839f8009e024e01228011c024c004708730011c00140047026f0011c0754004708dd0011c230c004701990011c37fc004708d70011c000c004708930011c3824004705b70011c008c004f03e10013c131c004f03730013c023c004f005b0013c06ac004f0b1b0013c20c4004f0d8f0013c0fa4004f00630013c0dd4004f02630013c376c004f03cf0013c0424004f02e10013c37b4004f012f0013c04dc004f03d10013c13e4004f054b0013c2dcc004f0c0f0013c2944004f09e70013c009c00e7090d0039c0264166d0063815f8018e1636006380478018e1292006384398018e04de006380ea8018e11ae006384938018e124a006383b28018e05aa0063832f8018e0c0e0063807a8018e025e0063809a8018e032e006380138018e03460063835f8018e148e0063825f8018e0826006380cd8018e0226006380d380f9200b703e1002dc131c00b70373002dc023c00b704fd002dc16dc00b70873002dc09bc00b701d5002dc235c00b70003002dc224c00b70927002dc382400b70925002dc016c00c701d10031c0f3c00c701090031c0b8400c701330031c04dc00c703d10031c13e400c7054b0031c19fc00c701110031c15b400c70d290031c323c00c700dd0031c0d8c00c70a8b0031c17a400c70ded06074016e07c2005b82638016e06e6005b80478016e0b6e005b84398016e04de005b80ea8016e11ae005b84498016e124a005b81b88016e04c6005b84698016e006e005b802d8018e16ca0063862d8018e07d2006381d38018e0f2a006381af8018e02220362802dc023c00b70873002dc09bc00b701d5002dc0c4400b708dd002dc318400b7005b0031c20e400c707fb0031c2c6c00c708a50031c0fa400c7095f0031c0afc00c70197032f4016e0b6e005b81d38016e03e2005b81af8016e0b46005b81b18016e02660d16801bc0f84006f04c7001bc0dcc006f04fd001bc224c006f0d89001bc04cc006f0a99001bc2e8c006f08b7001bc1f9c006f06c7001bc03c4006f03cd06874008e0126002384a48008e10e6002380028008e04de002380ea8008e06220023846e8008e1186002380cc8008e1bfe0023846b8008e124e002381b28008e06d2002387048008e0006002385038008e1416002385078008e169a0023809d8008e03560023858d8008e1062002381f48008e035a0023807e8008e06e6002382638008e06da00238011800de03a200378170800de084a0037801b8016e1982005b838e8016e03f6005b84528016e00c6005b85128016e0336005b840a8016e0916005b80868016e0a9e005b808d825d2006f08dd001bc07d4006f0dc5001bc01cc03f5) (ReplayFast.packedGroup 3 0x1990029c37fc00a703650029c0da400a70a0f0029c295c00a70a0d0029c282c00a70a070029c012c00a705b10029c0d6400a7035d0029c000c00a708930029c21cc00a709270029c249400a7039f0029c2e1400a70c730029c210c00a708470029c1ab400a700750029c277c00a70af70029c0e9400a701250029c038400a700e50029c03bc00a70cb90029c068400a706b30029c2d1c00a703110029c0eac00a7079b0029c0b4400a709810029c1de400a701b90029c26ac00a704590029c06cc00a701bb02864012e000a004b80cc8012e1bfe004b84398012e1c12004b80018012e0a7e004b80f78012e1b0e004b81ad8012e027a004b84728012e07c2004b81af8012e06c6004b850f8012e0096))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b84ca8016e141a005b80028016e0b62005b84938016e1c12005b84928016e0a72005b83598016e016a005b80988016e0172005b86b48016e1a5e005b803a8016e074a005b81d38016e0bd2005b86bd8016e18b6005b819f8016e06e20c928029c1b5400a700050029c0dac00a703670029c0d8c00a7035f0029c0d6c00a705a90029c0d5c00a7) (ReplayFast.packedGroup 1 0x5b80018016e0332005b86ff8016e027a005b80298016e06d6005b81b38016e06c6005b81af8016e06b6005b81b28016e06d2005b85078016e14ae005b80258016e1416))))
def a21 : List (Nat × Nat) := [(2,0x65d2aa03f81e00e407002bc13c099048021005c01f), (17,0x76b32f95501fc0f0072038017c0af04f024010807f03881b80c203001680a404801d), (19,0x3581974aa80fe07803901c00af04f024010808003f81c40bc03b01b808003e011), (27,0x6b107f03e01c808003c81c40c205e01f00ec06002d), (37,0x65d2aa03f81e00e407002bc13c099048021005c010), (41,0x1ac0cba55407f03c01c80e00578278132090042020007402e), (45,0x1ac0cba55407f03c01c80e0057827813809904802100fe02e), (49,0x35883f81e00e407002bc13c09004201c40dc06101d80c003c010)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8dd0039c0d9400e703690039c0dcc00e706730039c0abc00e70abd0039c282c00e701990039c37fc00e708930039c21cc00e703cb0039c134c00e706990039c0d0c00e70be70039c1fec00e700d50039c168c00e709ff0039c039400e700e90039c041400e7095f0039c1b1400e706010039c065c00e703d70039c0d0400e7038b0039c199400e709810039c0c1c00e701cb053d4016606d6005981b38016606c6005981af80166074a00598506801661416005981b28016606d2005981d3801660bba0059816e8016618e2005983c88016601ce005984d5801660a260059828a801660a9a005982618016600b203d6802dc0dac00b70367002dc0d8c00b7035f002dc0d6c00b70199002dc37fc00b70365002dc0da400b70a0f002dc295c00b70a0b002dc265400b70927002dc249400b70539002dc1acc00b7005b0039c02e400e70d690039c34bc00e701ab0039c01d400e7022f0039c08cc00e707490039c20d400e70c5b0039c17b400e7024d0039c059c00e704790039c182c00e701930039c18fc0701005b81b98016e098e005b81b28016e06d2005b85078016e14ae005b85038016e1126005b81e58016e09a6005b834c8016e189e005b809c8016e0286005b80a08016e0496005b81a18016e118a005b80c38016e066a005b84528016e12d2005b86d58016e1b4e005b84658016e113604228004c0dac001303670004c0d8c0013035f0004c281c0013004b0004c0014001305b10004c000c0013005b0004c2d5c001300090039c06ac00e700750039c01dc00e703a70039c0e9400e70e17069240026140e0009802d8002616ae00098001800260332000986ff80026027a000980298002606d6000981b38002606c6000981af80026141a0009850780026009600098002800260b62000984498002606ca000981b4800261c1200098004801ce00e6008186498020602660081821f8020618e20081857a80206074e0081803f80206074a0081870b8349200ff0365003fc0da400ff0567003fc035c135500738439801ce04de007380cc801ce1bfe0073809e801ce06d6007381b3801ce06c6007381af801ce06ca007381b4801ce141e0073852b801ce141a00738503801ce06b200738704801ce124a007380a9801ce109a007385b2801ce07560073815f801ce1bda007380e8801ce11a600738131801ce0d6a0073832f801ce01ea007383c3801ce0346007380cb801ce188a03768004c2374001308c30004c066400130dff0004c04f40013036b0004c0d9c001303630004c0d7c001303650004c0da400130a0f0004c295c00130a0b0004c265400130a0d0004c281c001305b10004c0d64001308930004c0f2c00130e090004c06b400130d7b0004c022c001300850004c277c001303a70004c0eac001303a50004c1774001302dd0004c0494001307910004c04cc001300e50004c039c001309ab0004c0e040013045d0004c144c001300090039c183400e704cd0039c19bc00e703e30039c1ba40c2d) (ReplayFast.packedGroup 4 0x5380018014e000a005380258014e00120053802d8014e04de005380ea8014e00a600738503801ce16ae00738124801ce0daa007381b5801ce06ce007381b1801ce06be007381ad801ce0b52007381ab801ce0b6200738492801ce00e6008584268021613be008585b280216035a008580428022e0466008b870b83492010b05b10042c0d64010b036b0042c0d9c010b03630042c0eac010b02bf0042c2524010b01d50042c0dcc010b04c70042c0924010b01990042c37fc010b03650042c0da4010b0a0f0042c295c010b0a0d0042c282c010b08930042c0b74010b0cbb0042c31c4010b00e70042c03ac010b00ed0042c047c010b00850045c1594011700dd0045c157c011709ab0045c08fc0117054f0045c130c01170a250045c2b4c0117090f0045c03340117019b0045c1fb4011702e90045c1814154d008580d480216129200858505802160332008586ff8021606ca008581b480216079600858269802160d32008581a18021617ce0085804080216036600858512802161356008580cd8021601a600858050802160c0a0aa68040c0c44010308dd0040c230c010309ff0040c1eac0fd500738439801ce04de007380ea801ce11ba007381b9801ce06d6007381b3801ce06c6007381af801ce06b200738001801ce0332007386ff801ce112600738493801ce1c12007381d2801ce00b2007380d4801ce1af6007386ac801ce0756007380398020603a2008186e28109200e701d50039c0c4400e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1a302a64014e0332005386ff8014e11ca0053809e8014e1126005380e68014e1a3a005380998014e01c2005380728014e01de005380828014e009e0053829c8014e0436005381ad8014e057a0053806a8014e05b2005380008014e06be005382e38014e0a92005385cf8014e094e005381b18014e00f20053802b8014e097e0053822e8014e021e0a808027c013c0e5d000180cc800061bfe0001844980006057a0001806a8000605b2000184cf800060ab20001822980006009e0001810e8000611be000180008014e17c603408004c012c001300050004c000c00130a070004c002400a7005b0029c2d5c00a700530039c06ac00e700750039c01dc00e702330039c08bc00e70e1706924014e10e6) (ReplayFast.packedGroup 1 0xaf09b7002bc039c00af00ef002bc047c00af0943002bc159400af03df002bc086c00af021f002bc1d3400af091f002bc069c00af053d002bc0f6400af))))
def a22 : List (Nat × Nat) := [(0,0x2aa04a02200b7057827813809904201e40e203001680a403c011), (4,0x6b032e95501fc0f0072038015e09e04c824010802e), (39,0xd6216007c038010006102f014003a011), (41,0xd6255407002bc15009e04e026410807f03c81c40dc03f01800b403c011), (43,0x1dc0be05782a013c09c04702000fe07d03881b80d806101800b403c011), (44,0x1da8d6065d2e895501580a804001c80e206e02800ec060011), (63,0xed46b032e85c010007f03881a4052011), (64,0xd6065d07e83301580a904e8264120084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1813 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1813 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1813 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1813 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1813 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1813 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1813 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1813 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1813 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1813 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1813 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1813 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1813 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1813 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1813 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1813 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1813 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1813 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1813 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1813 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1813 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1813 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1813 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1813 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1813 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1813 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1813 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1813 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1813 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1813 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1813 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1813 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1813 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1813 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1813 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1813 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1813 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1813 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1813 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1813 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1813 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1813 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1813 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1813 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1813 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1813 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1813 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1813 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1813 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1813 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1813 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1813 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1813 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1813 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1813 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1813 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1813 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1813 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1813 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1813 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1813 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1813 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1813 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1813 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1813 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1813 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1813 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1813 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1813 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1813 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1813 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1813 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1813 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1813 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1813 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1813 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1813 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1813 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1813 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1813 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1813 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1813 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1813 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1813 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1813 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1813 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1813 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1813 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1813 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1813 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1813 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1813 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1813 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 60, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1813 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<6012) : outRef i%2≠0 → outRef i/2<1813 ∧ newAt (outRef i/2)=i := by
  by_cases he0_47 : i<3008
  · by_cases he0_23 : i<1472
    · by_cases he0_11 : i<704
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
      · by_cases he11_17 : i<1088
        · by_cases he11_14 : i<896
          · by_cases he11_12 : i<768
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
        · by_cases he17_20 : i<1280
          · by_cases he17_18 : i<1152
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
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
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
    · by_cases he23_35 : i<2240
      · by_cases he23_29 : i<1856
        · by_cases he23_26 : i<1664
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
        · by_cases he29_32 : i<2048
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
          · by_cases he32_33 : i<2112
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
      · by_cases he35_41 : i<2624
        · by_cases he35_38 : i<2432
          · by_cases he35_36 : i<2304
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
          · by_cases he38_39 : i<2496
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
        · by_cases he41_44 : i<2816
          · by_cases he41_42 : i<2688
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
          · by_cases he44_45 : i<2880
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
  · by_cases he47_70 : i<4480
    · by_cases he47_58 : i<3712
      · by_cases he47_52 : i<3328
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases he49_50 : i<3200
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
        · by_cases he52_55 : i<3520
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
      · by_cases he58_64 : i<4096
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
        · by_cases he64_67 : i<4288
          · by_cases he64_65 : i<4160
            · have h := routePg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
          · by_cases he67_68 : i<4352
            · have h := routePg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
    · by_cases he70_82 : i<5248
      · by_cases he70_76 : i<4864
        · by_cases he70_73 : i<4672
          · by_cases he70_71 : i<4544
            · have h := routePg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
          · by_cases he73_74 : i<4736
            · have h := routePg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
        · by_cases he76_79 : i<5056
          · by_cases he76_77 : i<4928
            · have h := routePg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
          · by_cases he79_80 : i<5120
            · have h := routePg79 ⟨i-5056,by omega⟩
              rw [show 5056+(i-5056)=i by omega] at h
              exact h
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
      · by_cases he82_88 : i<5632
        · by_cases he82_85 : i<5440
          · by_cases he82_83 : i<5312
            · have h := routePg82 ⟨i-5248,by omega⟩
              rw [show 5248+(i-5248)=i by omega] at h
              exact h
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
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
        · by_cases he88_91 : i<5824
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
          · by_cases he91_92 : i<5888
            · have h := routePg91 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<6012 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<6012 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<6012 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<6012 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<6012 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<6012 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<6012 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<6012 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<6012 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<6012 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<6012 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<6012 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<6012 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<6012 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<6012 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<6012 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<6012 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<6012 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<6012 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<6012 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<6012 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<6012 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<6012 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<6012 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<6012 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<6012 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<6012 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<6012 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 21, newAt (1792+i.val)<6012 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1813) : newAt i<6012 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
