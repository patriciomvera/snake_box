import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xf40f3b0c8c321433831f432c2963e50f8c06a0f891914677284460f1a6ca3c1880be019a0cf930483c321d0b0b2c4430f2c3030d2c2428c0a408f406708e806688e40a0c27409c827709c44a605d82e60b940e50efc3b90ee00e203842d90b602d70a1427f09f80da035c0d605a8167 else 0x5f3190a648a54d461118e5d351835d198ec42610a2427509c427d09e39497f634f0d405efcd3b34f986f928cc2e30e8c2d5d0cc3360c4c392ae8ab32ac982e2ad4ab41d087361cd56de1ce47385ce473e1cf17a84e9cb1c436cb1743688b23e688f93e650591b8470041084c5130c3cc) else (if page < 3 then 0x7ab13f78856131864a113871e18885921607cd1fc17c0a0097c75fac7e2dc447e11e887af9ec97afdb407aedd587359a9e63118c5632595e631d8ca657e585624d895961187f535d4c953594db9606577958653094a6520945a50693ca4e4933e4b7618191a4fb1911951593849457d2 else (if page < 4 then 0x658d94264c5926646d90e63d58ce625d88361d986461458384c3125d46410e24290fa33d24e64350cc3b2c84abd24208871d2c4db0f6c32e0a9c1b68ca632a8cba32b8cc632c8cc233491be42b8b1a2c889521e386ae145850e14480d20387f95f617d8237f8dde37581cd4e353994e0 else 0x17145b316b85ad1608581160057f15f857c15ec57a15e457315c056f15b456b15a85671584560155c551153c54e153454a151054314f053914c052e14b4529148452014645171458512143450c142c50a140c50113f04ec13ac4ea13a44e813904e313884e1668199e666998e6629978))) else (if page < 8 then (if page < 6 then 0x3110bc22ee4bab2dd4b732dc4b702dbcb672d88b5b2d50b482cc4b2f2c9cb2427809d8275c9cf270498726149832608981260097f25e897825d897425b494d250894024d493424549141fdc7f41f987e41f887c41eec7ba1ebc7a91ea07971e507921e307861dfc5d117405cf17245c8 else (if page < 7 then 0x62cd8af62b98ab62a98a85d817555c7571b5b151f347bd1ea47a51e447891de475d1d547311464515141450113f44f913944e1136448912043c90f143c10ee40a10274078fd13f40fb53ed0ee83b6ceaa3aa0e9d3a70e8a3a24cd73324cc732d4c833204c8031fcc7131bcc6e319cc58 else 0x63bd97165a996765990e0648d921647d8ed63a0ee53b859243b8190c3b7d8ee63ad8e761ac906221183260b47f61fb58741fb184f1fad8350314a94420c8853d208793cf41163ce41153cdce923a08e8121d810221c010121b87891df077b0bb42e90b5816503900d9034c1a504525b7)) else (if page < 9 then 0x9c023008001f0050013214d1f9452503263097a02f349e55cc595d5b51980661e29b525623b4e7599d66565b696d65b496ca5b196c25af96ba5ad96b25aa00e9ef02b9089c79ec9d14ab889e37dd5c75520df1551d2b37a9a47982cdf9a901e29e88f60a57a29e876cb983763c1836 else (if page < 10 then 0xe85b867425cfd6e61ca3908c07708c53c352983679708191877003d541404f3c455c201f83c788b046c63525bb5a48bce279892d74b005205d00342fc5c8e82f413f65f63025c652a154118d5429c0065f212bb5c5d50b2b291546a525b8044800a449c0027ff875f0040e780038763 else 0xc0435d57795c044a013304c91d326d950f54195030d50ba32e917200118df437f8df23bd8f130e382490915542108842911012bc4ad4420118847907a01c30ce420e20082080d4c8270d695920739d3886662716e51c7f0851c8390e1d7a6e881558bee2dc8c022e06e0825082fa3d9)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x4c1180d626d8e6452903347e96d55e857325ccd14b40d11fb5b5892c3ef0fbd08d023308ac32833c8acf602d83d72016583c288ac046cf5162614bd535024c53540fc3bc8f843cb882c20e1b8d06021ec5338ea0042d4d26e862b58aa95bf24323246e2da6227bc13a4aa881e37bc184 else (if page < 13 then 0x52f82523e6d4d909ac14f43705db43ddb4b7c298c009b60906b198174a618db09b11895438cfe1c6daba09101431e20eee28365c0081d3b36348c0c1af9faa00bc078601de713bb02f93d887fb65b25c354d86f01aed80c60601cd6161f1511414cc22acd3222884413699f16097062a else 0x31887f25b491d047d51f7654d1cf40aa1d97d6a02e7d651ee7f79e5387d4eef0c6c0503c2c1ea52ac2fd04e4448341c13620d95c457242da03e8f1c3c69900722823503bc9fa54f124962143040c5d95a0424a5a634d2a834e026f96f0eed1ff08c1532c8a064094fe54254f62a10e04)) else (if page < 15 then 0x1bd864d0abc88b3be4110457c6aa06e08bd2ff402d1b29b113780bdd14a81a31a006f51a256c85d682fb06f10b2289437c0bd05e75780d1e536080e53154c71b5974534d902934cca4942a4f56412e1964614a002b1811302740a16641955174c52614fc51025149462758bcb2ce092e else (if page < 16 then 0x65501c924a0c755c9c5dc243d147332d025279c98860289e462e4cdf2f3ce7f6910e803100c3f66c98dc1b0d06265b627e41f15d510347a510f8c2f2ac441a6b398d6813197c0fb03790654ab981280a928c924821644666a20f0d0e7907d6364d3463697c629084510ef4bf6204dea7 else 0x47b50f6479913c4771a085e322456ef9c081de99a754fd1db16115cc42690a029358096609e423d288d020a989a720845b461866d1bf93c5745c6e52c88e0054060490e05d778104558228e32d6570df56e9604b910d8d05760d2589606cb10d06ce79b00f208b5d030fd0595224cded))) else (if page < 20 then (if page < 18 then 0xbd8ab77280a024125188186c2f528854c4457466a62b5985653594e3348bc562b18b141700700aa9a7411dc6c97064e16000413738520f54c15b8580bc8a7847471d02286d31b485423989c4d52a5ea337a8c0b7d405ef66c594b0151a4802058b73368053318114824bcb3b251c9db else (if page < 19 then 0x627595b65640f508291e747d894a244001104f129b3f6995107f597f13c5ba708665b9741406313744dc1380a12285cbf511542b013c0622453c5eb384d3b605cccf5052120c340017e0ba010720a0abe2b141897b6cf0619606d1690d24b8c5d03a33309752efc27b0c208a51be02e3 else 0x17f867a1a74e906610ede63195c842e8e8f196469c0b014f943e10b3316869054a01f33eb619a3199edf144cfc43f01fa784a1f0b3449e7f57043dc108e1eb91c5f5f7c05fb93d8ca7c18f0196187403580341fa246803e7418902273068d7f34bf749c9fab04b82487b69e1352b0edd)) else (if page < 21 then 0x7ea0030879a0d26511965659194680da0308f9a4443854af503f598103e5f5c24701872ce4d840d2932f9718abf860ca0527dd0fb28b005533accf133c0dee3f0cab6655c57d172c82e28e05c3286e1828604a9c86011f87ad19432cf5f1369751df1ff5df57448ac01b18ee91b14e93 else (if page < 22 then 0x41c1b95001d0a349f154a436104e0bf80f10511e5156f59987225c003995c7067b05da7b7172e7bf4e5c63758de17dcefa78e0684303866f38245f88c6de2d3f1ce5a91dda598ccdb99692618f3814e037bedf2b7c6647314518b5802d8d190fdf127710e073819cba79a5fb77ebc02b else 0x25c925ac96c418c6e97d6d956868493e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x97da5f60c465f697da5f697d835497da5f697da5f697d86d4016a5f638d65f6190e5f61b3c42b42f8c4197da5f697d90c597d893397da5f697d892d1c2e5f697da5f6359c79c0fa4e1c3f1ca521a740010bf058628882b11858f0d290c629635198124fcb3c1c34ff24858a8e2b590c7 else 0x97da5f697d8b9246ba5f697da5f615ce5f697da5f697da5f697da5f631025f697da5f65b7a5f697d8642481068097d86d586ea5f697d911a97da5f697da5f697da5f697da5f697d921f97da5f64b225f697d911c97da5f624a65f697da5f697da5f686e452f243e5f68d1e5f697da5f6) else (if page < 3 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697d9f4c97d86e4013a5f67a4dfdf97da5f697da5f697da5f697da5f697da5f697da5f625225f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697d8f5c97d8608 else (if page < 4 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697d907997da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f663c65f697da5f697d85de97da5f663ce5f697da5f697da5f67ce65f697da5f697d8d3b97da5f697d8d5e00ca5f697da5f697da5f6 else 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697d895d97da5f697d819243065f697da5f697da5f697da5f6))) else (if page < 8 then (if page < 6 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else (if page < 7 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6)) else (if page < 9 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else (if page < 10 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else (if page < 13 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6)) else (if page < 15 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else (if page < 16 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6))) else (if page < 20 then (if page < 18 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else (if page < 19 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6)) else (if page < 21 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else (if page < 22 then 0x97da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f697da5f6 else 0x25f697da5f697da5f697da5f697da5f697da5f6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x6d01680ac01bb405a02b012eb01d80ac017d80bc05600bd603b01680afb01680ac017d80bc05a02ba404e025004e701b80bc04f9c06e029013ee029013801f701780a404f84042019008e101080740238404201d00cc201d00c80470808403e011c202100f8066100f80640238404201f00ec201f00e80470817c04201fc205d0108076100e805401b7403a01b00add01080740376c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806e100c805401364032017004d701b807c02fb807c02e007ae03700c805f700c805c00fb807c032017a202100880268804401a0098402200d004d1008803c013100780340137807c02200ff804401e007bc02200f005fc02200f005da01d0068016680b402200d9a01d0088036d00e804401b6804401a005e804401a0059a011006802ed0088034017d008803401724052011004c900c804401348064022009a4032009002d2011004801720110048016900c802400f48044012007,0xb570b290afb0acd0aa00a720a450a1809eb09bd098f09620935090708d908ab087e0850082207f507c7079a076c073e071106e306b50687065a062c05ff05d205a505770549051c04ee04c1049404660438040b03dd03b103840358032b02ff02d202a402760249021c01f001c201950169013b010d00e000b30086005a002d0000) else (0xe206f033813ff81c40de067fe07103781aeda147fa06d03280b7e81c40da02dfa0710368137881b40ca02de206d0328137e81c40da065e206902480a7c81c40d2029f206903280a7881a40ca029f206903380a7881a40ce029c205f02880870817c0b2051fe05f02b807ff81840be01ffe06102f813f0817c0ae01fc205f02d807ff81840be05bae843fe817409a01dfa06102e80770817409a01dfa06102e8137081740aa01dfa06102e8157e81740b601df206102c8067c81640aa019c205902a8067c81840b2055f205902b8067081640ae019e2061028804788144092011c20510248047881840a2049e205102680470814409a011e206102881378814409e011c20510278047881840a204ffe03f01d80deec0f603b00ddd81ec07602bbb01d80ac0377603f01d80ae6c07601f00e006e032013005adc0ee037013db80dc04e017b701f80dc04fc406202d014e202d0148047101780b4023880bc05a029de02f013803f1017809c01f880b404a00d,0xb880b5a0b2c0afe0ae80aba0a8c0a5e0a300a0209d409a60978094a091c08ee08c0089208640836080807da07ac077e0750073a070c06de06b006820654062605f805ca059c056e0540051204e404b60488045a042c03fe03d003a203740346031802ea02bb028c025d022e01ca019b016c013d010f00e200b50088005a002d0000)) else (if page < 3 then (0x7b02f81700b7059029812dee0b705380de020f106082c7c41820b1054f883041620adc105882b4153e20c105882bf041620af056f582ec15a0abbb05782b4157c20c10508267841820a104ee0828413a099e1060828413f820a104f82670414209f04eef828413e09bbb04e826c1177609f04e826f6414209904aec8284132097d705b827c12fae0b704c825edc132097043db827c132097cf057827c11f9a0ad04e82373415a08d042c081e40e20618103e81c40c30207d03c8186040fa079038c081fc0e20618103f81e40c30207f03c81c6fe179fe07b037817ff81ec0ee05fbe85e6040fa06d02eff03d81ac077f40f605b01dfd03d81ac077fc0fa07b01dde42e3790b0de429f7909dde426f79097de425b79094de423f7908ede423379088c081e40d20598103c81dc0d3fc0f207701bf103781b40d36f0a2c081fc0e206ffe07103780bff81c40de04f,0xa670a1109e209b209830954092508f608c708980869083a080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a051b04ec04bd048e045f0430040103d203bc038e0360034a031b02ed02bf02910263024d02370221020b01f501df01c901b3019d01870171015b012c00fd00cf00a1008b005c002e0000) else (if page < 4 then (0x7881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540ab62031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0107883841830107c83841830107c83c41830107e83841830107e83e41830107f83841830107f83c41830107f83f41830107f83dc1df0107e83ec1bbfe0fb07582effc1fa0fb05dff83dc1ae0b7ff077833c15ffa0ed06682b7c41d20c9054f483941920a9e90738324153fe0df067827ffc1be0d704ffe837419a09df906c8324133c20d90648267e41b20d5064f8834419a0c9d106783341930106082c4143f60bb04d80efec1760ab01ddd82ac13603b,0x8570842082d0818080307ee07d907c407af079a07850770075b07460731071c070706f206dd06c806b3069e06890674065f064a06350620060b05f605e105cc05b705a2058d055d052d04fd04cd049d046d043d040d03dd03ad037e034f032002f102c2029302640235020601d701a80179014a011b00ec00bd008d005e002f0000) else (0x7803801200700300043801980900300130021900900398120021e00c804801c0090010fe05702400fc02e0087e02b812007c0170043e015c09003c00b80215c09003980b8021e00ae04801c005c010e005702400c002e0086702b812004e01700433015c09002600b8021900ae048012005c010fe05602400fc02c0085602400e602c0087802b012007001600438015809003000b0021980ac0480130058010c8056024009002c0085702b012002e0160043c015009003800a0021c00a80480180050010ac05402400580280087f02400fc0230087c02400f00230087802400e00230087002400c00230086402400900230085602400580230085402400500230087c027812007800f0043c013c09003800780215c09e04800b803c010ac04f024005801e00854027812002800f00427812002300f00427012007300e0043c013809003800700215c09c04800b8038010ac04e024005801c00854027012002800e00427813809000f0070021f809804801f0030010f804c02400f00180084c02400e601800878026012007000c0042b813009001700600215809804800b00300109e04c024003c0180087802400e00130087002400c001300867024009c0130086602400980130086402400900130085402400500130084f024003c0130084e02400380130084c0240030013008404103fe07ffd03efd81efe40f3ee077,0xfeb0fa20f590f1d0ed40e8b0e420df90dbd0d740d2b0ce20c990c500c070bcb0b820b390af00aa70a5e0a1509cc09830947090b08cf08930857081b07df0796074d070406bb0672063605fa05b10568051f04d6048d044403fb03bf0376032d02e4029b025f022301e701ab016f013300f700bb007f00690054003f002a00150000)))) else (if page < 8 then (if page < 6 then (0x57027805c02300f7c03c01380780380073e01c009c03c0180039f00cc04e01e009801cfe05702700fc02e00e7c02b81380780170073c015c09c03800b8039c00ae04e018005c01cce057027009c02e00e7c02b013807801600738015809c03000b00395c0ac04e00b805801ce005402700c002800e7c02700f002300e7c027813807800f0073c013c09c03800780395c09e04e00b803c01cac04f027005801e00e7f03e013007e03c0063e01e009803c01c0031e009803981c0031e00e004c01c00c0018f806602600f004c00c7f02b813007e0170063e015c09803c00b8031e00ae04c01c005c018e005702600c002e00c6702b813004e01700633015c09802600b8031900ae04c012005c018fe05602600fc02c00c7c02b01300780160063c015809803800b0031c00ac04c0180058018ae056026005c02c00c56026005802300c7c027813007800f0063c013c09803800780315c09e04c00b803c018ac04f026005801e00c57027013002e00e0062b01380980160070031f80f803e01e0027f80f003e01c0027f80cc03e0130027c00cc0300130027f80c803e0120027f00ae03c00b8027f00ac03c00b0027e00ac03800b0027e00a803800a00275c0a801700a0027580a801600a00275c09e0170078027f809c03e0070027c009c03000700275c09c0170070027f809803e0060027580980160060027fc0f004801f80e0010fc07802400f80700087c03c01200780380043f81c009003f0180021f80e004801f00c0010,0x112f10f310aa106110180fcf0f860f3d0ef40eab0e620e190dd00d870d4b0d020cb90c700c270bde0b950b590b100ac70a7e0a3509ec09a3095a091108c8087f083607ed07a4075b071f06d6068d064405fb05b20569052d04f104b50479043d040103c50389034d031102d50299025d022101e501a9016d012400db009200490000) else (if page < 7 then (0x7f03e01c007e03c0183f01c007c0398183e01c00780398183f81e00e003f01c00c1f80f007001f00e0060f807803800f00700307e03c019c07c038013bc01c00ce038018009df00e006601e00c004cf007003300e00600267e038019007c0300123f81f00ae03f01e005df00ae03c01cc05df80f005701f00e002ef807802b80f00700177e038015c07c03000bbe01c00ae03c018005de00e005701c00c002ef806702b80f004e01778033815c07002700bbe01980ae03c013005dfc0fc05601f80f802cfe07c02b00fc0780167f03c015807e03800b3f01e00ac03e01c0059f00f005601e00e002cf005601cc0e002cfc07002b00f80600167c038015807803000b3c01c00ac0380180059f00c805601e009002cf006402b00e00480167f02b815807e01700b3f015c0ac03e00b8059f00ae05601e005c02cf005702b00e002e0167f03c015007e03800a3f01e00a803e01c0051e00e005401c00c0028f005702a00e002e0147002b815006001700a3c01580a803800b0051c00ac0540180058028fe07e01f80f8023fc07001f00c0023f805701e005c023f005701c005c023f805601e0058023f005601c0058023f005401c0050023e00540180050023fe07c02780fc07800f7e038013c07c030007be01c009e03c018003df00cc04f01e009801efe05702780fc02e00f7c02b813c078017007ab813c073017007bc015c09e03800b803df00ac04f01e005801ef005602780e002c00f7002b013c060016007ab815809e01700b003dc00a804f018005001e,0x1197114e111210d6108d10440ffb0fb20f690f200ed70e8e0e450e090dc00d770d2e0ce50c9c0c530c0a0bc10b780b2f0ae60a9d0a540a1809cf0986093d08f408ab0862081907d00787073e06f506ac0663061a05d10588054c051004d40498045c042003e403a8035f031602cd0284023b01f201b6016d012400db009200490000) else (0xf2075032fd03c81d7d81cfb81cfa81cf781ac057ec0de06bf606d035ef03681afa81b40cbb40d2065e6023d6023e606bce023e6067ca023e6065d6065ce065be05d02ddf02b805ee815402bd40ba055ba05902af3009db009f302dd7009f302bd5009f302ad10188054026012008a004e406e019e406e029ea015ea0259402b9405a025b404a005ca029012d2025002da029012d60239c0472808ea807402bd00a8016a806402b900a8017a01900aec0277009d40275803c017b007802fc01a00bf004801ea00d002d4012005d00480163003c6005d846af,0x6c0069f067e066a065606420621060005df05be059d057c056805540540052c0518050404f004dc04c804a70486046504440423040f03fb03e703d303bf03ab039703400320030002ec02d802c502a40284026302430223021001fd01ea01c901aa0189016a014b01390127011500f500d600b8009a007b005c003e002b00180000))) else (if page < 9 then (0x18101100480140060025b404401200500180095d011004801400600256404401200500180090f011004801400600243404401200500180097903a00f007003201200531b17e415c02ebf45d105600b2fd1744150028e046ed0700183581a1c19c04eb5057f04e0072d415fc130018d606870660133ab1d041e0070d1065d0640123b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807cd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57faa80860420018009b80c104e82681333a03d00f807803b015006a3c04f01f008003e01a00b7a03041760b70520252020c104c01f80f006000c5c00f207103701a00c20500184780bc03e010007c034016b002000c205e02e014004100070830417c0bc05c027c0817e03f81e80ec071037018407d6003081780b80580280082fc08003f81e80ec05e01f5c010007103601a00a0030de05f028013e09a04b7e83e41ebda0e5052ee836c137ee0df06be082f4177820b905bd682a414baa09904ace826412b4e08f043fd03a8157e81d40cbe40ea055,0xcbd0c730c290bdf0b950b4b0b010aaa0a780a460a1409e209b0097e094c091a08e808b608770852083c0826081007fa07d507b0079807800768075007380720070806f006d806c006a80669062d05d6057f053604df047b042403cd0369030502ae0257020001b7019501730151012f010d00eb00c900a700850063004200210000) else (if page < 10 then (0x25806c01800b405400cd805c02801320940446f02f814009f04b023af814009f04d025811d700b00548298148088ec05e02c015a0a40464001fa0fa0760372aa007c02200f0024600c205701b8080032008bf02000fe07a030815c07c037bf02000fe076030816c07c03b8e00ec03e01d00c8033a01c0e5c03e01b80c005e02a008801f880fd078830415f2803901a80c803701800b405201200500200097c04001f40e605c01e72035019006e029013804801400496013407803001680a8049820be05c02c013e09d020554017807c01e004f8056027812007800f007401bc4059cb807c03701800bc05402900774037681a80cc064e046b1e2031408b69813801cb4c09800c5a804e0260038018ee05f02bc1540a60477202d015006e02200c805c0140049700f806e03001780a801c007aa800a00300123806102a80ec03e01ddc05e028013a09a0466782f81600af055029aaa0214014006ed610106081f00f1c406082ff8019806a03301900c004cb802000e206e03401340617c04001f40e806c02e00f3ab1c0c0d40660324b00e206501e00c005a02a9c02e011004802000f0050018009d58e06071037819009f7004001d40e206e03280c2b807c03001740b40540265f010007d03d01c40ca03ce204d823c05701c009804001f00d4b00e206501d80bc05b9a0c90520264118085dd86afbc81d007803801900a403a005f207203501a4052022009002800c004b601c00da06a03201300590802400600200090030013801be0da06b033813dc80d406603201680ac054011004b901a80cc06401100480140060025740e406a0330190045c80b405602a008802400a00300121207202d01580a8012,0x135e131412cb1282123911f011a7116a112b10d41070100c0fc20faa0f460f090e710e270db80d610d0b0ccc0c690c530bef0bb00b980b750b500b2b0aec0aa30a3409d0099e0954090b08c208900851082e07d80781072a06eb0694062505d90582052b04d40463041903d003b8035402d80281022a01e10172010300b9004a0000) else (0x23805c01e008003a014005c700fa061010007402800ce106082f81700af0568102000e106082f81760990205b00f806d035019009802c87013805c01e007802800d0e02700b802000f005001adc07e03781a80cc04e0175600f005902b0150090018be02000fa07a03a01b00797c04001f40f407402e00f2f807d03d01d00d805c01e4700b803c00e806802800cae01800ba05a02a01300395c03e01740b40540260072d807c03801b40d406402643009801c0080034014004b002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a00700300148098048008bf02000fe076037017807d1e02f00f803e01a00b003a3c05e01f008003e0160074780bc03e010007c03400eb802000e206e03601a00617004001c40dc06802800c23c03e010007c0340160074b807c03001780a804c00e9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044400a0030010004401c00c8c016007002000c80500111802c00e004001900b005230038010006402c01400447007802000e806802800c8e017007802000e80680291c02e00f004001d00a00330008103f01e00e00600204400a00300100044018008ee06082ec15e0ad0474001fa0f407582ec15b0007c83d81e80c905c6c030416e09f04c82237017809d04d02501191802c00800320160046e02f014009d04a0232020fe07e03e01e00e0f005882b81580a80487402e01600a905202228c056027012008e006ff07d03d81dc0de05f7e83e81e80ec06e02f2000ff07d03d81dc0be8003f41f40f407602f2e014009904b02501112803400c00520260047702f81600af055029a000f107703b01d00d0,0x14be1467141013ba1363130c12b5125e120711b01159110210ab10540ffd0fa60f4f0ef80ea10e4a0df30d9c0d450cee0c970c400be90b920b3b0ae40a8d0a3609df0988093108da0883082c07d5077e072706d00679062205cb0574052b04e10497044e040503bb0372032802df0296024c020301ba0170012600dd0093004a0000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x1c406082e0102031dd805a02b0153a003800d406603201838a03900c974c15802cba60a80145fb05700bb2f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028c680ae0176860640122bf827013001c00c5d105602a0058028bf40ac05400b0051bb023006102d00dc04001900470235784600c205a01b8080032008e204a023005801800a40400190044e80d605b01f00f007600be205f823c08003f815c04001f8f01840ae03e01b808003e01ae046af02d01580a9c08d860d502d015b8417809d04d0250119c406081065007103380dc0600290124780fe05b01d808003e0169401a009203801800a400b280388194070030014809be01c007803501980c8060be02000fa06c02d81340777c04001f40f206c03580ee5003701800b40520260045f010007d03a01c40d603b9600f006002d015004400b2802480e00600290130092f207603701a00ce0460135e40e806c03401940880248e017007602000f80740291c03e816c07602000e8053601820a004c82581112803400c005200f003f101fa0f106082e01617c03f81f40f205c01dcb00d803c01800b40471c016808003a01a002df00fe07d0388194077ce0b805802a41480888003f41f40f906682effc1fa0ee06f03041770006082ec13e0990206082840c001e00e0063f41f20e806c03070413a09904b0223901580a805282123c05e01f00dc04001f00d0067901680ac02200e8054014006b802000e206c034013c06118030815c06e02000c8052c008003081700ae05001046006e02000c8050022007,0x11e911ac117a112e110910e410bf109a10751050102b10060fe10fbc0f970f720f330ef40eb50e4f0ddc0d6b0d140cb00c4c0c0d0bce0b850b620b0b0ab40a5d0a0609b00959090208ab085407fd07a6074f06f806a1064a060105b7056d052304d9048f044503fc03b20369031f02d6029a025e022201be015c010500ae00570000) else (if page < 13 then (0x17c04001f40e205b02680eefd17442500ac05400dc0600260046362e882b8150037013f5638185f00fe07d03881bc07755004e00d0050026aa047007602d015808003a01a00363405702b007602bafc09000863406082c405c02ce203e418209d04c821f880db06082a813a099d620e00305540148044014009cd05e02c015a0aa05266832415a099042f0235781fc0c205f02a5c010007d03881940a004901875638181fc0e206f03255400c8044014009e806ed03e81b40cc02dbe02000fa07303600f26c06702b80f8070037019009803f7004001f40e206e02680c0023b00c905c026412c0859400e00600290118022aa013402200d0034600b00380100064027d00dda0238e01f40b603b0100074033cf8ddb1801c00800320130045f810007f03701ac0bc03b01bf6a35781a80cc064b002000fe06102d816004001db002000fa06102c0134040011d506682ec14009f04eda011007803801b005001800955005e01100780135783800c005a02b0153341760a004f8274129da8d5e02388014009e030016808002200b97013c07c03b01800bc05a026e046af009f0235781cfb51c0efc08003f81cc09e03e94019c09203701800a40236004001fc0c20570248080023ac40b405602a6b103f81840be05488013c0600200088030011c08d5e07903081680b3c407f83c418209d04cc780c205b01f00ec04001f0075f010007d03881ac0b803b8f01840b603e01d808003e016e046af070017c0b405400fc780bc03e01d808003e01d00b4780fe06101f008003e01a0074001e40ec06102f01540a00380107102000c104e82665007103280e006002900471023c05b017807c032011,0x132512ce125b120f11a9116a10f710b810931054100a0fc00f9b0f5c0f130ed70e8b0e270ddb0d9c0d500d060c950c310be80b9e0b5f0b150af00a990a810a3709d30994093008cc0883082107e20796074d072806c40660063b061605fe05b4055d04f904c70488043103e5039b033702e0027c022301bf015b00eb00ae00570000) else (0x169c15009e014007bb501a80cc064009da707e03200f8048b4e0cc057013005d5541f80ae03e00baaa83f815c07e01773f07e03c00f8070aaa0cc057013005dd041e00a803800a3880f1070830415fc407e8384182099e203c41c20c104ff101f20e10608267a083c015c0700177102000e10608277881000608247880e106082c381808e7412c03d00f80760300168090017c80d406401b80bc04e0120050012000fa07903380dc0600290124400e2061018008002200e0045f810007f03b01b80d603e01dcb807c03b01800bc04c011005f202d015804401900a802800d1e02f00f807602000f807401dc407002000e206001800bc03fc80d4066016809402400a0034700c205b01d808003a014f9070830417c0bb04e8103e41c20c105f02f013e0408f00f804001f00b00340172801c00c005202600880165807d03580ec06002d0124b00e206b01d80c005a024e7c715035019b701780a004e826411918030815407002000c802230038010006402c011002d540e200c005e02d00f8074033c08d5e1c40bf02000fe06e02f015007dd00dda07f037819005fd58e061c40bf02000fe071032017a3803b016808003a019005cb0076030016809003a00bd620f00384a023803c01c00c00520260100074034005e204a023006102480c005202000ceb103501980c97004001c40d0067030813c061ac40fe05f02a007eaa00a403200a004f57358eb1011eb1009f1026c12e03380e006002f015005bab1c0c2f808003e81c40cc05c01deb10e204780c2054010007c034016eac70303e81c40da066be02000fa07a03081540797c03e81e80e806c03080f2f808003e81b00aa04d01e71026c06702b80f804c019e201fc0fa020,0x13a11362132312e412a51266122711e811a9116a112d10f010b3107610370ffa0fca0f9a0f820f110ea20e3f0ddb0d770d130cb10c4d0be90b870b300ada0a840a2d09d6097f092808f608ad085607ff0799071906cd065a060305ac058704fc048b045903f503b60377035f0347032f02be024b01d8018c013500de008700300000))) else (if page < 15 then (0x76a35785c010007f0388134052011e046af08c01840b4037014806402355025003801800a404c024008802b811abc23006102d00dc03a01900b4001e40ec07403400c005202601271025811c01800b404001d002df025808003e81ac076030016d54088014009e02d014808002355023005801b808003200a00471010007903a019c07c02900b5f023808003e816c07602000ed40110070030015005001800928038812407002901200473c1920b70578258110087b001f40e206102b8134041c408f01fc0ae02000f8076b015009e048009403c0109400dc060029012006400f2c03600c005a02400e8046e0080038819409a029008d8010006102a812403a011f006401c00d40660320123c019c07003501980c804e9600f005e02d01200440171001780b404001100580225c07f03380dc06002f01558010006102a814003a0198e017007602000f80740191c01d808003a014008802e3807d026808003a014008ff83c41820bc05b82c00817e03f81d80e205b01d807ef808003f81f40e806c01dc600b0037010007c032014be02000fa06c030816c0777c04001f40e806102d80ee000e206e02480a404c011be01f40f407103081375783800fe05f02a007efd169c1e00a803800a3811abc0c205f02a007e3006102a80dc03e0199601f40ca03001680aa5007903280c00520269401a006e02f01680a78810007883041700adbe02000fa07a03280b63005801b807c03a0198e01f40aa02000e806a5803001680a803a00584815003801800a80130205400e006002a004e7e0fe07e01f80f9cfc1fc0f003f01c3a083c01200700085d204e0240038010ba409e048007802174813009000c0042aa827813001e00c5d204f026003c018aaa0e004c01800315fc1f809c03e0072e9027813801e00e5d204e0260038018,0x14c3145013dd136a12f71287122311bf115910f3108f102b0fc90f720f1c0ec50e6e0e180dc10d6a0d130cbc0c660c100bb90b620b0b0ab40a5d0a0609af0959090208ab085407fd07a60750070606ba066e062205d8058e054404fa04b00466041c03d20388033e02f402b50276023701f801b9017a013b00fc00bd007e003f0000) else (if page < 16 then (0x358840418207e0384400e2061018007402200c0045d006e030411801c00c555056027805801eaaa0f006601c0099740120010ba40c10508078038018aaa0fc05601f00595541c009e030007aaa83801500600145d004c0062aa82b813002e00c76a2d381680ac054aaa0fe04c01f80315541fc0e003f0182e8027803d74013801cba05a70116f033c1760a004f826c132084ba45a90115a904f008803d748b4e09e011007aec13e09b0430213f819c0ae03881bc0c974013809801080465c07f03580ec06e03001780a75881ce000fd07c83d81b00b8b802000f20710370140060029ff07e830416e0a00204400c204d01800b40400110074780bc03e010007c0271e030813c07c02000f806801d7c04001f40e806c0268076c008003081780b805000cc7807c02000f804c01d9a0bb050027c13a085e7c06a0330193881000608283b583b01b80c103e01e22007102800a4040019008803a3805c010007403400c8c016007002000c805000fac40f205a02c8067880ff070830414155038811e01780ac04001f0024600f205501b808003e019d6207f037819005f6e08003c819407803701900c00520149700f807603001780b404c00eb7050027c132088042ca00de06701c00c00520249601b007803001680a4019da8d5e17004001f40e206e02800c0053a1c19c07f03881bc0c9bb00c205f02a007fb51abc0fe07103781935783f80e206f032013f811abcaa81c403080c005e02900f8067811abc38811e03081680a802000f803ae012804001c40d806501c00a402200de205f023808003e818404a02000ef0235784600c205a01b807c032014db05e02ec1640b1057828013e096,0x132612e71283123711f811b911941148110910ca108b106610270fe80fa90f6a0f450f200efb0e980e730e410e020dc60d7d0d3e0cda0cc20c780c140bcb0b670b1d0ab90a620a0b09c109780946091608ca0866081c07c50786074906e3068c064d05d0056c052304cc047503f503a9036a031e02d2025201d2015400e300700000) else (0x6362aa83c015c07001755505702b005c02caaa0e0057018005d5541c00ac03000b2b813c07f030817c0a802eaf04f823c109dc0de06e034019e0cd05f02ec13e09d0274001fe0fd07a833c17c0b7c90548228113ca0cd06482e015209d04557e2aa804a2810c084bf02000fe07a037015c07df00ae04e01e00c205d02b015005d55415c09001700430417c0b805782b4140040b802000e206e0360140053d00dda07103501a4053c408f01840b601f00cf101fc0c105801f80f005a02b01535787101fc0c105801f80f1c406082c01237e8ba20ac054009788136034819c07c03800b47009a03b010007c03a014d5e0e003501980c8060db05e028013a0940464b807c030017808c01dda8d5e07203881b40cc02de046af2aa047823806101f00ec03e01d008f803801900ac02880b00237e03f81e80f206102f00f806fbc0b7050027c13408e9601c409a03c01680a402397038804001700a003c01cd621c403e81e00c0020be02000fa0710328170079c407f03f01f00e006082823806102d80ec04001d0067101820ae05602a0140090e203041600a0b105401c008002e0140043811abc23c06102a00f807601f00e805bf41f20f607403078183c00e1ac42c00f804001840bc05a0280083041700ad0548298111c40788304141ac43880ff07e83878181c80d40660327e83841820be05c0280081c401f807e000ff07d03b81bc0b79601b007802d01500900231e02f00dc05e02000f806401d2c03581340780300168090023ee0d7060828013209494046016e03701800a404001900880178817903400c005202000c8023880de04f826812c08e88018409203000c804401d74823809e04e02400c205501d80423005802a80e004001900b58010006102f01540a0020,0x142b13df13a01361132212cc129d121311bc118d1137111210f0109910290fea0f940f3d0ef10ea70e360ddd0dad0d6e0d170cc00c740c2b0be10b880afb0aa50a4109f809a1094808fc08a5084e07f707a00770071a069a065e063905c6057d054d050e04cf04790456040c03b5035102ed02a4022601c20178012100ae00570000)))) else (if page < 20 then (if page < 18 then (0x1c408f007c032011005eaf07001e40b405900cfe833415a0aa05202323805c01d807c03a01994012406e02f01680a75783f00e206d03300b63807d02680740320118e00ec03a019008802e3806102d80ec03a019be01fc0fa06102a80ef8812e038819c05e02de200bc05a01f00e8047a083c01c007003073f07f03e00fc078aaa0f807801e00e1cfc1f00f003c01c2aa83c013c07000f55507802700e001caaa0f007001c00c1abc1c0073030756381955025812803881a80cc03c01c00b4053d58e0655409701c40c803e01d80c005e00e0024700fa07201b808804001f00e806802e00c0057101e20cf06082bc1092e03f813c07c03001780a801d2803c812406002901200470417609d04c8230117dac3880fe07e00838803f017dd0016809402400a00376b0e203c41820bc0580083341780b005682a81537e01580a804800c70416e09f04c8250111c407f838418209fba055509d04780b603e01e00ec04001f00b7101e20ad054dc010007103601a00c2030008d540e200f003e01d00c804400955038812c09400b4052026008d5409604a007603801680a404c011ba409e04c02400c20210085d004f0260120021dc06682f014009f04e822f5885f82f80f004001fc0fa06601f00ef601aa0b7050026412dac438817c0b002000fa06102d813c041ac42c00f804001840bc0500100077f41f60f906c82ec133740aa81c408f04601820a102c00f8038016008f101f40bc050027c12c0860426b10e201f00f0070ba009801b808802e00a0026f033c17c0bb050027c132084f005702400e001f0078012aa83f01c007c03055507e02780f801eafc03700c805c014004bf01c4060824405001eaaa0fe05601f80597401820a100e0062e8030414201e00e5d0060828403c018ba455507802600e0018,0x1495144b13ff13b6136c132212d6128c124211f811ae1164111a10db109c105d101e0fdf0fa00f610f2f0e950dfb0d630d190cb50c5e0c150bd60bb30b670b0e0ac50a860a3d0a000973094308df0879081307a00747070806b2063205e9056904f604ad041303af0370031702b4025e021f01e001940148010900ca008b004c0000) else (if page < 19 then (0x1cf81c00660320183b51bb41e0070ed46af07801c23803b010007c03a011002c60070037010007c0320140047101f80c105802b80f80610177101fc0fc070030415c07e01757f05e028013a09a04601f009802200c65e2bf828408002200e0063d81b40cc06401100480140060025540e204a023003801800a4040019005001ae007903881b80c2049018636078830416202e0146b10e201f80f8070ba01c40708304142038016807c022008ed61c407881f00f17481380980480054021d00b0054829811174023009c04c00e004001600476a3a09abf041760a004f827412c08eaa811e02f00ec06e02000f803800955413809000e004802155413009000c00480216a0aaa0900090042aa04b025006801d80c005a0290120074033c08d5e5540e2047023006101e00a403a019d625540e202000fe07103201840a801f00edd008f030414209e02f00ec06e01f007554094021406e030014809002200aba40c105c02c014209f02000540212808c00dc060029013007c032011e806ed0e202000fe07d01800bc05b2808c00c0052026010006402c011ed61c407883041780b80580082fc08003f81f40dc06701d80de2007103080c003a011006001f8817e08f02000fe05b010007eaa047007601d00d0064022006e205f825c08003f819c06002fe204d80f205701c009803f2801b80c0052024007801e3803b010007402800f005c6006e029010007c0320058e01f40c202000e8068029c4077033c1820af05680663806102a80f004001d00d71023c02000f8074022007e203041700b004f02701312803c819c06002f01480923807d03080b403a01a008cb00fa04d01800b4048011e2035418209d04d0264109cfc1fc0f006701bc0c802ffd07c83b01d00d406483065807d03880f005a02a014f802780e006a033019003d5809803501980c802c00c7802700e006a033019003955038811e00f8064022009e2047805e02000f80640171e03f818407601f00e805ae007903881b00c2029008f1023c02000f806401c00b,0x173516f616c41692163b15d71573150f148f143613c7133a12e31297125811d81199114d111110ab108610300fbd0f710f250ee60e590dcc0d3f0cbf0c4c0bd90b680af50a840a1e09ba095608f2088c082807d1077a072306cc0675061e05c70570051904c2046b041403bd0364030e02b70261020b01b5015c010500ae00570000) else (0x47007802d0100074034019008cb0078030016808c03a0119700f806002f011807c0232803c81c4070030014808fb5871018207e03c6af0e20304102061011f6b0e202040fc071030fe83841820be05c027c081c409d01740b603e0154a009203801800a4047740aa811e08c027813003e01b808003e01a008dd00e2038413c090010807c023740afc55408c027813009002c00dc0157c04001f40f407902680f31b17443880f101700b2fd17442580ac054013407803001555506082c413c070014007b880e006082780e006000f00478803d8c00e006e01f00c8050022008c681c401700b0051c408003f41f20f706082f015bf80c105882780f802e016007b880ff06683041600ad05582a414209d04c5d2060828412001e00e0042fd17441820b101600a2fd07101820b105780b0051c408083f41820ad050027c13bc406082bc153c407e83041780ad04e8266fc07f03d01e40c203e01b807fe41ca0bc05c02c815a094e203fc1fa0c1057826808174823c09e04e024007c03b010005802000e8f00f807602000f807402c00ee204001820be05e02e0161ac43880fe07e03e01e1b40d90648267880cd064828013a099d606682ec15a0a004ef1025c06e01800bc05a026ba01c40308084033740aa812e08e04601760b704e02600dc03e01d80e006e0300178080032011aa812808c00dc060029010006402c007afc5540e204a023c11801f00c005202000f80640235f838811e01f008003e0190070018009c408083e81f00f007303941920c105802b415209f88014006002d0100074022008cb80dc0460100038018ba411804f027013003801b808804001e0050020009820bb04f827412c08eba009e04c00dc02fc08d5e5d00b0030414208003081780ac05000c7101820ae054028013c02e00f00478810107e83341820ad04eeb107c02000fe07903b01b40ca06102800f00700320100076000fa07403881a00c204d01e00c3880cc060828013e09dba05540e204a023c118060828406002900c805802200800374009403800e206a03000e006e0300148090011c4070030414209e04e0263880c10548246fc08003f81d80e206b01f00efa003800c0023,0x18e3187f182817d1177a173b16ef16a3164d160315b9151f14b9143913e21396132312ca1266125011ec11ad114910e6105b10020fb60f5d0ef90ec90e720e0e0db80d610cd40c700c190bcd0b9e0b540b0b0ab40a7509800900085907d9073406d0068405dd0594055504bb044a03f3033202c2027801b7011d00c6009600320000))) else (if page < 21 then (0xe2033415e0a004f82775781c80d406603200880140060027f83bc1c80afea07202dc1520a7e8210106081f80e4070eae072ed474103976a39f83c00e4070ff06f835013fbe0d4067827f681ac0d4ea0730393b587101fa0fb07c8360182020e204e80da06b01f006aaa04b00d803b01800b4022005d621c404081f80f12801b80c005202600880178810007083041335fcaaa1c4080038413004000e00638807601c009804001f00d004400f7403880ff060827403c01ce205c02c013a04001c40d606102d814007c03001055408801c40c2030014808003e011006710067da0e7fac41f008003c81a00c205a02a00f806e01f00e806b880ff06682c015e0add621c404001f40f201f00e806758871010007d03c808003e01d00cf1018203101670235795502f206102c00dc05e02000f8066aa071025c11e03880bc04001f00500135887102f208003e81d00d806101f008003fac438810106082000fa07903881840a002000feb10e202000fa079030815c0a002000feb10e2040418208003e81e40e206102d01580a0020bf45d10e203f41820b001600a3b5169c0c205a02c80678187101820b00387101820b005701f80f806101700435787101820b003801a80cc06400875635787101820b004001f40f206100f8074029abc38811e08083040c2059010007c033ac0d0e1c407803041600af05681c40c2051008702357955038817903080a403a019e203f41820b005782b7880ec06082c015e0ad8003e81e40d8068030813407803800cf101fe0cd06082c015e0ade203c41820b005680bb880e9073830412dda8dda10107e03040f807803901c2e807101980c100f0073880f506a830413a099e203fc19e0a004f8212aa83801820b1038018005dbb0027c40608284123fe0cf06082dc13e0990474780c205701f00dc03e01d00d71029c12c09403fc1e20c103e81e40600290118047880ff06082bc047c407f83c01c00c1050820005c02901180478812807803041620a803f00b8058023,0x16e4169a162715f815bc15701558153314f414c514961474145213ec13a2133c12fd12a6126911f61185112c108710070ff10fd90f320ee80e820e0f0ddf0d520cd20c450bab0b2b0a840a1e09d20993092208af0815079506fb0688063e05f40577052004d60499042603da0390034602ed02d502a5024f01eb01460109007e0000) else (if page < 22 then (0x38817906081c405e029e203fc19e0c104f82641112006a03301900440100050018009c40bc8304122029e205e410007b03881ac0d003e0187102fc08003f81e40e206b01f5c010007103581a006002be204b009a02f01680a65803b01800b4052011005dd008e030414203b0100060022005aa81c408801c40c202000e804401c006e203c4182091d621c407803841820910207102000f906081f7880ff06082c41500a004e8264119c406e83541820a004e8264115820bb05b82c0043a80be05e028013e09d04d0238119a80c905f02ec1700a004f826412c08e0426b12e91554120010e204001c00c104f0270131740aaa0fc06601f0099c407f03f41820af05002741337403880900308086fc83f815c07103781935883f80e206f0325d10e203f41dc0c105782800f207103401980c806102700b405601e00e00600237e8ba212807c03041620af03881a80700370148098049c406082bc1231c030816c07602d00e80478816008e030413e09904001fc0c205b0100077b59a1c38811e0780304100079038018403e01d008f6b0e203341820a004e8264118020ed67023581a1cba01c408f0304142061011007c030011e203fc1fa0cf0668307880c10568246fc071018202c0145d204f0270120061010f101fe0fd078ea033c17c0bb050027c109c407f83e4183d40c905c02dc1520a605202235019e0be050027c132084e203c415e0ade204041fc0f007001f4041dac38810106081e0041c404f8274133c4070827c133c40708274133c407e83e41e374038801e00e00437687101fc0f903f01f00c1c80cf05f02bc1540a604ff032e815540d40660327101fa0f9070f101f20cd0608274133c404f8274123c407f03e40fa020e203e41c207d0107603981b80cf0668324119f20da06a02dc14009904a7101c209f04ef1019e0c1056827c13be007203801680ac054009002800c004,0x159a155014f91489144c13db1377132012d6127f120c118c115c110310c610550ff10fb50f450ebb0e7c0e250dd90d750d360cea0cab0ba90af50ac50a6e09d6092f08bc080807be078e074f070306d3067d064d05ea05940564050d04c1049104610431040103c20369031302c70297024d021d01e001a3014d00f700c7007d0000) else (0x7102f208003e81e40d603001780a78817906081fc0f206101800bc052018e041c40bc83040c203001780a4031dace801c40bc8404182078030815006002f014f102f20c101800bc052011e203fc1c20c104cf4135787101820ad03876b0e203c41820adba01c406081c00d4066032018003c018,0x39b032a02ac0239019f0148010b00bf00800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1417 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9673 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000000000000020000000000000000000000000000000000000000000000000000000000000122000800000000000001820000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9674 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9674 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9674 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9674 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9674 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9674 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9674 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9674 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9674 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9674 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9674 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9674 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9674 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9674 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9674 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9674 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9674 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9674 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9674 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9674 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9674 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9674 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 9, refAt (1408+i.val)<9674 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1417) : refAt i<9674 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9674, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1417) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9674, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1417
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8783178021e0fb2008784a78021e010e018b83878062e139e018b80b18062e144e070c8043c2be4010f01e30043c2914010f008d0043c28cc010f01db0043c077c010f08bf0043c10fc010f04430043c111c010f044b0043c18a4010f008b0043c1334010f044d0043c1124010f04450043c1104010f043d0043c18bc010f07d90043c253c010f06df0043c1254010f046b0043c19c4010f04390043c1164010f04550043c2b7c010f082f0043c045c010f01150043c1724010f04570043c114c010f08190043c01e4010f096f0043c12ec010f00430043c20ac010f059f0043c1cbc010f0a090043c00ec010f05470043c1f9c010f04bd0043c0e3c10650079840c801e603c600798522801e6011a00798519801e60dbe0079857c801e603b6007980ef801e6117e0079821f801e6088600798223801e608960079824a801e608d600798258801e608b200798208801e608aa00798207801e613720079856f801e6022e00798089801e608a60079801a801e60e5a0079842d801e614560079828d801e60e5e007983c4801e60d32007981c8810a200d30069003cc021c14890069857f801a615f200698584801a60fea0069821d801a6087e00698221801a6088e00698225801a6092a0069803c801a600d2018b83128062e12f6018b82668062e08d6018b836f8062e0376018b80bb8062a00d300790034c2be400d30b090034c1fd400d304590034c104400d304550034c103c00d301950034c208400d30b030034c075400d3093b0034c05ec00d3018b0034c01a40363066900d8c1ba40363016b00d8c05a403610069857c801a61612006983fa801a6032a00698581801a608b200698208801a608aa00698207801a61042006980ea801a61276006980bd801a6031600698229801a600d20227808e8089e02360227808c8089e13b60227822b8089e0756022783938089e00e6022784d78089e0aaa022782808089e07d6022783d0827da036308c700d8c045c0363011300d8c115c0363045300d8c17dc0363023d00d8c088403630ad900d8c00d40363092900d8c135c1379018b808c8062e08a6018b82268062e031601b18224806c611ee01b18222806c60882046e80cac01e4032b0b0900cac2bfc032b08c700cac2be4032b011700cac044c032b045900cac1044032b045500cac103c032b04b100cac1724032b045700cac114c032b06a500cac09fc032b021d00cac0934032b044d00cac1124032b044500cac1104032b043d00cac1f64032b094f00cac0654036307b300d8c15e40363042500d8c1b8c036301d500d8c08940363024100d8c00d40363092900d8c135c13790195857c8065615fe01958584806560e260195803c8065604fe019583fa8065608760195821f806560886019582238065608960195824a806560c8a019582298065600d20195808e8065602320195809c8065608ae01958105806560362019580dc806560e2a0195822d806560f9a01958498806560e5204ce803cc2be400f30b09003cc1fd400f3043b003cc10fc00f30443003cc111c00f3044b003cc2bfc00f301e1003cc076c00f30113003cc045400f304b1003cc276c00f30459003cc115400f301f1003cc089c00f308ed003cc09e400f30203003cc01e4032b06a500cac209c032b021d00cac0934032b044d00cac1124032b044500cac1104032b043d00cac1f64032b094f00cac1e2c032b094b00cac0904032b023500cac273c032b098d00cac056c032b07b300cac20c4032b099300cac26c4032b083500cac0554032b0195020d401e6044e00798476801e604f20079805f801e615f200798584801e60fea00798463801e6023a0079808c801e6022e00798089801e6022a0079822c801e608220079822a801e6081e0079822b801e608a600798410801e61606007980ea801e60d420079849d801e60bae007980bd801e6031600798280801e60bee0079856c801e60d320079803c81346120e04d1826882476139e091d81cd824aa0a0307cb0280c13340a0304530280c01a40a0301190280c1ca40a03011d0280c046c0a0309db0280c115c0a0303ab0280c01cc0a0309af0280c15540a03091d0280c0fbc1039018b821d8062e087e018b82218062e088e018b82298062e00d2018b80ed8062e023a018b808d8062e0232018b84ed8062e08ae018b82268062e0892018b822f8062e088a018b82208062e08de018b84298062e0e4e018b80398062e15e2018b84d78062e0aaa018b80fb8062e08c6018b80fe8062e03f6018b80c58140211db02270476c2be411db0b090476c1fd411db043b0476c10fc11db04430476c111c11db044b0476c2bfc11db01130476c045411db09db0476c189411db097b0476c18bc11db04cd0476c18a411db08210476c113411db04490476c111411db04410476c10f411db07d90476c253c11db078b0476c252c139d02798113809e616120279857f809e603c20279857c809e603b60279808c809e602260279822c809e608220279822a809e6081e02798258809e608b602798476809e6089e02798259809e612c20279820c809e60f66027984dc809e603aa0279828a809e60d42027984ea809e60a4202788476c116c11db09f70476c2c2411db0aff0476c2be411db01330476c115c11db0ae50476c23b4161701b70585c1c4c16150227857f8089e161a022783128089e104e022784108089e03aa0227811382c3e13ee0b0f834082582044f0aff0113c2c34044f08270113c2084044f01d50113c2be4044f0b090113c1fd4044f043b0113c10fc044f04430113c111c044f044b0113c139c044f0b050113c1894044f04530113c01a4044f01190113c1ca4044f0b0f0113c1144044f0ab30113c113c044f01430113c2c44044f0b130113c059c044f0227058ac0884162b081d058ac0eac12390b1380a182c4e16220b13822982c4e00d20b13808c82c4e0e520b13809982c4e13b60b13858982c56123a0b15840e82c5609be0b158065808da162701330589c0454162703ab0589c1e140461) (ReplayFast.packedGroup 3 0x195825e80656071e083280c5c2be4031701e300c5c29140317008d00c5c28cc031701db00c5c077c031708bf00c5c10fc0317044300c5c111c0317044b00c5c18a40317008b00c5c13340317044d00c5c11240317044500c5c11040317043d00c5c11640317041100c5c115403170adf00c5c021c031708c300c5c0934031707d900c5c253c031706df00c5c12540317046b00c5c20bc031701d300c5c058c031709cf00c5c289c0449008780f18021e148a008780468021e1466008782668021e089a008782248021e088a008782208021e087a0087836f8021e15f2008780ed8021e03be0087845f8021e087e008782218021e088e008782258021e092a008782358021e0c52008780458021e105e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79821f801e6099a00798221801e6089a00798223801e6089200798225801e6088a0079824a801e60c5200798220801e608d60079821e801e6010e00798461801e6049a007983ec801e6129e007980c5801e604820079840c801e600f2019584b780656097601958021806560e5e01958415806561412019582cf806560a8e0195801d806560b9e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x798208801e60b920079822b801e608aa00798229801e603c600798522801e60dbe00798417801e615be007980ef801e6011a00798045801e6117e00798519801e60ce2) (ReplayFast.packedGroup 0 0x1e615f2007980ed801e6022e0079808a801e608b2))))))
def a0 : List (Nat × Nat) := [(52,0x1c40bc830405e029), (60,0x1c40bc8304062029)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44d00a8c1a5c02a307cb00a8c0544031703af00c5c2b34031704a300c5c17bc0317014d05054054602c60151841080546104e0151803c8054608a6015181dd805460232015185288054613b60151822a805460b8e015182a880546103a015180df8054607da0151845e8054603920472801dc114c007703bb001dc046c00770119001dc276c007703ab001dc171c11ad0021808c8008608a6002181dd8008601d6002182e1800860fea002180ed8008602360021822b8008608de00218429800860d4e00218078800860b8e002182d98008600d60afa8001c2be4000707f50001c10ec0007043f0001c110c000704470001c112c000700790001c01a4000704530001c0eec000701db0001c046c000701190001c0454000704590001c1044000704550001c103c000704b10001c1724000709db0001c134c000704570001c1334000706290001c1134000704490001c1114000704410001c11c40007043d0001c000c0043008d0010c00ec0043070d0010c058c0043014f0010c21840043082f0010c1e040043046f0010c214c004306a70010c0544004307d90010c253c0043015d0010c117c004305b30010c01ac004304bd0010c00840317071d00c5c0e840317077500c5c02640317005302b34057609a6015d822c8057602c6015d8417805760822015d822a80576029e015d83c080576081e015d825880576136a015d8452805760ca2015d843a82b6a02a3064f00a8c27b402a3024900a8c06fc02a309b5028f400ee15f2003b83fa800ee0876003b8034800ee099a003b8226800ee0892003b8222800ee08e2003b8220800ee087a003b8001800ee011a003b821f800ee0886003b8223800ee0896003b8314800ee007601518513805460fb2094e8046c074c011b07110046c273c011b0a7f04c6400ee15f2003b83fa800ee0876003b8034800ee089a003b8224800ee088a003b8238800ee087e003b8221800ee088e003b8225800ee00f2003b8229800ee0776003b808d800ee0232003b8093800ee13b6003b81d2800ee074e003b84f6800ee0c5e003b84fa800ee0492003b82ab800ee03ee003b802e800ee03fe003b8074800ee0076008d822d80236011a015181238054602e201518511805461452015180fd8217a011b03e30046c1684011b01fb0046c23d4010f09130043c06340b21005d83fa801760876005d821f801760886005d8223801760896005d824a801760c92005d81f38017607c6005d81ef801760e26005d80b9828ba007701fd001dc281400770251001dc0f7c007707f5001dc10ec0077043f001dc110c00770447001dc276c00770109001dc1e4c007705a1001dc2494048d000382668000e089a000382248000e088a000382208000e087a0003857c8000e0fea0003821d8000e00d2000382388000e087e000382218000e088e000382258000e0c520003809c8000e022e000380898000e08a6000383878000e10320003801d8000e00ba000384948000e0e5a0003842d8000e0e5e000382ec8000e0b9e000383c48000e0b16000380018021e07220087825e8021e129e008783ec8021e140a008784fa8021e0ba60250801dc2be4007704cd001dc113400770449001dc111400770441001dc10f40077070f001dc1fd40077043b001dc01a400770471001dc10fc00770443001dc111c0077044b001dc189c00770629001dc01e400770453001dc0eec00770119001dc04e400770117001dc045400770457001dc1c340077003b0043c253c010f07d90043c0e14010f03a70043c0e0c010f0a050043c193c010f09ed0043c27d4010f02510043c1234010f00870046c2ad4011b08050046c24d4011b05d302404021e02ce008c801dc2be4007704cd001dc113400770449001dc111400770441001dc10f40077070f001dc2064007707f5001dc10ec00770069001dc11c4007701f1001dc10fc00770443001dc111c0077044b001dc01e4007701db001dc046c00770119001dc045c00770459001dc104400770455001dc103c007704b1001dc1724007704d3001dc115c00770453001dc021c00770861001dc1ecc0077046f001dc214c0077003b00a8c1c4402a3040900a8c022c02a3008d00a8c076402a3006b00a8c062c02a301dd00a8c026402a3007500a8c19ac02a304b500a8c054c02a30a6b00a8c079402a3091700a8c285402a3072f00a8c061402a3015d00a8c10bc02a3054b00a8c21a402a30ae100a8c163402a3041700a8c071402a3066d00a8c0544032b050d00cac130c032b017f00cac06ac10690153822a8054e081e015382588054e09a6015380a980656101e017e80c5c11340317044900c5c11140317044100c5c17240317045500c5c103c031704b100c5c21840317085300c5c11bc0317082100c5c20bc031707b300c5c10ec0317043f00c5c110c0317044700c5c276c031709e100c5c154c0317046300c5c070c03170a9100c5c2b8c03170ad3028b402360812008d8226802360892008d8222802360882008d80ed802360b92008d822a80236081e008d8258802360876008d80348023608e2008d84308023610a6008d821f802360886008d82238023600f2008d8229802360776008d808d802360232008d84ed802360cfa008d82d980236037e008d822f8023609fa008d84d980236136a008d8231802360cd6008d80ee82782011704550045c114c011701cb0045c0244011705070045c06fc0cf9003b840c800ee0236003b808b800ee022a003b822b800ee08a6003b802c800ee0976003b83ba800ee0d4e003b8415800ee007604bc8043c2be4010f04cd0043c1134010f04490043c1114010f04410043c10f4010f070f0043c2064010f07f50043c10ec010f043f0043c110c010f04470043c112c010f00790043c114c010f03bb0043c0464010f01170043c0454010f09db0043c115c010f04550043c0754010f01670043c2014010f07110043c1cbc010f082b0043c010c010f05470043c0244010f003b0043c00f4010f06a30043c12f4010f05cf0043c0e3c1065) (ReplayFast.packedGroup 3 0x45700c5c0164031704bb00c5c010c0317090500c5c183c03170a0900c5c27cc031709f700c5c1e7c0317039500c5c0e240317048102464054600060151836e805460fb20151803c8054615f20151808d8054608aa01518207805460962015182e48054608ae015180468054602c6015180ae8054610c20151841080546104e015180108054604b60151813d80546042a015181d5805460d760151853a80546129e003a8010c000c004301630010c2084004308270010c1164004305c90010c16540043020b0010c11540043040f0010c12c4004308610010c1b74004300790010c2be4004301270010c03ac004300ad0010c1074004305430010c0fbc0043002100a8c110402a3044500a8c112402a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18d80b3806360c0a018d8430806360416018d80538063601de018d846b80636129e018d810b80636136602148077c096c01df09b3012e4029e014e00ef8077810720317045300c5c11540317011900c5c01e4031703bb00c5c17040317009100c5c01ac0317060300c5c20640317000300c5c18940317011700c5c045403170a5100c5c276c0317) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x18b803c8062e08a6018b81dd8062e0236018b808c8062e024e018b822a8062e081e018b82588062e0b92018b84ed8062e14ea018b840e8062e01ca018b80c5806360e22) (ReplayFast.packedGroup 0 0x62e15f2018b83868062e02a2018b83878062e0006018b836e8062e0fb2))))))
def a1 : List (Nat × Nat) := [(1,0x1c083881790608184052010), (16,0x7102f20c1057827c13206102480a403a010), (29,0xeac7032aa07102f207103500c005a029), (46,0x7101820af04801c0046010), (67,0x1fa0f907603a01920c1), (69,0x2fd174438812805c02b01500a004c8250060017), (70,0x2e907101820af04f8240038010), (83,0xb802000e2068032818409a030), (119,0x3880ac05002741320900260120058010), (168,0xba41c40bc830415e09f04c8184052010), (169,0x7101ae0c10530280132094), (174,0x3880c906082bc13e099), (197,0xba41c40bc830415e07203881a80cc06102400a4030010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6250063c06ac018f01ff0063c2be4018f07f50063c10ec018f00690063c11c4018f04450063c1124018f044d0063c09c4018f0a750063c07c4018f01db0063c04cc018f01390063c1164018f04110063c115c018f01670063c2a8c018f082f0063c20c4018f023f0063c2714018f08190063c09d4018f08a70063c1a3c018f09730063c031c01bf0ae3006fc052c04d1005380018014e0c4a005380d58014e00d20053857c8014e04e20053853a8014e0be6005380f88014e0ce20053821c8014e0fea0053803c8014e03b60053809c8014e022a0053822c8014e0822005384ed8014e076a005381db8014e075e005384298014e02a2005380298037e0e2200df80b38037e154600df84e28037e047e00df813a8037e031a00df84b98037e13ee00df85718037e01d200df80a58037e131e06f88029c0ebc00a703b70029c000c00a706250029c06ac00a700690029c2be400a702710029c29d400a701f10029c01e400a701330029c046400a701270029c276c00a704570029c114c00a701d10029c06ec00a70ab50029c014c01bf00df00f2c081c03cb068f00f2c15ac03cb00e100f2c01b403cb069d00f2c04a403cb050500f2c09ac03cb097300f2c06fc15f900df80ea8037e0f6600df80018037e0c4a00df80d58037e15f200df83fa8037e087600df80348037e08e200df82228037e089200df82268037e04e200df853a8037e00f200df80938037e027200df82e48037e08aa00df813a8037e096600df83e28037e159a00df82288037e0f8e00df806f81aaa0377006900ddc17cc03770af900ddc1fd4037701db00ddc214c037703af00ddc0ed40377000300ddc1894037701ab00ddc10ec0377047100ddc11140377044900ddc11340377027100ddc29d40377007900ddc04cc0377012700ddc04e40377011500ddc12c4037705c900ddc11640377045700ddc11540377078500ddc1b1c0377027500ddc062c0377016300ddc16540377014f00ddc1f1403770aa500ddc2b340377045100ddc03a4037707c700ddc12b40377096900ddc1aac037700a100ddc09a40377026700ddc07bc0377026b00ddc198c037707db020d4062e03a2018b83fa8062e0876018b82388062e088a018b82248062e089a018b808b8062e022a018b822b8062e08a6018b811f8062e100a018b840c8062e0086018b85048187202a301ab00a8c1fd402a3043b00a8c11c402a3044500a8c112402a3044d00a8c09c402a30a7500a8c218c02a3043f00a8c110c02a3044700a8c112c02a3045900a8c104402a3045500a8c103c02a304b100a8c115c02a3082f00a8c2b7c02a309b900a8c059c02a3016300a8c2a9402a3080500a8c08cc02a3023f00a8c28b402a3094905184016615f200598386801660006005983128016602660059808a8016608aa00598207801660962005982e4801660362005980d58016600b2015181da80546076e015181d580546075e015180a88062e10c2018b80b88062e03aa018b80b38062e144a018b83888062e0f0a044e80a8c000c02a3062500a8c2be402a301b100a8c06ac02a3015100c5c1c3c0317081900c5c1fd40317007900c5c114c031703bb00c5c047c0317011900c5c04e40317011500c5c29440317045700c5c098c0317046f00c5c29d40317044100c5c06340317044500c5c27dc0317044900c5c03a40317044d00c5c062c0377069f00ddc01b40377076d00ddc19540377050500ddc072c037701bf00ddc163c03770ab500ddc20140377071100ddc1b1c0c39018b84fb8062e01d2018b82288062e00f2018b80998062e0242018b80938062e0b92018b84ed8062e08ae018b80c5806ee0b6e01bb8579806ee089e01bb8219806ee039e09be80d8c139c03630a3300d8c05cc0e250059857c801660e1a005980a8801660e1e0059840c801660006005983128016600f20059809980166024200598093801660272005982e48016613b60059822b8016603560059802c806c607b601b181f2806c614ea01b180c5806c6031a01b18228806c613ee01b18074806c615e601b18219806c6039e01b184df806c6089e01b181fe816da031b062500c6c06ac031b00d903554062e00f2018b822b8062e15ee018b80978062e01d209f6802cc000c00b30625002cc06ac00b30079002cc114c00b30119002cc171c00b30af9002cc1c3400b30151002cc1c3c00b30819002cc1b7400b307d9002cc0eec00b30127002cc045c00b304b1002cc172400b30a51002cc276c00b30459002cc115c00b30455002cc01640317081d00c5c062c031b00e500c6c1704031b00ad00c6c170c031b00a700c6c0764031b006b00c6c0244031b041d00c6c150c031b065f00c6c03c4031b03ed00c6c07f4031b044f00c6c11cc031b039500c6c253c031b04bd00c6c0124031b005500c6c0714031b04c300c6c1494031b018100c6c0974031b09bf00c6c0994031b090500c6c1c44031b0193021a401560a820055802a8152a00b30003002cc189400b301ab002cc01e400b30453002cc046400b305c7002cc2be400b3070d002cc054400b3070f002cc206400b306dd002cc1fd400b303bb002cc048400b3011b002cc049c00b30a51002cc276c00b30457002cc0f7400b303f7002cc0fec00b307cb002cc0164031b047300c6c1134031b00eb00c6c02b4031b044900c6c06340363041d00d8c1114036306db00d8c07ec0363044100d8c11bc036301710511406ae027e09f2802cc294400b309db002cc114c00b303bb002cc0fdc00b30473002cc0fec00b303f9002cc0f0400b303dd002cc01e400b30119002cc171c00b30af9002cc1c3c00b30819002cc000c00b30625002cc1b7400b30121002cc04e400b30117002cc115c00b30455002cc065400b309f7002cc03a400b30777002cc154400b3018d002cc01ac00b30091002cc0e2400b30049002cc123400b30433002cc1c6c00b30393002cc074400b3005904de4065607f6019581fc8065601b2041e80c6c0eec031b055700c6c1544031b006b00c6c0e2415f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5383fa8014e08760053821f8014e0886005382238014e08960053803c8014e00d2005380ed8014e02360053808c8014e022e0053808a8014e0b920053822c8014e08ae005382298014e0e1a0053802c8014e0be6005384318014e00a600c785198031e0e2600c785828031e02f600c784108031e04b200c784298031e0c0a00c782ca8031e03aa00c781198031e047e00c780c58031e0d4e00c783ba8031e103200c783098031e125a04bc8029c2be400a707f50029c10ec00a700690029c11c400a704450029c112400a7044d0029c09c400a70a750029c000c00a706250029c01e400a704530029c0eec00a701330029c046400a701390029c172400a70a510029c276c00a704590029c115c00a704550029c06ac00a700530063c171c018f00c700a8c08cc02a300df00a8c05440377009f00ddc06ec03cb059500f2c12cc03cb00e900f2c2bd403cb055100f2c1a7c03cb01bf00f2c1e7c03cb01c9045e406ee046601bb809c806ee022e01bb811f806ee156a01bb849a8062a02a30af900a8c01a402a3045700a8c04cc02a3000300a8c09c402a30a7500a8c189402a301ab00a8c01e402a3045300a8c046402a3005300a8c171c02a300c700a8c08cc02a300df00a8c09d402a303bb00a8c045c02a305c900a8c116402a3045500a8c09dc02a309f700a8c06b402a307c500a8c03a402a3059500a8c075402a3055700a8c08fc02a3018b00a8c023c02a3009103074037e0196068e8063c000c018f) (ReplayFast.packedGroup 0 0x14e0006005382738014e15f2))))
def a2 : List (Nat × Nat) := [(41,0x2e907102f20c103080a4030010), (42,0x4780c203e00f806802c00e), (111,0xeac7030be02000fa071033018407601d), (198,0x75638187102fc07f03881900c201f), (202,0x5f810007f039818407c01f), (213,0x76b0e202040e2061), (216,0x1c0c3880c105782400e0010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21006ec073401bb07f5006ec01e401bb01db006ec046c01bb0119006ec045c01bb09db006ec115c01bb0453006ec11bc01bb0853006ec1aec01bb075d006ec171c01bb0101006ec023401bb070f006ec22b401bb0819006ec00d401bb00dd00ddc01d4037706c102a940376022600dd822980376125200dd840c80376077600dd808c80376024e00dd808b8037615f600dd84b58037601ca00dd807880376129e00dd820e803760c9600dd806e81f02020300790080c114c020301190080c2be4020300030080c06c4020307f50080c076c0203018b0080c1134020304490080c1114020304410080c214c020305c70080c00840203075d0080c046c020304570080c11bc020306bb0080c1b74020300530080c1f64020306250080c06ac020301cd0080c07c4020303bb0080c049c020301130080c0454020304b10080c2944020309db0080c0744020300630080c0e6c020306a70080c1dd4020304730080c2bec0203096b0080c0ffc020304a10080c07cc020305c10080c129c0203094f0080c27dc02030aa50080c0404037701d900ddc07740377021900ddc2a5c15ad018b80298062e0042018b803c8062e15f2018b82298062e0776018b80898062e022a018b84ed8062e08ae018b856c8062e015a018b80468062e00c6018b81cd8062e11de018b82c28062e0c3a018b80628062e0d6a018b82bf81a62015b0ad90056c0734015b01190056c045c015b01130056c114c015b070f0056c22b4015b00350056c24a4015b072d0056c26a4015b04bd0056c1a34015b039104804016602260059808a8016613b60059822b8016608a60059803180166073600598477801661016005982c2801660d320059830e80166018a057e8029c000c00a706250029c2be400a701b10029c06ac00a700210029c1b7400a700790029c114c00a703bb0029c046c00a701190029c049c00a704b10029c276c00a704570029c10f400a704410029c111400a704490029c113400a706930029c014c00b305f7002cc0eac00b306bb002cc1d7400b305c7002cc1a7c00b301f3002cc039400b305c1002cc180c00b300a7002cc129c00b300f1002cc076400b30009002cc077400b30075002cc1e5c00b30587002cc11d400b305ef002cc157c00b30a97002c4014e0356005382298014e07760053822c8014e08220053822a8014e081e005382588014e0b92005384ed8014e10c2005380b88014e018e005380ea8014e1372005385118014e089e005384648014e154a005380fd8014e143e005380748014e144205ec8010c000c004306250010c01e4004300690010c2be4004304550010c103c004304b10010c1724004300530010c10f4004304410010c17cc004304450010c06c4004304490010c06ac0043044d0010c1a4c004306970010c0084015b018b0056c02b40377021f00ddc2544037701e500ddc17dc0377086100ddc0754037501e5808d8079608ae01e581d5807960d76003a8056c000c015b00530056c0084015b018b0056c10f4015b04410056c1114015b04490056c1134015b06970056c1a4c015b06250056c2be4015b00690056c17cc015b01b10056c06ac015b00790056c046c015b04570056c02b403cb01d500f2c059c03cb095300f2c08b403cb01bb00f2c17dc03cb03ab00f2c1aec007501bb840c806ee08b201bb8208806ee08aa01bb8207806ee096201bb80b8806ee018e01bb84dc806ee144601bb8227806ee154a01bb80fd806ee07fa0a3e8056c0084015b00530056c10f4015b04410056c1114015b04490056c1134015b06970056c1a4c015b00030056c1894015b0af90056c01a4015b05f30056c06c4015b01ab0056c01e4015b04530056c0eec015b011b0056c0464015b01270056c1154015b040f0056c12c4015b05c90056c276c015b04570056c2184015b05f70056c0eac015b06bb0056c171c015b069f0056c235c015b00e50056c029c015b00f10056c254c015b05ed0056c1074015b09b30056c02b40be1018b821e8062e0882018b82228062e0892018b82268062e0d2e018b83498062e15f2018b80348062e0be6018b80d88062e0ce2018b803c8062e0236018b822a8062e081e018b82588062e0b92018b822b8062e02a2018b82f08062e12a6018b80b18062e10c2018b82fb8062e0076018b81d581aea02a3016100a8c29fc13190021802980086087a0021822080086088a0021822480086089a0021834b800860d2600218001800860c4a0021857c8008600d2002182f9800860362002180d58008600f2002180998008602360021808c8008608ae002182298008602a2002182e38008600b20021806f80086089e002180108062e018e018b81108062e12a2018b835d800ea004304410010c1114004300690010c17cc0043015d0010c00840be10151803480546087a015182f98054602660151808a8054608aa01518207805460962015182e4805460756015182fb8054610c2015180638054603aa015183c28113a00b3043d002cc110400b30445002cc112400b3044d002cc1a5c00b30693002cc000c00b30625002cc2be400b30069002cc17cc00b301b1002cc06ac00b306dd002cc01e400b30453002cc0eec00b30133002cc046c00b30119002cc04e400b30117002cc276c00b30457002cc115400b305c7002cc037c00b3044f002cc016402a304b300a8c06b402a300e900a8c114402a3055700a8c024402a3090500a8c1f5c02a3094f00a8c031c02a3009f00a8c2bd402a308d702fb4031e02e20a24802cc01e400b30453002cc046400b30af9002cc000c00b30069002cc10f400b305f3002cc06c400b305c7002cc110400b30445002cc112400b3044d002cc1a5c00b30693002cc1b7400b303bb002cc046c00b30117002cc045400b30459002cc104400b30455002cc103c00b304b1002cc276c00b30457002cc1ecc00b309b9002cc075400b30171002cc17dc00b306bb002cc1a7c00b3003b002cc170400b304a7002cc253c00b30091002cc026400b307d7002cc248c0d19) (ReplayFast.packedGroup 3 0x1018541804060f66010184d88040613260101813580406154a010180f38040604ea010180508040611460a38806ec116401bb0411006ec07dc01bb00e9006ec09cc01bb0aa5006ec2abc01bb08c9006ec27541051005380018014e0c4a0053857c8014e0fea0053821d8014e087e005382218014e088e0053803c8014e024e0053822c8014e08220053822a8014e081e005382588014e0b92005380d88014e03fe005380d58014e0316005380298037610c200dd80b88037603aa00dd84dc80376144600dd851480376154a00dd80fd8037601d2041c8029c062c00a7044d0029c112400a704450029c110400a700030029c1b7400a70053006ec1f6401bb0625006ec2be401bb01b1006ec06ac01bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59803c801660042005980348016600a6005982f980166087a005983fa8016608760059823880166088a0059822480166089a005980568016603a600598431801660006005983128016609ce0059821f801660886005982238016608960059809980166024a0059822c80166160a005980d58016601ba0059802c804060e22010184e780406131a) (ReplayFast.packedGroup 0 0x16615f2))))
def a3 : List (Nat × Nat) := [(16,0x7102f20c103080a4030010), (41,0x7102f20c10578184052010), (44,0xe205e41820ad03080a4040010), (86,0x1ac4ba41c40bc827812006101800a4032010), (99,0x1c407e830415e0ad), (168,0x1c406082bc13e09d), (242,0x756381955038817903880c005a029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1821e802860b4200a183ec802860f2e00a1835d8028603fe00a1800480286000600a1824a80286022a00a18258802860b9200a183148028608d600a184a7802860dbe00a1828a80286014200ad8362802b6151600ad8373802b60e2200ad8115802b60eba06748050c171c0143043b0050c10fc014304430050c111c0143044b0050c0eec014300530050c2b240143067702a84018e00060063857c8018e0fea0063821d8018e087e006382218018e088e006382258018e092a006380348018e08aa006382078018e0962006382e48018e00c600a182668028608d600a18226802860af600a1822480286088a04708031c016400c700090031c000c00c70af90031c1fd400c7043b0031c01a400c706dd0031c189400c7044f0031c232400c706810031c010400c709f70031c03a400c703fd0031c050400c700630050c09b4014304710050c2c1c014308bb0050c05a4014304450050c088c0143023f0050c08cc014304490050c29240899006380018018e15f2006383fa8018e08760063821f8018e0886006382238018e0ce20063803c8018e0266006380938018e08aa006382078018e0962006382e48018e0af6006380b88018e0cd2006385118018e143e006382268018e03f60063813e8018e0892006382c38018e0a8a006383de8018e08d2006380fe8018e124a096e802cc002400b30003002cc01a400b30af9002cc115400b3040f002cc12c400b305c9002cc110400b305f3002cc111400b30449002cc113400b304cd002cc19a400b30625002cc06c400b3057b002cc113c00b308c9002cc20e400b30141002cc1e9c00b30b07002cc22ec00b303fd002cc05a400b30051002cc088400b3023d002cc291c046100518099801460236005184ed8014608b20051822b8014612220051807a801460136056c8004c000c001304550004c103c001304b10004c1724001301d50004c1ecc001308210004c002400a304410028c111400a304490028c113400a306690028c1e9c00a3081b0028c06e4136d000982e48002608aa00098207800260962000980ea8002615f200098034800260006000980108002610c200098410800260f66000983fa8002608760009821f800260886000982238002608960009824a8002600f2000980ed8002602360009822b80026087a000982378002610a600098020800260012005180da8014604fe0051810d8014611b2005182358014604960051835d8014614ea0051801d801460fb2094e8020c1724008304550020c103c008304b10020c2be4008300690020c000c008300210020c2184008307f50020c076c008308530020c11bc0083043d0020c20840083043b0020c10fc008304430020c111c0083044b0020c1254008300790020c046c008304570020c1e9c00830a050020c09fc0083021b0020c23640083046b0020c1f64008306bb0020c29d40083094f001d400260b920009822a80026081e000982588002603aa0009857c8002600d20009800180026004200098430800260fea000980ed8002610a600098237800261042000983d98002608760009821f800260886000982238002608960009824a8002600f2000980998002602360009808c8002608ae00098229800260012004180dc8010604fe0041846c8010608d6004181418010605020041835d801060b8e004182ce82072001305c90004c11540013040f0004c12c4001301d50004c2be4001300690004c000c001300210004c2184001307f50004c076c001308530004c11bc0013043d0004c1ecc0013020b0004c2084001304590004c2b7c0013043b0004c10fc001304430004c111c0013044b0004c01e4001304530004c0eec001301330004c046c001301190004c2944001309db0004c115c001308350004c0104001306bb0004c171c00130ac90004c002400a308f50028c014c00a303a70028c01ac00a3070d0028c155400a307970028c154400a307d90028c2a7c00a3009b0028c01d400a303870028c1c4400a306770028c2bec00a30051002cc253c00b3049d002cc1e7c0555004183fa8010608760041821f801060886004182238010608960041824a801060c8a004180998010602360041822b8010608a60041838980106050e0041838a80106050a004183b9801060dae00418094801060e4604ce8004c114c001300790004c0464001305c90004c11540013040f0004c12c4001301d50004c2be4001300690004c000c001300210004c2184001307f50004c076c001308530004c1d740013046f0004c10f4001307b30004c082c001304590004c2b7c0013043b0004c10fc001304430004c111c0013044b0004c0eec001301330004c046c00130a510004c276c001304570004c1aec001305c70004c2b24001308f50004c0e9c001305550004c1f640013009b0004c01d4001300530004c1544001300090020c1a6400830041002cc2bec00b3094f002cc127400b3079f01554014e01ca005380748014e08b6063e8010c2084004307b30010c1fd40043043b0010c11540043040f0010c12c4004305c90010c09b4004304710010c1e9c0043081b0010c06e4004304450010c26dc0043044d02244000e15f2000383fa8000e08760003803c8000e00d2000380ed8000e024a0003822c8000e0822000382588000e08aa0003800180086004200538029801660be60059823880166087a005982228016608920059822680166015a0059802c8018e03aa00638031802860f6600a1841080286106200a1838880286041600a184138028602b600a184c680286150600a180a580286136200a1813580286097200a180aa80286014200dd80f680376083600dd80f781eea00b30af9002cc01e400b30021002cc01a400b30053002cc17cc00b3043d002cc1fd400b3043b002cc11c400b30445002cc112400b3044d002cc02b400b301d3002cc218c00b30453002cc0eec00b301db002cc046c00b30119002cc044c00b30457002cc016401bb0831006ec096401bb0853006ec273c01bb075d006ec1a9c12d5) (ReplayFast.packedGroup 3 0x95f0239401d6001200758340801d60756007580ef801d600c60075802c801d6087a00758001801d600d20075857c801d608a6007581dd801d603b600758528801d613b600758312801d6036200758464801d613ee00758136801d61062007581fe801d6160e007580b4801d612be04728031c016400c700090031c2be400c707f50031c018c00eb046f003ac01d4014306250050c113c014306810050c27dc014303fd0050c050400a10075802c801d615f2007583fa801d600c600758237801d608ae007584ed801d602360075803c801d603b600758429801d608760075821f801d6088600758223801d6089600758229801d60232007582e3801d611ea007582aa801d600ea00a1822c802860132))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90020c000c00830af90020c1fd40083043b0020c10fc008304430020c111c0083044b0020c1254008306450020c01a4008304530020c0eec00830a510020c276c008306810020c01d4008304cd0020c11ac0083044d0020c2a2c008304490020c1114008304710020c1bb4008307150020c0a14008300410050c2c1c014303fd0050c05a40143) (ReplayFast.packedGroup 0 0x8303ab0020c018c008300590020c10f40083))))
def a4 : List (Nat × Nat) := [(1,0x3881790608184052010), (4,0x38817906080a4042010), (16,0xe2030415c0a0048018005c010), (32,0xe205e41f80c103e80b4052010), (40,0xe205e410007d03a01c405a029), (41,0x1abc1f007103501a40cc029), (44,0x17ec38817907e0304052010), (49,0x7102f20fc06081c4052010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41808c801060c060041801d8010600120041833480106089a0041822480106088a0041822080106087a00418103801060006004180348010602420041808a8010608b2004182088010608aa00418207801060962004184ed8010608ae0041802c80106155e004180d9801060f66004184dc8010603aa00418337801060886004182238010608960041824a8010615320041804f8010600ba004180fb801060aa200418405801060a0a004181da80106075a004180368010600d60041825e801060082006383a38018e00f6006380978018e0fe600638024810ca00bb01b3002ec1ecc00bb01d5002ec00ec00bb01ff002ec002400bb0669002ec113400bb0449002ec111400bb0441002ec000c00bb0079002ec046400bb0111002ec044c00bb0115002ec116400bb0411002ec115c00bb0591002ec20a400bb01e9002ec275400bb05d7002ec11bc00bb02bd002ec220c00bb0aed002ec064400bb04f1002ec210c0a75005981af80166018e03468020c1164008304110020c11540083040f0020c12c40083084d0020c16fc0083044b0020c06cc008304470020c26e4008304430337400ee0012003b8001800ee00f2003b8229800ee0776003b808d800ee0232003b822b800ee0756003b835d800ee1162003b8577800ee0ece003b82e3800ee00d6003b8333800ee097a003b82a8800ee0c06003b8531800ee03ee003b8074800ee109a003b80fd800ee0b7e003b8225800ee010e05e28004c081c001300030004c01e4001300690004c114c001303bb0004c046c001301190004c2944001309db0004c115c0013087b0004c138c001300c70004c236c001308790004c0eac001306bb0004c20f4001305c70004c00240077086b001dc0e54007703cd001dc283c007702a5001dc11cc00770a75001dc11ac007704a9001dc189400770603001dc03c4007703ff001dc002c0077075b001dc116c00770707001dc2a440521000980018002600f2000982298002607760009808d800260232000984ed80026087200098004800ee08d6003b824a800ee0896003b8223800ee0886003b821f800ee0876003b83ee800ee07d2003b8327800ee13fa003b84c0800ee13f2003b8005800ee0fbe003b8539800ee0966003b830281faa001304390004c01e4001304530004c0464001303ab0004c171c0013011b0004c000c001309db0004c20f4001304570004c1aec001306690004c1134001304490004c1114001304410004c10f4001303bb0004c1724001306dd0004c1894001307dd0004c1f640013043b0004c10fc001304430004c111c0013044b0004c118c0013084d0004c180c001300f10004c002c0013075b0004c1e5c001304650004c25bc001304670004c070c0013002f055f4000e00f20003857c8000e0fea0003821d8000e087e000382218000e088e000382258000e092a000380018002600820009802c8002600ba00098063800260012003b8334800ee0436003b846c800ee08d6003b8125800ee04be003b8226800ee14ea003b8224800ee03ca003b8222800ee129e003b8220800ee087a07d88004c01040013005d0004c031c001300590004c081c00130009001dc000c00770079001dc01a400770af9001dc114c007703bb001dc046c00770119001dc045400770455001dc103c007704b1001dc172400770457001dc206c00770a93001dc1bac007709f1001dc05a40077003b0031c018c00eb0221003ac083400eb0229003ac0eac00eb06a7003ac1dd400eb0951003ac03a400eb04bd003ac01ac0aad003b808d800ee08ae003b8388800ee041e003b811b800ee12a6003b8118800ee087a003b853a800ee0756003b835d800ee007600758220801d6099a00758222801d6089a04488031c114c00c703bb0031c076c00c7011b0031c046400c704570031c018c00eb0239003ac084400eb075f003ac1f5c00eb023d003ac090c00eb094f003ac03a41299006381cd8018e022e006380898018e022a0063822b8018e08a60063840c8018e00860063801a8018e0e420063847c8018e09d2006384dd8018e0b16006384278018e12ee006382188018e079e006383608018e071a006382b98018e07ae006380678127a00bb0041002ec002400bb0003002ec01a400bb0af9002ec114c00bb03bb002ec045c00bb0113002ec045400bb0455002ec103c00bb04b1002ec172400bb0457002ec17cc00bb0863002ec09b400bb0021002ec10f400bb06eb002ec27c400bb0169002ec257c00bb0223002ec08fc00bb0233002ec25dc00bb0819002ec00d400bb04e9002ec1b040d3100598020801660012005980018016615f2005983fa8016608760059803480166022e005980898016608aa00598207801660962005982e48016608ae005982298016600b2005d81368017608e2005d8137801760042005d8549801760dd6005d84f880176088a005d85598017602d2005d8139801760446005d811f801760892005d813b801760466005d83d1801761032005d8021801760b16005d834d8113200b30af9002cc01a400b30003002cc010400b30059002ec0eac00bb0009002ec1fd400bb043b002ec10fc00bb0443002ec111c00bb044b002ec125400bb0079002ec046c00bb0119002ec045c00bb0113002ec115400bb040f002ec12c400bb05c9002ec115c00bb0453002ec017400c701b10031c138c00c706290031c11ac00c7081b0031c1bac00c709f10031c05a400c702250031c090400c702350031c1d7400c708190031c010c00c700350031c24a400c709bb0031c1a9c00c7043102524016600b2006382718018e018e0260802cc115400b3040f002cc09b400b3026f002cc096400b301b503924010600060041857c801060fea0041821d80106087e0041822180106088e0041822580106092a004180348010608aa00418207801060962004182e48010600b2004180318010600ea004180208028608de00a185828028609ce00a18235802860dbe00a182bd8028602ee026e803ac09d400eb0281003ac1bb4050d) (ReplayFast.packedGroup 4 0x1d608ae00758105801d608a6007580d6801d6007600758034801d6105e00758337801d6088600758223801d608960075824a801d608d600758312801d608a200758085801d602720075804f801d6130600758001801d6008200758007801d60cd200758226801d608be00758005801d6037e0075803c801d603b600758093801d6022e00758528801d613b60075822a801d600da00758048801d6109a007583ac801d60f3e00758231801d603920075803a80286014200ad81d1802b6015a00cf802b8033e0e66060a8056c02b4019f00c70067c0af4019f015d0182402b608aa00ad84ca802b6117a02ca8050c0bac014300c70178401d61366007584c980af200c704f10031c01240a810041801d8010600120041833480106089a0041822480106088a0041822080106087a0041803c8010600d2004182298010607760041808c801060272004182e48010608aa00418301801060082006380748018e0a0a006380478018e00da0063802e8018e0f66006384178018e0f8a006381058018e0cde006382218018e088e006382258018e092a006384268018e08d60063857a8018e08a20624802ec114c00bb0119002ec01e400bb0505002ec01ac00bb03bb002ec154400bb03ad002ec12f400bb0455002ec024400bb008f002ec0ed400bb0003002ec044400bb0117002ec045400bb0457002ec075400bb080b002ec1d1c00bb07f3002ec13c400bb06c1029c4010600f200418229801060776))
def a5 : List (Nat × Nat) := [(1,0x1c40bc8304052010), (4,0x2aa87102f20fd07003040c0029), (29,0x1c40bc83f41c00c1038818005a029), (32,0x1c40bc83f41c00c10388180052008), (44,0x1c407e83e01c00c103c018005c02c), (46,0x5d22aa07102f20c105081a0052008), (49,0xaa811e01f00ec04001f00b0044016004), (58,0xe205e42020fd07003041400790388180052027)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x101816680406059e010183f480406055e01018159804060142010180748040600ba010184bc80406103201018222804060cce01018278804060892010183a3804060022010180318040612aa01018226804060746010183a480406007a010181eb8187201f305f3007cc10f401f30453007cc0eec01f30119007cc044c01f30455007cc002c01f3080d007cc202c01f3064f007cc190c01f307d9007cc037401f3030b007cc03a4061d005982e48016608aa005982078016609620059840d8016602d2005980ea8016613e200598375801661526005980da8016600060059803c8016608a6005981dd8016602360059808c8016602260059822b8016600760059802c803e6087e00f98221803e6088e00f98225803e601f2010181d5804060202013b8005804ee1016013b803a804ee0b72013b8036804ee0122013b8298804ee0736013b846e804ee0d7600528080c115c0203011b0080c2bbc020303ab0080c2a4c020304530080c0eec020301190080c0404027702b5009dc0adc0277070b009dc03a40277066702a84040608ae0101808d8040615de0101808a80406027601018226804060892010182228040608820101821e804060e02010183ba80402027703ab009dc2a4c02770453009dc0eec0277011b009dc046402770139009dc045c02770a51009dc276c02770457009dc1154027704cd009dc1a4c02770695009dc1a5c027707cb009dc1a940277081f009dc1894027706bb009dc0794027705c7009dc1f940277045b009dc20740277086b009dc04ec0297010b00a5c174c0297074100a5c17040297079f00a5c296c0297006b02c44040602360101808b80406022a010184ed8040608ae010183808040600860101800d8040613fa01018490804060a5e010183ec80406097a010181ca8040608ca086a807cc016401f305c9007cc115401f3040f007cc12c401f3081b007cc05a401f301d5007cc27c401f306eb007cc2a4c01f30003007cc01e401f30069007cc045c01f30115007cc115c01f30453007cc17dc01f300f90080c0a2c020307eb0080c1c24020307010080c0ae4020300a10080c25e4020309210080c1f64020304450080c1194020304490080c21ac0203044d0080c12f4020304f10080c207c020307470080c2554020302c30080c0e8c0d3500f982fb803e608a600f981dd803e6023200f98089803e608aa00f98005803e6101a00f98405803e60c9e00f98321803e60fb200f9806e803e6061200f9807480c1a01bb000b006ec114c01bb03bb006ec046401bb0117006ec044c01bb0941006ec23fc01bb09d9006ec01ac01bb039b006ec12f401bb04670435401660006005982e48016608aa005982078016609620059840d801660dd6005984f8801660076005980b48016603aa005981038016600f200598034801660232005980898016613b6005982298016603fe005982718016608e20059822280166089200598226801661132005984b28016600b200dd843e80376057600dd81818037605d200dd8406822ca00b305f3002cc10f400b30695002cc1f6400b3011b002cc045c00b30115002cc115c00b30aef002cc016401bb04c5006ec1fa401bb02b3006ec1dd401bb0921025e4016608ae0059808d8016615de0059834a8016608a6005981dd8016602320059808b8016602260059822a80166001600598406801660bae005982dc80166133a005983d480166012205c4801dc114c007703bb001dc10ec007705e9001dc1fac007707e1001dc002c12c5000980018002600f2000980348002608a6000981dd8002602360009808c80026022e000980898002613b60009822b8002608aa00098004800ee00760059802c80376087600dd8067803760bd200dd81d580376116200dd85778037600da00dd803580376012200dd833380376097a00dd82a88037614c600dd82da8037607d600dd803b803760bf600dd847380376104200dd84c580102019f00c70067c0d74015b0177050e401d608a6007581dd801d602360075808c801d602260075822b801d6075600758577801d60eba096a802cc19a400b3044d002cc112400b30445002cc10fc00b30471002cc110c00b304e3002cc111c00b30827002cc112c00b3046b024a4010603aa004180018010600f2004180348010602360041808b80106022a0041822b8010608a60041857680106110e004184418010600860041840c8010609e200418490801060a82004184aa80106097a0041801e8010615de004183a3801060022004181d1801060f5a004181eb801060c66004182fe8010608960041823580106088e00418519801060886066e801dc002400770669001dc113400770449001dc111400770003001dc01a400770459001dc104400770455001dc103c007704b1001dc00ec00830041002cc001c00b30667002cc002c00b3000f002cc028400b307eb002cc01d400b300590056c06cc015b07b30056c26e4015b00a50056c19bc015b01f70056c110c015b05910056c064408bd00758034801d60cd200758226801d6089200758222801d6007600758050801d6000600758020801d6001600758004801d60cce00758003801d601d200758052801d600ea07b28052c000c014b00790052c114c014b03bb0052c0464014b01170052c0454014b04570052c1154014b01d50052c221c014b08830052c1d1c014b08190052c018c014b03b50052c02440aad00a1822080286087600a1823780286018e0470803ac06b400eb020b003ac03a400eb0003003ac010400eb000f003ac000400eb003b003ac081c00eb0079003ac01a400eb0453003ac0eec00eb011f003ac046400eb0127003ac04e400eb0a51003ac115c00eb082f003ac19bc00eb0443003ac111c00eb044b003ac125400eb08d9003ac11ac00eb0a75003ac189400eb0451003ac027c00eb010b003ac260c00eb00750050c1704014300950050c1974014306ab0050c2134014303d50050c1f1c014305450050c12b4014305b10050c0294014305770050c03e40a21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13b8226804ee0892013b8222804ee0142013b83ee804ee0872013b8435804ee072a013b83dc804ee0056052e8080c2934020300d30450403e608ce00f98147821aa002b0819000ac000c002b0001000ac001c002b0059000ac0024002b0079000ac01a4002b0111000ac045c002b0457000ac199c002b04f1000ac294c002b0049000ac1efc002b0609000ac2bac002b0015007cc0bbc01f304c9007cc0bdc01f30abb037c4016600060059803c8016600d20059808b80166022a0059822a80166081e00598258801660b920059822b8016608a60059840d801661526005983758016613e2005980ea8016602d20059802c803e603be00f98063803e6015a00f982f9803e6087a00f9807c804060fd6) (ReplayFast.packedGroup 2 0x56018e0015800a804061032010180018040600b20101800480406016601018034804060be60101821e8040603be0101803c8040608a6010181dd80406024a0101808c80406022e0101808a8040613b60101822b8040613f2010180a3804060fb20101807c8040600860101825d804060202))))
def a6 : List (Nat × Nat) := [(4,0x7102f20fd07003040c0029), (10,0x38817907e83e01820ad04e01e40e2068014808003e009), (29,0xbf01c407083041580a104f0260052011), (32,0x1740aa81c40bc83801820a10380180052018), (44,0x38817907e8384182029), (58,0x5540e205e406002d0148080032011), (80,0x18d8ba21c407e830405c02c), (82,0x1740aa81c40bc83041420680148060016004), (86,0x1c4078830415a02e), (103,0xe203f41c00c105681c00c002e), (110,0x16a038817904e00c005201f00c8048022004), (124,0xb50555057027005c01c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41a800ac049c002b0069000ac01e4002b0003000ac0164002b0009000ac0124002b07b3000ac1154002b05c9000ac1f14002b00d3000ac06cc002b020b000ac031c002b05e5000ac110c002b0447000ac112c002b0495000ac077c002b0139000ac045c002b0115000ac12c4002b0459000ac115c002b0453000ac04ec002b001500a5c0c94029702a100a5c116c0297036700a5c0bd40297036900a5c189402970a7300a5c1dfc0297009f00a5c13340297035700a5c11340297044900a5c1114029700a100a5c1f740297043900a5c21ac0297084500a5c0c3c0297014b00abc03ac02af00e500abc217402af045f00abc1e3c02af066300abc190402af01ef00abc035c02af089502344052e0006014b80598052e00f2014b82298052e0776014b808c8052e024e014b85288052e13b6014b822a8052e116a014b82a18052e0f1e014b81d78052e0c06014b81f68052e08e6014b80df8052e039208bc800ac000c002b0059000ac0024002b00b3000ac1ecc002b020b000ac1154002b05c9000ac1f14002b0069000ac031c002b05e5000ac110c002b0447000ac112c002b0079000ac114c002b03bb000ac0464002b0127000ac0444002b00e9000ac27e4002b0903000ac1f1c002b03ef000ac052c002b0acf000ac10ec002b07df000ac1f74002b0439000ac005402af06d500abc149c02af050500abc169c02af038f00abc005c02af006d00abc12f402af0a7d00abc0f3410d500158093800560f66001581058005600060015802c800560012001580598005600f2001583e380056018e0015822a800560b92001583e280056029600158567800560876001583e88005601d2001580d9800560962001580df80056002a015783f08055e117a015783cd8055e08160aaa80a5c03a4029707b300a5c06cc0297020b00a5c031c0297000300a5c01e40297006900a5c114c029703bb00a5c076c0297011900a5c2944029709db00a5c11540297060300a5c1e7c029701bf00a5c0054029701c900a5c22f41329013b8059804ee0be6013b821e804ee08a6013b81dd804ee14a2013b84ed804ee0fd6013b8380804ee059e013b8168804ee0876013b8050804ee1206013b83e3804ee0216013b8567804ee088a013b84c8804ee089a04488069c06cc01a7020b0069c02b401a700c70069c116401a704110069c271401a709930069c1fac01a704c70069c0b3401a702cf0069c1be401a7043b0069c02cc01a707c70069c1d64159d0049803480126018e004982f980126087a0049802c801260012004980018012600f20049808880126022e0049822b8012602020049809d8012601a6004980e88012602ce004983f9801260fd200498167801261032004985298012601d20049802e8012600020049833380126005600498326801260092014b83df8052e0c12014b81638052e0592014b855d80b4202770069009dc031c027705f3009dc10f402770003009dc116402770411009dc11540277040f009dc06cc02770419009dc275402770523009dc1484027707c9009dc20a4027701f7009dc04ec029707e900a5c0b140297000f002e404ee08b2013b8208804ee08aa013b8207804ee09a6013b80ac804ee02ae013b84e0804ee14360a688080c031c020305e50080c110c020304470080c112c020300ad0080c077c020306a50080c209c0203097b0080c0c8c020302cd0080c1134020301630080c11240203030b0080c1114020300a1055e4034e00d200d380638034e0be600d3821e8034e03be00d3802c8034e001200d380018034e00f200d380928034e024e00d3808a8034e08b200d3822b8034e016600d380698040603a6010180b1804061106010183f9804060fd2010181678040601420101807480406028e010183e380406088a0101802e8040603fa01018224804060cce01018226804060e8e01018266804061142010181d1804060c4a010180f7804060c36010182cb8114201a700690069c031c01a705f30069c10f401a700790069c114c01a703bb0069c046401a701010069c193c01a7013b0069c034c0297030f00a5c0a54029707d500a5c03a40297043900a5c21ac00b9013b8034804ee0be6013b821e804ee08a6013b81dd804ee00f2013b808c804ee0c9e013b83ec804ee05ea013b807c804ee01d2005c8069c044401a700030069c016401a700090069c01e401a706d50069c009c01a708190069c02cc01a705270069c0e3c01a701c30069c114c01a703bb0069c046401a7064f0069c031c01a700690069c049401a701170069c045401a704590069c104401a709db0069c115c01a700430069c25e401a704bb0069c007401a705d10069c13c401a706f10069c067c01a700d3009dc1544027701d7009dc0ed4027708fb009dc13d40277052d009dc060c02770187009dc07b409e500d380758034e01d200d381508034e06ce00d384328034e08f200d382418034e0ade00d3806981082020300690080c031c020305e50080c110c020304470080c112c020300590080c0024020300030080c045c020301150080c115c020304530080c040402770819009dc0054027700e9009dc116c027702f5009dc189402770043009dc12ec0277072f009dc174402770865009dc1b340277002b03a44040600060101802c804060012010180598040600d201018063804060be60101821e8040603be0101803c80406024a0101809380406022a0101822c8040608ae010181878040611060101817f80406052a010183f9804060faa010180a3804060f8e01018050804060872010180fe80406088a010184358040608920101833380406089a010183a380406099a01018450804060746010183128040603de0101843b804060b2e0450800ac01a4002b00c7000ac1794002b0443000ac111c002b044b000ac0164002b0009000ac000c002b0117000ac0454002b0457000ac114c002b0819000ac00540203045b0080c0bd4020306250080c010c020304bb0080c1cbc02030a090080c2194020306cd0080c00ac0e91) (ReplayFast.packedGroup 3 0x15806380056015a001582f2800560886001582238005608960015824a800560c8a00158024800560f66001583e2800560416001580d98005601a60015800a8055e0d4a015783728055e12f6015784708055e059a015781798055e0e2a015782268055e1582015782248055e0616015782228055e029e0157843f8055e0276015780a58055e099e015780368055e01c6015782ab8055e0a0a015781da8055e0e8e066680a5c114c029703bb00a5c2944029709db00a5c1154029703af00a5c039c0297079f00a5c1544029701c900a5c06fc0a0d013b8229804ee0216013b822b804ee013e013b8090804ee0272013b84ed804ee025e013b8369804ee1082013b81fa804ee03de013b8219804ee039e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4430024c111c0093044b0024c1254009303bb0024c139c009304cf0024c13340093006d0024c038c0093044d0024c155c009304490024c0eac009304450024c11c40bd10015802c800560012001580018005600f2001580348005608a6001581dd8005602320015809380056022e0015808a8005608aa00158207800560962001582e48005608ae) (ReplayFast.packedGroup 0 0x24c17940093))))
def a7 : List (Nat × Nat) := [(10,0xe205e41fa0c105680a4040018), (36,0x1d002500ae05601e40d406401b80c005c029), (128,0x71023c0fd06082b414207003080b8030011), (157,0x7102f20be050027c12c08003f81e40d6061), (165,0x7102500b8050026412c08003c8194060029)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x157822b8055e0d76015780018055e00b2015780048055e01660157857c8055e0776015780938055e0b92015784ed8055e08aa015780ea8055e00be015785688055e00ca015783d98055e0f8a0157821d8055e0416015780d98055e087e015782218055e088e015782258055e00a60157845a8055e0aa2015782a18055e01e2015780178055e03fa015783c68055e0c7e015782a98055e1596045a8064c01e4019304530064c0464019303ab0064c171c0193011b0064c115c019306bb0064c000c019300590064c0024019300b30064c2bbc019303bb0064c0444019301390064c1724019309db0064c1164019304550064c22c4019306670064c023c0193006b0064c024c019306030064c1544019304bd0064c1ed4019300e90064c0064019305b50064c298c019305270064c026c019301090064c0754019304230064c1ecc019307c50064c06cc11c900a9822b802a6023600a9803c802a6000600a98577802a6075600a98271802a600b200a98004802a608a600a981dd802a6023200a9808b802a613b600a9822c802a608aa00a98064802a60b7200a982a8802a6011e00a98036802a600d600a98048802a601520157825e8055e14c6015782da8055e07d60157804c8055e00ee015783da8055e0316015784858055e02a2015780cf8055e121e0157816b8055e00be015782148055e14e2015780ab8068601b209f680c5c046c0317011500c5c01940ee900a98229802a6023200a9803c802a6019200a982dc802a600d600a981dd802a6075600a982a8802a60c9e00a98271802a60d4a00a98226802a6089200a98222802a6088200a9821e802a608ae00a9808d802a6000600a98577802a600b200a98004802a6040e00a98088802a6022a00a9822c802a6082200a984ed802a6110200a980ac802a6031600a980cf802a6013200a9846e802a600ca00a983ba802a60eb600a9800d802a6134200a981f5802a60a5e00a98054806860ac201a181ca811f2019304e30064c1a940193044d0064c1124019304450064c11040193043d0064c115c0193011b0064c01e4019300030064c2bbc019303ab0064c0164019300090064c081c019301170064c0454019304590064c1044019309db0064c1154019304530064c06fc019300070064c0004019306670064c2204019301590064c062c019303a90064c025c019300990064c067c019308dd0064c01940193075b0064c006c01930ac50064c14bc019307ad0064c0e54019301c90064c11f4019308bd0064c237c019305d10064c1624019300c900d0c0f740ac1019f82e48067e08aa019f80b38067e0f8a0ad280c5c136c0317055300c5c1fdc031701c300c5c006c031708dd00c5c059c03170193035b4056608b2015982088056613b60159822b8056610220159803b805660fee015982a98056603860159800d8056611ba015980b380566032606b680abc0eac02af000300abc01e402af045300abc0eec02af011b00abc046402af011100abc04e402af011500abc12c402af09db00abc116402af045700abc115402af000700abc1afc02af001900abc16d402af077500abc154402af01d900abc023c02af006d00abc14e402af061900abc077402af009b00abc01dc02af00e700abc071402af075300abc242c02af07b500abc130c02af015100abc068402af090f00abc270c0e29013d8229804f60776013d808d804f60232013d84ed804f608ae013d8470804f611c6013d81a6804f61162013d81d5804f615de013d8036804f600d6013d8333804f6097a013d82a8804f614c6013d82da804f607d6013d803b81ed201a700150069c016401a700090069c000c01a700790069c01a401a70af90069c076c01a7011b0069c045c01a701150069c115c01a708310069c012401a703630069c0c9401a702a10069c0cec01a703670069c0b3c01a70ab30069c2bbc01a701630069c059c01a703690069c0c3c01a702f50069c25e401a709210069c12ec01a707610069c2b14090500498034801260be60049821e8012615f2004980ed80126002a004984188012600b2004980048012600060049803c8012608a6004981dd8012602360049808c80126022e0049808a8012614a2004984ed8012608ae0049822a8012601a600498024804f607ba013d81ef804f6075e013d8394804f601ce013d81ff804f60fb2013d8047804f600d6013d8048804f60aa2013d8239804f6000e013d81ca804f6025e013d8577804f60cce013d83f4804f610d6013d80b1804f602ce013d821c804f60faa013d8233804f60086013d825d804f60c1e013d82e88120a025f00030097c001c025f0af90097c076c025f08310097c01a4025f05f30097c21f4025f046f0097c02940ccd00d3857c8034e03b600d384188034e00d200d382f98034e00b200d380048034e027200d3822b8034e08a600d38069804be0672012f8237804be1566012f8441804be067e012f840c804be025e09c28069c01a401a705f30069c10f401a700590069c002401a702070069c000c01a700790069c046c01a701390069c276c01a704570069c114c01a703ab0069c01dc01a705550069c154c01a703f10069c006c01a707f30069c221c01a708190069c270c01a7043b0069c259401a704710069c113401a70449022240126002a004980698012600d2004982f2801260886004982238012608960049857c8012603b6004984188012600b2004980048012600060049803c8012602360049808c8012602720049808b80126022a004984ed8012608ae00498229801260092013d84ac804f60dca013d8559804f608a2013d804f804f6027a0157834f8055e089a015782248055e088a015782388055e0876015782f48055e110e015784418055e15da015785778055e13fa015784908055e032a0a7c8069c2be401a701db0069c20c401a700690069c17cc01a700030069c01e401a704530069c0eec01a701190069c01b401a700e30069c155c01a705050069c297c01a703ab0069c214c01a7087d0069c02940ccd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1a18481806860eb601a183cb8068613ee01a1855280686005601a183d9806860c1207f2803fc016400ff0009003fc02a400ff01ab003fc115c00ff0459003fc026400ff01dd003fc055c00ff0003003fc02cc00ff03ab003fc081c00ff0079003fc114c00ff03bb003fc046400ff0127003fc044400ff04b1003fc07ec00ff007f00d0c14dc034301c500d0c0684036b00e900dac1f1c036b055700dac07f4036b01d9026140686024a01a1808a8068613ee01a18552806860f6201a183d98068603da01a183d680686084e01a1806c81fca031706fd00c5c21ac0317048700c5c10e4031703c100c5c0f14031703c903f34055e00f2015782298055e0232015781d58055e0152015782e38055e0236) (ReplayFast.packedGroup 2 0x7f8001801fe0002007f8003801fe0236007f81d5801fe00f2007f822b801fe0152007f835d801fe08a6007f808c801fe0b8e007f834f801fe089a007f8224801fe088a007f8220801fe087a007f80ab801fe0192007f8577801fe00b2007f8004801fe024e007f808b801fe13b6007f822c801fe0752007f804b801fe0132007f80c5801fe00fe))))
def a8 : List (Nat × Nat) := [(36,0x38817907e830415c07903800a4040018), (63,0x7102f20fd06082bc0c802d01580a4030009), (84,0x1c40bc83f41820af03800b4052018), (100,0x2aa07102f20fd06081c405a029), (105,0x38817907e83e01820ae03800a4040018), (151,0x38817906082b815806801600a4030009), (158,0x38817907c03c015807803800c0052011), (171,0x1c40bc83f41820af01680a4042018), (172,0x5550e204b01fa0f006082640e006b01800b4048011), (197,0x76a2aa81a80cc064011002800c004), (207,0x3880fd06082bc13a099)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4770106c188c041b019502ba4079e15f201e7802c8079e001201e785688079e000601e780598079e00f201e780928079e023201e780938079e08b201e780f3808360886020d8223808360896020d80ee808360c4a020d84fb8083608a2020d8481808360f8e020d80d680836034a020d80fd8083603fa020d8279808360b2e020d80f68083603de042680f3c000c03cf007900f3c01a403cf045300f3c0eec03cf011b00f3c046403cf011300f3c115c03cf045500f3c10fc03cf05e500f3c031c03cf05e900f3c0eac03cf0aef00f3c01fc03cf06bb00f3c1d7403cf05c700f3c002c03cf080d00f3c202c03cf064f00f3c180c03cf00e900f3c27dc031501dd822980776077601dd83148077610d601dd821c807760fba01dd83178077613f209f680ddc27d40377013f00ddc27cc037707dd00ddc18940377043900ddc18a410d501a180018068600b201a180048068600d201a1803f80686016601a180548068600ca01a18063806860bd201a1821f80686088601a1822380686089601a1800880686003a01a1800b80686028e01a1822480686088a01a18050806860fd601a180da80686034201bb84fa806ee027e01bb84f9806ee0fba01bb8312806ee087201bb8314821aa0343045300d0c01640343000900d0c045c034301bb00d0c20640343000300d0c01a40343007f00d0c02cc034300a900d0c01940343045700d0c010c034305d100d0c0454034304bb00d0c031c034305e900d0c10fc0343044300d0c00440343001700d0c00740343014700d0c11240343044500d0c0284034307eb00d0c06d40343044700d0c112c0343012500d0c17240343045500d0c068403bb09f700eec222403bb062500eec1f1403bb072f04cb406ee00b201bb8004806ee018e01bb803f806ee0bd201bb821f806ee088601bb8034806ee000601bb8059806ee015201bb8008806ee002e01bb8032806ee003a01bb80a3806ee089201bb8222806ee014201bb83f5806ee036a01bb82e4806ee08b201bb822a806ee0ff201bb8441806ee0b2a01bb83e2806ee041601bb80d082222036b000300dac0194036b007900dac0464036b011100dac045c036b066700dac12f4036b06d500dac2484036b05a700dac1f84036b00eb00dac057408bd01a180348068600fe01a1802c80686001201a1800180686016601a180548068600ca01a1800e80686028e01a1822480686088a01a18050806860fd601a1800b80686002201a18063806860bd201a1821f80686088601a1822380686089601a181038068600f201a1822980686077601a1808c80686022e01a1808a8068608ae01a1804f8068602ae01a183d980686036601a1825980686064201a1814f806860c4a01a183ee80686087201a18435806860cce01a1825e80686108a01a183018068600d601a18184806860f1e01a180ae806860e6e034280abc114c02af045700abc027c02af006500abc049402af013900abc045c02af011500abc220c02af092100abc12ec02af05d300abc24d402af019500abc036402af07c100abc120c02af06dd04cb4051e040e014780928051e02720147822c8051e08ae014782298051e089a014782f68051e099a014783128051e03560147822d8051e13ee014782598051e0b320147804f8051e040a014785338051e09da014780f48051e0c7a014782ac8051e018a061c8054c031c015305f70054c081c015301250054c04e4015301170054c02a4028f013700a3c0284028f044500a3c1124028f044d00a3c1334028f062500a3c27dc028f04b300a3c1ecc028f01d500a3c1fcc028f05d300a3c24d4028f00d900a3c20040c39013783f5804de033e07de8054c082c0153013f0054c1ecc01530a610054c221c0153044d0054c0284015304490222401fe00b2007f8004801fe0006007f803c801fe08a6007f81dd801fe0236007f808c801fe024e007f808b801fe13b6007f822c801fe08ae007f822a801fe0756007f8054801fe00fe01378072804de0b8201378301804de094e01378078804de011e01378048804de013201378481804de116a013783ad804de0f2e01378105804de027e01378015804de0f6601378530804de00aa01378226804de0fe601378224804de087a013782228110200ff0157003fc02a400ff00c9003fc01e400ff0453003fc046400ff03ab003fc171c00ff011b003fc115c00ff06bb003fc000c00ff0059003fc002400ff00b3003fc2bbc00ff03bb003fc049400ff0111003fc1a7c00ff044d003fc112400ff0445003fc110400ff043d003fc01fc026f064f009bc16e4026f0551009bc149c026f09a1009bc01ac026f01f7009bc03a4026f0019009bc062c026f01ab009bc116c026f09f7009bc2a94026f0591009bc1ecc026f01e9009bc1fcc026f00d902ae401fe02ae007f8054801fe0192007f803c801fe08a6007f808c801fe0756007f82e3801fe0236007f8001801fe13b6007f841e801fe08ae007f835d801fe00b2007f8004801fe0166007f8577801fe040e007f81dd801fe0242007f8092801fe024e007f8528801fe08aa007f8003801fe0002007f803f804de0aaa013782a9804de03f6013780e1804de0036013780d0804de01d2013784fc804de028e013783e3804de0aae013780c5804de011e01378049804de026e01b58303806d6084e01b583b4806d613de01b582b1806d608e601b581fb81212026f01fd009bc0484026f0139009bc276c026f0459009bc115c026f01ef009bc165c026f0451009bc13ac026f00d9009bc04dc036b063702194068600f201a1822980686023201a182e3806860d3e01a1822680686089201a1822280686088201a1821e80686077601a18001806860ece01a1802c80686001201a1805980686040e01a18092806860b9201a180d0806d60c7e01b580c5806d6089601b582f5806d6074e01b58223806d60bc601b582ab806d6133e01b580fb806d6032601b5804380b92034301ab00d0c27dc03430aa500d0c1ec4034307b300d0c07b4034307f300d0c0364084d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc981dd8032603b600c9808d80326023200c9809380326027200c9822c80326082200c9822a80326081e00c982588032603be00c981d58032615de00c9835d803260192020f82e38083e041a020f803f8083e0bca020f84188083e0a2a020f83f48083e0886020f84dc8083e02c6020f82238083e0366020f82258083e00a6020f82ab8083e0aa2020f820e8083e074e020f80358083e000e020f80788083e14fa020f80ca80c32041b011b0106c0eac041b04570106c1aec041b0aef0106c04fc041b00b30106c114c041b009f0106c0eec041b01190106c0444041b01390106c044c041b04550106c019c041b000b0106c2034041b07af0106c1d74041b064f0106c190c041b06030106c1384041b) (ReplayFast.packedGroup 2 0x41f01ff0107c076c041f04590107c1044041f04550107c103c041f04b10107c07dc041f00e10107c014c041f08290107c06cc041f09d50107c1454137100c9802c80326001200c9809f80326000600c980598032608a600c9822b80326013e00c980ff8032600f200c980348032615f2))))
def a9 : List (Nat × Nat) := [(63,0xe205e41fa0c105780b4052018), (84,0x1c40bc83f41820af03c01c40c205001700b0038018), (100,0xe205e41fa0c103f81c405a029), (155,0x17403880fd06082bc038018), (163,0x34487102f20fd06081e00e2061028013004001d), (171,0x1abcba01c40bc830414208003f81840a001d00c0044014004), (208,0x38817907e830415e07803880a403000d), (218,0x1a20cba5d02aa07102f20c105782640e20610148074014004), (221,0x3579740aaa1c406082040e2061), (238,0x1c08d5e5d02aa87102500c103f01c4060029), (243,0xba05550e205e41fa0c104001f80e2029), (262,0x7102f207f038818406002e01680a4032011), (263,0xd5e1c407e830415c09003881a80d2029)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10584268041600660602807dc035c01f7043b007dc075401f707b3007dc082c01f701ff007dc000c01f70079007dc01a401f70453007dc0eec01f701db007dc046401f70127007dc115401f7040f007dc12c401f705c9007dc014c01f709b7007dc113401f70449007dc111401f70441007dc11c401f70861007dc11bc01f70853007dc23d401f70551007dc00cc083900d7824a8035e000600d7857c8035e15a200d780688035e109a00c980648035e154200d7854281f3a01a30af90068c2b4401a301d50068c1ecc01a3020b0068c000c01a300790068c114c01a303bb0068c046401a301270068c294401a309db0068c115401a303af0068c039401a306030068c06fc01a3000b0068c00cc01a307eb0068c107401a300ed0068c0fb401a3044f0068c11cc01a306250068c072401a3046b0068c22f4019309e903f0402a6021200a98072802a601fa00a98082802a601f600a98049802a608a600a9822b802a6013e00a98099802a6027200a984ed802a600a600a983c7802a6089e00a98094802a615ca00a9839f802a60cae00a980dc802a6080a00a9840e802a6109a00a9839d802a609da05ce8049c0824012700c90049c0344012700c70049c17a40127043f0049c110c012704470049c112c012700930054c07dc015300eb0054c0394015300e10054c051c015300a9006bc03ec01af0acd006bc014c01af090d006bc113401af0591006bc064408bd00a98001802a600d200a9802c802a6001200a98049802a601d200a98068802a6019200a98059802a6028e00a980548035e00f200d780888035e034200d783fe8035e000e00d780328035e0a6e00d7849b8035e01c200d780728035e03ee00d780638035e0bd200d7821f8035e088600d782238035e089600d7809f8035e024e00d7822c8035e082200d7842f8035e03f600d7806b8053600a6014d8486805360366014d820c805360b22014d844f8142201af0453006bc115c01af009f006bc048401af0139006bc0f9c01af0641006bc299401af00d9006bc035c029b039900a6c0114029b047702ba4051e0126014780708051e01d2014780fb8051e0192014780688051e018e014782f48051e087e014782218051e088e014782258051e00b2014780048051e027e014780018051e00f2014782298051e07760147808c8051e0272014780898051e08ae014780338051e00160147835a8051e0bae014780f48051e0b22014780298051e08b60147807d8051e0c820147831281982012700590049c0024012700030049c01e40127009300a3c019c028f000b04054024e00060093802c8024e0012009380598024e027e0093803c8024e024e0093820e8024e08a6009381dd8024e14a2009384ed8024e0126014780a380536075e014d81f6811ca028f045700a3c01e4028f012700a3c0164028f000900a3c04fc028f000300a3c02cc028f054300a3c085c028f011500a3c0824028f00c900a3c0344028f020100a3c024c028f074700a3c03f4028f041d00a3c0fbc028f01fd00a3c114c028f011900a3c0844028f00c700a3c17a4028f043f00a3c110c028f044700a3c112c028f006900a3c0eec028f011700a3c1e4c028f0acd00a3c2434028f044d00a3c1124028f044500a3c0284028f014700a6c155c029b0a5f00a6c0e94029b04bd00a6c29f4029b0a9503134051e09620147822c8051e08ae0147822a8051e08a6014780ec8051e0122014784828051e0fc2014784418051e029a014780a78051e0986014780c0813e2012700790049c049c012700590049c00240127013f0049c000c012700b30049c150c012702170049c0824012700c90049c0344012702010049c1074012700690049c114c012703bb0049c0464012701170049c115c012704550049c0ed4012701c90049c155c012705510049c02440127009300a3c06fc028f090500a3c0864028f00a100a3c1114028f044900a3c1134028f0acd00a3c1134028f005900a3c0024028f013f00a3c000c028f00b300a3c114c028f03bb00a3c049c028f0a5100a3c276c028f075900a3c051c0437020304c8408660fc20219845e81faa042f0209010bc0164042f0009010bc04fc042f00c9010bc0344042f0201010bc000c042f00b3010bc114c042f0457010bc027c042f0079010bc01a4042f0125010bc04e4042f0a51010bc276c042f0455010bc04dc042f00a9010bc0284042f0203010bc042c042f0445010bc13ac042f0449010bc1134042f0825010bc2b34042f061b010bc1e7c042f03d3010bc02e40ab1020180638080600060201802c808060012020180598080600f2020180348080615f2020182298080607760201808c8080614a2020184ed8080608aa020185688080600ca0201802f8080601420201805480806088a0201822480806089a02018566808060c06020183cf80806037e020180e4808060402021780a88085e033e02b08100c17dc04030ab50100c22f4055900d180648034600b200d1800480346027e00d1800180346016600d181048034600f200d180348034608a600d181dd8034603b600d1808c80346024e00d185288034613b600d1822a803460be600d1821e8034601a20201820e80806042a020181d7808060c06020181f68080608e6020180df808060016020180978080603920201800a8080603aa020180328080600be020183d980806132a020184e480806117a07008068c01a401a305e50068c110c01a304470068c112c01a300c90068c016401a300090068c04fc01a304530068c115c01a3009f0068c000c01a30af90068c04e401a301130068c07dc01a300e90068c083c01a309830068c03ec01a306410068c080401a300d90068c035c01a300d1010bc20a4042f035b010bc0cec042f030f010bc116c042f0a83010bc1894042f02f5010bc1df4042f0065000a4085600060215802c808560012021580598085600f20215857c80856024e021582a180856159e0215821d808560bd20215856880856002a021580058202a0423006b0108c00040a09) (ReplayFast.packedGroup 3 0x119006bc041401af013f006bc113401af0449006bc111401af0147006bc002401af084d006bc035c021306030084c002c0211014780ea8051e027e014782268051e0892014782228051e00060147857c8051e00ce0147808482b42027f05c9009fc1154027f04cd009fc1a5c027f0625009fc1a2c027f044f009fc024c027f07c50228404260876010980348042608aa01098207804260962010982e4804260882010982388042610c2010982378042600fe08f48082c0754020b07b30082c082c020b00030082c01e4020b04530082c0eec020b01270082c0414021300e50084c014c0213063f0084c213402130aaf0084c1144021300b30084c02a410bd0105808c80416024e0105845a80416083a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x455002bc2b7c00af01d5002bc11ac00af0669002bc189400af044d002bc11a400af0451002bc113c00af0449002bc117c00af00f3002bc111400af0463002bc041400af07dd002bc1fac00af09b3002bc2bf400af04c9002bc015c0fc101058220804160876010584298041602e20470806bc075401af0003006bc01e401af0453006bc0eec01af) (ReplayFast.packedGroup 0 0xaf0447002bc116400af))))
def a10 : List (Nat × Nat) := [(43,0x37699743880fc070030415008803f01c40da060027012005c0250110084030011), (73,0x7102f20fd06081fc0e2029), (84,0x6af0e205e418207f03881bc0d2029), (100,0xba01c40708240042011), (104,0xdda5d00e205e41f80c10388194052021), (107,0xd5e1c40bc83801820710350198052021), (125,0x35787102f20fe07e03e01820710350198052021), (130,0x18d8ba20c105882a005c025), (159,0x6b10e205e41820a003881b40cc029), (163,0xd5e1c40bc83040e206d0330184052021), (256,0x1c40bc83f81fa0c105782000e206f01600a4042018), (264,0x4a00d003701800a4022007), (266,0xe205e41fc0fd06082b81000710340190058029), (268,0x17401820b704a022003c018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f83d9800be1042002f8105800be00a2002f8352800be104e002f8226800be0892002f8222800be00ae002f802d800be00ca002f8017800ce0e460033804d81caa005f00030017c2be4005f002f0019c112c006704470019c110c0067043f0019c10ec00670ad10019c032401a1002f857c800be0006002f80ea800be1042002f8028800be00b6002f8032800be005e00338413800ce006600d783d98035e041600d7803c8035e08a600d781dd8035e023200d7809c8035e08ae00d7824a8035e12f600d783138035e14ea00d782308035e099e00d783cc8035e0dae00d7849c827da01a3002f0068c2be401a300690068c000c01a301d50068c208401a300510068c209c01a306a50068c113401a304490068c111401a300570068c116401a304550068c2b7c01a3011b0068c046401a304530068c239c01a30a110068c17ec01a3006d045840196089e006584bd801960896006582238019608860065821f801960876006585688019601920376802dc2be400b701db002dc075400b70069002dc000c00b70821002dc014400b70827002dc1a9400b7044d002dc112400b70445002dc015c00b701df002dc20c400b70059002dc002400b70067003f400be15f2002f80ed800be03aa002f8034800be0006002f8410800be00a2002f8413800be0d4a002f8226800be0892002f8222800be00ae002f80ef800be1062002f822b800be0236002f803c800be15de002f8019800be0f66002f8105800be0266002f8090800be0232002f822c800be0822002f84ed800be08aa002f8229800be07ce002f83b9800be1022002f803b800be0b6a002f82aa800be0aa6002f81f8800be0386002f800d800be005e005b82dc8016e011e005b80358016e0866005b825e8016e039e005b81cc8016e10d6005b846e8016e12e2005b80a88016e00b608de802bc110400af0459002bc115400af0adf002bc19bc00af0443002bc111c00af044b002bc125400af00570032c11ac00cb0ad10032c10ec00cb046f0032c05c408e1005782208015e08aa005782078015e0962005782e48015e01920057821d8015e08de005782bd811c200a300330028c075400a308210028c1ecc00a300030028c01e400a300690028c2be400a3011b0028c046400a304550028c103c00a304b10028c172400a304570028c114c00a305c70028c014400af081b002bc06e400af00c9002bc1e9c00af043b002bc26dc00af043f002bc113400af0443002bc112400af0447002bc111400af044b002bc110400af0471002bc03ec00af0861002bc1aec08dd0051803c8014608a60051808c801460066005182e38014603aa005183d9801460416005180018014600d20051857c801460236005180938014608aa00518207801460962005182e48014608ae005180288015e0166005785688015e08760057821f8015e0886005782238015e08960057806b8015e028e0057835d8015e116a005784818015e10be005780548015e13ee005783128015e099a005782268015e0892005782228015e0882005782388015e10c2046e8028c00cc00a301d50028c1ecc00a3020b0028c116400a304550028c2b7c00a300030028c01e400a300690028c114c00a303bb0028c046c00a301190028c115c00a300090028c015c00a304950028c283c00a3044b0028c111c00a304430028c19bc00a30aef0028c1aec00a300510032c0df400cb08910032c113c00cb06670032c29cc13110051822b80146023600518577801460232005184ed8014608a6005180288019601ea006581fb801960806006583cb801960032006580178138200af0009002bc01e400af0453002bc046400af0033002bc171c00af01d5002bc1ecc00af020b002bc116400af0455002bc2b7c00af0069002bc11ac00af0625002bc113c00af00570032c035c00cb044b0032c111c00cb04430032c10fc00cb066f0032c10ec00cb00510032c034400cb03f7040e4015e0012005783128015e089e005780198015e03aa005783d98015e04160057822c8015e08aa0057856f8015e00f2005780348015e02660057808d8015e02720057822b8015e08a6005781ed8015e07ca005782db8015e0d76005783088015e02560057853a8015e07fa005782028015e0cde005784fb8015e08860057804f8015e0cf2005783558015e088e005784338015e07ae005783198112a006701d50019c1ecc0067020b0019c1164006704550019c2b7c006700030019c01a400670af90019c076c006701330019c115c006703b70019c0eac0067066f0019c110c006704470019c112c006704950019c015c0067005f0019c00cc00cb00d70032c16dc00cb0065007ec113401fb0449007ec111401fb0105007ec2b4401fb0009007ec11ac01fb044f0312401960f660065800180196024e00658266801960cd20065809f801960c4a00658481812ca00bf01d5002fc208400bf0459002fc115400bf0adf002fc1a9400bf0827002fc113400bf046b002fc112400bf0ad1002fc11140209005780ea8015e1042005783d98015e08b20057822a8015e15be005782078015e0962005782e48015e1036005780dc8015e0192005783d38015e136e005780828015e089a0057822481112006701d50019c1ecc0067020b0019c000c006700790019c01a400670af90019c076c006701190019c049c006705c90019c1154006704530019c0f64006703e30019c171c006700e10019c01b4006706210019c0eac006705050019c06fc0067000b0019c00cc00af0543002bc107400af00fd002bc03fc00af0057002fc1f1400bf0201010a4015e08b20057822a8015e15be005783378015e0886005780ea8015e00ae005f80328017e00be014d856880536020a014d8222805360892014d82f880536089a014d82f780536099a014d8566805360c4a014d82278053601e6014d82f6805360212014d85098053615fa014d83db80536055a014d80b880aba021304550084c103c021304b10084c1724021309950084c2184021302b10084c26cc05b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x518343801460ad2005181058014607a6005183d98014615ca005180198014600a200d18294803460b8e00d18029803460b7e00d182258034602d600d1821280346088e00d1801d803460886043e802dc115c00b7011b002dc2bbc00b703ab002dc114c00b703bb002dc04cc00b70119002dc294400b709db002dc116400b703df002dc100c00b7072b002dc03dc00b70473002dc026c00b7075b002dc1e5c00b7038b002dc1c8c00b70687002dc15a400b703d3002dc00cc00b700e7002dc014400b700e5029440146072a0051823f801460eba07188019c0eec006702110019c15440067000b03b4400be0006002f803c800be00d2002f857c800be0266002f808d800be08b2002f822b800be03aa) (ReplayFast.packedGroup 2 0x14600060051803c801460236005184ed801460f2e0051800c8014608ae0051822c8014607560051840a801460136005182d0801460eb6005182e480146005e005183408014600b60051835e8014615de005180ef8014608a6005181dd8014602660051808c8014608220051822a80146081e005182588014614a200518239801460ada))))
def a11 : List (Nat × Nat) := [(23,0x1c40bc8304052021), (25,0x128034015006e030014809004401c00a8044014004), (40,0x1c40bc83040fa07803a01b005a029), (43,0x70231b071018209001700b0042011), (45,0x38817903f01f40ca04001800b4052011), (47,0xdda1c4070030415009003800b804a021), (50,0xe203f01e009003e01c0042011), (132,0x1c406683241820a8050027805c02c00f0070030011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaef000cc1af40033005b000cc0064006700f50019c00cc00a307750028c006c00a309fd0028c154c00a300990028c246c00a309ff0028c1eb400a3052f0028c1c7c00a301310028c030400a303950028c025c00a306d70028c1a7c00a3044d0028c112400a304450028c110400a3043d0028c1f6400a300fb0028c01ac00a304dd0028c014401fb0675007ec0f1401fb08c9007ec21ac01fb05fd007ec119401fb0b07007ec284401fb0a330235403ee0d3e00fb8226803ee089200fb8222803ee088200fb821e803ee0fb200fb822b803ee023600fb803c803ee000600fb8577803ee075600fb8017803ee00d200fb8229803ee077600fb808c803ee0aae00fb82dc803ee115e00fb8000803ee10d600fb8248803ee031600fb8232803ee078a00fb8464803ee0bfa00fb8583803ee142200fb8519811aa012f09db004bc000c012f0033004bc006c012f0115004bc00bc012f0457004bc1164012f0079004bc0eac012f011b004bc154c012f0099004bc14bc012f01c9004bc0e54012f09ff004bc246c012f0097007dc27f401f70775007dc172401f70681007dc016c01f706bd007dc2bbc01f70453007dc0eec01f7011f007dc046401f70455007dc27dc01f70839007dc113401f70449007dc111401f70441007dc10f401f707d9007dc014401f70557007dc16e401f708af007dc06fc01f70001007dc21ac01f7018b007dc10e401f70465007dc0f8401f70851007dc22f401f708d303ea4014608ae0051822c801460132005182298014600da0051803580146031606748019c1724006700790019c000c0067002f0019c1a040067005b0019c115c006703ab0019c046c006706bd0019c2bbc006704530019c0eec006701190019c044c006704550019c00cc00a309f70028c014401f7000b007dc203401f70075007dc1d7401f7064f007dc16e401f7006d00c5401460232005180348014600f20051800180146005e005183408014608ae005181d58014602360051835e801461232005182e48014600b60051800c8014601f6005180198014613ee0051831280146099a00518226801460892005182228014608820051821e8014601ea005180ef8014608a6005181dd80146023e00518028803f607c600fd8036803f6115e00fd807e803fe104200ff83f9803fe12de00ff840c803fe10d600ff81cb8214201fb0003007ec01e401fb013d007ec237401fb07f7007ec2a44110100518017801460d02005180198014613ee0051831280146099a00518226801460892005182228014600320051807a801460b920051803c8014600060051802d8014608ae005181d58014602360051835e8014603be00518034801460f6a00518028803f6013600fd8410803f6027a00fd855781c5201f703ab007dc114c01f703bb007dc155c01f70551007dc01b401f7000b007dc003c01f50033800c800ce0b920033803c800ce000600338017800ce0d020033802d800ce07560033808d800ce12320033822b800ce0d7a00338034800ce08a6003381dd800ce023200338466800ce006600fd82ab803f60aa200fd8036803f6001600fa8019c2944006709db0019c114c006703bb0019c0eac006703fd0019c11cc006703950019c0464006700030019c01e4006708cd0019c0064006705c90019c00bc006706810019c016c0067011b0019c2464006704570019c1af400670aef0019c01a4006701330019c044c006704550019c038c00670033007ec03ec01fb000b007ec203401fb075d007ec0e7c01fb00d1007ec193c01fb096d007ec138401fb047b007ec02fc01fb056b007ec0f240ac900fb834f803ee089a00fb8224803ee088a00fb807a803ee00a200fb804d803ee104200fb8485803ee104e00fb83aa803ee01ee00fb8225803ee0bd600fb8223803ee136600fb8221803ee0fd600fb821f810ea01ef00f5007bc125401ef0627007bc29dc0cb1009b807a8026e030e009b84438026e1466009b821d8026e087e009b82218026e088e009b82258026e092a009b83138026e14ee06588028c03d400a304590028c104400a304550028c103c00a304b10028c1ecc00a309b90028c221c00a3043b0028c10fc00a304710028c110c00a301730028c111c00a308270028c112c00a304950028c189c00a306590028c29d408c1003382e4800ce00f200338001800ce005e00338340800ce00b60033822b800ce07560033808d800ce0d7a00338071800ce0d3e00338226800ce089200338222800ce00320033807a800ce00d20033822c800ce08220033822a800ce081e00338258800ce0416003380a1800ce021e003383d9800ce137200338068800ce110e0033821d800ce087e00338238800ce0886003380b9800ce088e00338485800ce0896003380b482132003305c9000cc01e400330003000cc00bc00330681000cc016c00330457000cc0eac0033011b000cc1af400330aef000cc114c003303bb000cc04cc00330119000cc2944003309db000cc11640033075b000cc205400330797000cc16840033009b000cc0264003300190019c0144006703fd0019c11cc0067056d0019c15a40067020b0019c0f4c006707b30019c00cc01ef00e3007bc043401ef010f007bc1a7c01ef044d007bc112401ef0445007bc110401ef043d007bc034401ef0769007bc1fcc01ef006b052c40346023200d1808980346001605d68028c000c00a300790028c046c00a309db0028c1e5c00a300190028c116400a304570028c0eac00a308150028c025c00a305a10028c1d6c00a305c90028c00bc00a306810028c016c00a306bd0028c2bbc00a304530028c0eec00a3011f0028c046400a309f70028c189400a304cd0028c113400a304490028c111400a304410028c10f400a307d90028c014401a303f70068c034401ef006d007bc155c01ef05b9007bc22bc01ef0851007bc06fc01ef000b007bc0e5c01ef01cb007bc21ac01ef0467007bc163c08c900d782268035e088e00d7822f8035e136604628068c1bf401a304e10068c0004090d) (ReplayFast.packedGroup 3 0x173002dc05c4057d004f822b8013e0256004f81fe8013e0266004f80908013e13b6004f82dd8013e0ad6004f80278299200a303fd0028c050c00a300cb02b5400ce08760033821f800ce088600338223800ce08960033824a800ce08a600338036800ce07fa00338103800ce03b60033822a800ce081e00338258800ce0b92003384ed800ce0c7e00338267800ce0d3e00338464800ce089a00338224800ce088a00338220800ce0cf600338237800ce0af600338582800ce02e20033850f800ce109a003380a0800ce01d2003384c78118a0033002f000cc1a0400330207000cc000c00330079000cc01a40033011b000cc0454003305c9000cc276c00330459000cc115c00330453000cc0eac0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b82078016e0962005b81058016e0286005b80a08016e0f66005b84dc8016e1422005b80b58016e0fd2005b80b98016e02e202be8027c0e6c009f01330027c1164009f04110027c1154009f040f0027c12c4009f09db0027c115c009f012b0027c0144009f004f002dc082c00b70141002dc1ecc00b709b9002dc284400b7016b002dc1fa400b7) (ReplayFast.packedGroup 0 0x16e08b2005b82088016e08aa))))
def a12 : List (Nat × Nat) := [(12,0x38817906081f405a029), (25,0x2e8871018207d03c81a80c803001600a404e020), (39,0x2aa87102f20c103e81e40d603e01700b003a015), (40,0x5f00fa07a03c818407801d), (45,0x5550e2030410207d03c80b8058018), (77,0x7102020c105081f80fa06d03300b4038018), (104,0xe205e40b00300148080032011), (107,0x35819743880a004e8264098048), (123,0x702357840418207e03e81b40cc02d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b81cd8016e11e2005b84798016e1016005b82a78016e017e005b80878016e0b02005b84b58016e01c6005b80eb80302008b004f0022c2944008b04530022c0eec008b09db0022c0ff4008b04930022c0064008b002f0022c000c008b00790022c01a4008b01330022c0494008b01190022c0454008b04590022c115c008b0045002dc01c400b700ad002dc033400b7005b007ec1dac01fb00fd007fc032c01ff0051007fc1e1401ff04df007fc027401ff0473007fc155c01ff054f007fc1c7c01ff07ad007fc0e5401ff00e9007fc000401ff0031007fc160c150100fd8034803f6015a00fd8017803f6000600fd803c803f608a600fd81dd803f6023200fd8093803f6022a00fd822a803f6081e00fd8258803f60b9200fd84ed803f608ae00fd8383803f610f600fd846d803f602e200fd8430803f601d200fd8511803f602c600fd82ab803f60a0a00fd80fd803f60fde00fd81da803f6083a00fd8021803f60062052e8066c01a4019b00710066c02b4019b00450066c01e4019b01190066c013c019b07290066c2944019b04530066c0eec019b09db0066c0ff4019b04930066c0064019b002f0066c1a04019b00030066c0454019b077b0066c12f4019b03b50066c03f4019b02110066c1d14019b00e90066c038c019b00f504bf401c6008a00718027801c614a200718229801c60776007184ed801c607fa00718249801c6003200718017801c600060071803c801c6023200718066801c60ef60071825e801c604220071807e801c601d20071803880d1201fb0133007ec045401fb014303c240336003200cd82f480336087e00cd822180336088e00cd822580336008a00cd803c80336023200cd8027803360e5200cd85288033608a600cd81dd8033613b600cd81fe80336092600cd8017803360d0200cd80018033600d200cd809980336022a00cd822b8033610f200cd802d8033610fa00cd844480336019600cd8028803360f0a00cd85028033609be00cd8095803360a9e00cd836b8033600020a7c8022c01e4008b01190022c013c008b07290022c0064008b002f0022c1a04008b00030022c01a4008b04530022c0eec008b01150022c115c008b00450066c0044019b07470066c1eb4019b03b50066c032c019b00cd007ec155c01fb00e9007ec038c01fb097f007ec03d401fb00ad007ec21e400e100f581ae803d60e2a00f581a2803d606da008f80b88287a00e306690038c113400e304490038c111400e300690038c208400e309e300204013e14a2004f82298013e0776004f84ed8013e07fa004f82498013e0032004f80178013e0006004f803c8013e00d2004f80908013e0232004f808b8013e022a004f822b8013e08aa004f80478013e00d6004f80488013e009e0071825e801c611e200718022801c600c600718008801c60e8e0071838f801c60f5a007181da801c6039200718065801c6019a0071803d801c600e200f58334803d601fa00f580a0803d201fb0453007ec01b401fb03bb007ec277401fb00fd007fc06fc01ff0551007fc039c01ff00330580403f60cd200fd8226803f6089200fd8222803f608aa00fd810c803f6117a00fd84f180b5201eb044d007ac112401eb0445007ac110401eb01d9007ac006401eb002f007ac01e401eb0453007ac0eec01eb01db007ac046401eb0127007ac12c401eb0459007ac115401eb00e9007ac154401eb01bf007ac086401eb043b007ac00cc01eb067b007ac11bc01eb043f007ac03b401eb0171007ac05b401eb0443007ac161c01eb04b7007ac11a4088d0071808c801c600060071803c801c6119a00718229801c600da007181fe801c6003200718017801c60d0200718034801c6077600718093801c608aa0071836f801c60cde00718221801c6088e00718225801c600e200f58073803d60aa200f580df803d6043200f5821d803d601ea00fd807e803fe01da00ff82c3803fe0a8a00ff82d7803fe0ae200ff8265803fe020e03be807ec006401fb0069007ec1b7c01fb066f007ec110c01fb0447007ec112c01fb0495007ec191401fb002f007ec1a0401fb00fb007ec04bc01fb0471007ec02b401fb0445007ec1a9401fb044d0224403ee08aa00fb8207803ee096200fb82e4803ee0dda00fb82bd803ee0e2a00fb858380afa01eb0459007ac104401eb0455007ac103c01eb04b1007ac172401eb020b007ac050401eb0a5d007ac109401eb02b3007ac1bb40569007b84ed801ee08ae007b8095801ee00f604328038c114c00e3006d0038c081c00e300330038c18fc00e308830038c1e9c1191004f82298013e08aa004f80488013e00d6004f80368013e011e004f81d38013e14a2004f81dd8013e13b6004f81fe8013e0926004f800c8013e005e004f83408013e0006004f80348013e0266004f80908013e0226004f808a8013e08ae004f8027801c603ae007181da801c6075e00718038803d60e8e00f58298803d60e8a00f5802d803d60f0a00f58060803d60dbe00f5804b803d60cde00f58435803d6088600f581cc803d6079a00f58223803d6089600f5853e803d614ca05ba8060c1164018304110060c115c0183087b0060c21e401830aa90060c05c40183016d0060c1994018308db0060c16dc095d004f82298013e00d6004f822a8013e011e004f81d38013e03b2004f81fe8013e0032004f80178013e0d02004f80018013e00f2004f80348013e0776004f80998013e024a004f808c8013e022a004f82588013e14a2004f84ed8013e08b2004f822b8013e08e6004f81ca8013e0736004f84358013e0872004f83ee8013e009e00c180198030603e600c181ee8030601ce00c182a88030600b600c183b580306012e00c18060803d6019600f58028803d6013a00f583d6803d6002200f58018803d60b0605888060c1f8c0183087b0060c21e401830a7b0060c05c40183016d02814025e08aa009782078025e0962009782e48025e012e00c182bd803060dea00c1858381fa2012f05f7004bc2224012f07d9004bc2c1c08c9) (ReplayFast.packedGroup 3 0x718017801c60d0200718103801c600060071803c801c603b60071808a801c608ae007181da801c6074a007183a3801c60b56007183a2801c600b60071804b801c610d600718349801c60c5200718226801c60c4a00718224801c6119200718222801c6160e0071808281faa00b70119002dc1ca400b70453002dc0eec00b70133002dc044c00b709db002dc002c00b70643002dc034400b7093d002dc160400b7080b002dc02f400b7010f002dc130400b7047d002dc03a400b703e5002dc123c0cad0045803c80116023200458027801160e52004581fe80116003200458017801160006004580348011608a6004581dd8011602660045808980116022a0045822b80116008a005b80058016e01a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bb0038c048c00e3011b0038c046400e30a510038c276c00e30071004bc11cc012f0557004bc0e54012f039b004bc03a4012f086b004bc03ec012f00970060c1bd401830a070191401c6003200718034801c6008a0071836f801c60cde00718221801c6088e00718225801c6009e00718528801c608a6007181dd801c613b6007181fe801c60926) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x690038c011400e306df0038c19bc00e304430038c111c00e3044b0038c125400e306450038c013c00e303fd0038c00bc00e306810038c000c00e300790038c114c00e3) (ReplayFast.packedGroup 0 0x38c006400e3))))))
def a13 : List (Nat × Nat) := [(34,0xe205e41c00c103e81e405201d), (39,0xe205e418207d03c80a404e01d), (45,0x1c40bc81f40f205a02600c0058029013008804001900a0044014004), (56,0x2aa87102f20c103e81e405201d), (61,0x71027407d03580f803400b), (71,0x3880ff066830415e0ad), (122,0x1cfc3880f007003040fc070030013005c02c), (125,0x73f0e203841820af03f01c0058018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30013c002c004f064f0013c044c004f002f0013c190c004f06810013c27dc004f06250013c1334004f044d0013c1124004f04450013c1104004f00450013c0064004f00690013c045c004f00970013c2abc004f00270038c11bc00e302ed0038c1f7400e30a570038c10e400e308190038c21ac134d002780348009e005e0027800c8009e012e002785578009e08a6002781dd8009e00f20027808c8009e0006002780058009e0c9e002783408009e13ee002783128009e099a002782268009e0892002782228009e008a002780888009e022e002780898009e015a002780388009e09de002780608009e06ce0027817a8009e08e2002781b18009e08760027836a8009e14ae002780138032e11fe00cb84ec8032e10b606ce8060c01a4018300ad0060c01e40183002f0060c000c0183000b0060c202c018306250060c04cc018301270060c044c018304590060c1044018304550060c103c018304b10060c276c018304570060c114c018301710060c023c018309b90060c288c0183020b0060c07ec018306570060c1cec01830a730060c1df4018305db0060c17ac0183097d0060c194c018307350060c0fcc10b900718034801c6015a00718017801c600320071804b801c6155e0071803c801c6000600718005801c6101600718340801c613ee00718022801c608a6007181dd801c602660071808c801c602260071822c801c608220071822a801c6081e00718258801c608ae007181bd801c606be0071817d801c606ea00718539801c602a2007180b8801c60c0600718070801c6062a007184dc801c60bf6007184ec801c60416007181dc816da008b00190022c00bc008b06810022c000c008b00790022c01a4008b04530022c0eec008b01db0022c04cc008b01190022c044c008b01150022c115c008b04550022c011400e309f70038c189400e304cd0038c113400e304490038c111400e304410038c01c4018301cd0060c002c0183080d0060c0344018306470060c0e6c018308f10060c14c4018305810060c193c018300910060c2234018308970060c12f40183054f0060c10e40183043b0060c11bc018303b70060c041401830a350060c11c4018306df0060c03040fc500718017801c60d0200718022801c613ee0071800c801c600f200718034801c602660071808c801c613b60071822b801c608a600718027801c600e200cb81da8032e012e00cb85578032e01f600cb82f28032e06be00cb819d8032e088600cb8065803f6015a00fd8223803f606c600fd8225803f6028a00fd841b803f60c2200fd82e3818fa01f70069007dc00bc01f70019007dc011401f7004f007dc025c01f70aaf007dc01c401f703b9007dc0ed401f70395007dc1a0401f709f7007dc189401f704cd007dc113401f70449007dc111401f70441007dc000c01f70079007dc114c01f703bb007dc04cc01f70119007dc281401f700c1007dc17a401f702c1007dc11bc01f70347007dc10fc01f707dd007dc110c01f70439007dc111c01f7086b007dc112c01f700cd007dc0c2401f70883007dc057401f70821007dc0d0c01f70767009e40336022e00cd808a8033608ae00cd840c8211201830aaf0060c1164018304110060c11540183040f0060c12c4018309db0060c05c40183008f0060c26e401830a230060c082c018301fb0060c1ef4018304ab0060c032c06dd009783408025e040e0097822c8025e08220097822a8025e081e009782588025e151a009784b98025e06a6009780568025e02e20097828b826e200e300690038c00bc00e300190038c011400e3004f0038c1a0400e302070038c045400e304570038c01c4012f0a8d004bc0dfc012f0835004bc0b6c012f00cb004bc058c012f05ad018c401c600d200718017801c6003200718022801c6009e00718340801c613ee00718001801c600f200718229801c6077600718099801c6023200718093801c6022a007184ed801c608ae00718557801c600e2009782f28025e06be0097819d8025e0886009780658025e015a009782238025e06c6009782258025e0166009780a28025e106e009783088025e0f2a009783c28025e0f32063e8038c2abc00e301150038c00bc00e300030038c1d1400e304570038c1d1c00e300690038c006400e300450038c013c00e306810038c27dc00e306250038c133400e3044d0038c112400e304450038c110400e300790038c2be400e301110038c12c400e304550038c281400e3005b0038c01c4012f046f004bc0a7c012f0347004bc1f74012f00cb004bc15f4012f0927004bc10e4012f05ad004bc1354012f01cf004bc21ac012f0883004bc0574012f014f004bc13e4012f0667004bc2084012f0843004bc07140a7500718557801c608aa00718207801c60962007182e4801c608ae00718047801c610c2007181b7801c602c600718065801c60b5a0312802dc2abc00b702c1002dc023c05a5004f83408013e08aa004f82078013e0962004f82e48013e0dbe004f85458013e0cde004f82218013e088e004f82258013e092a004f83228013e11ca004f85838013e0582004f82bd80b3a008b00190022c00bc008b06810022c000c008b00790022c01a4008b04530022c0eec008b01190022c045c008b01150022c2944008b09db0022c115c008b03fd0022c124c008b004f0022c011400b706df002dc19bc00b70443002dc111c00b7044b002dc125400b70645002dc01c400b700c1002dc0ed400b703a5002dc1d1c00b705ab002dc1d1400b704bd002dc016c012f0211004bc2484012f00e9004bc03ec012f00970066c2c1c019b0aa1018840306003200c1803480306008a00c1836f803060cde00c1822180306088e00c1822580306092a00c1832280306009e00c181fe80306005e00c183408030600f200c1822980306077600c1808c80306096200c182e48030614a200c184ed8030608b200c18239803060aae00c181cd8030601d200c1807d80306012e00c18583803060af200c180bd81c52012f02cd004bc02b40575) (ReplayFast.packedGroup 3 0x1330038c049400e309db0038c115c00e304c90038c1f7c00e302fb0038c0bb400e302f50038c278c00e301710038c023c00e302fd0038c288c00e302f90038c051400e301fb0038c19fc00e306850038c1d8c0fcd002780178009e0d02002784fb8009e0c4a002782668009e089a002782248009e088a002782208009e087a002780228009e0032002780018009e00f2002780348009e08a6002781dd8009e0232002780898009e08aa002780058009e101a002783218009e0c9e002783ec8009e004e0071836f801c6151600718337801c6088600718223801c608960071824a801c60c8a00718472801c60f4e0071845d801c602d20071806e80b8a004f04530013c0eec004f00790013c0464004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b84ed8016e08ae005b84178016e1372005b83a18016e02ce005b81058016e085a005b816c8016e098e005b81678016e00b600c1833f8030601e600c18342803060ec607e68038c01a400e3002f0038c006400e300270038c013c00e300970038c2abc00e306810038c27dc00e306250038c133400e3044d0038c112400e304450038c011400e3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5b80178016e0032005b80138016e009e005b804b8016e155e005b83408016e13ee005b80998016e024a005b822c8016e0822005b822a8016e081e005b82588016e0b92) (ReplayFast.packedGroup 0 0x5b80388016e00d2))))))
def a14 : List (Nat × Nat) := [(19,0x7102f20c103e81e0052019), (34,0x38817906081f405201d), (39,0x1c407083040fa07801700b0040018), (45,0x7102f20c105801f40f0029), (56,0x7102f20c104e01f40f0029), (75,0x1c407f038018207d03c00b8058020), (102,0x7023579550388179030807c03a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fd002ec080c00bb0045002ec006400bb0207002ec00bc00bb0003002ec01e400bb0069002ec04cc00bb0125002ec049c00bb09db002ec115c00bb0455002ec221c00bb00c1002ec111400bb0449002ec113400bb04cd002ec189400bb08c9002ec0174016301610058c05a4016301670058c19a4016301430058c1ce4016300b1005cc0ac4017302bb005cc05cc017306a5005cc03a4017300b3005cc10ac01730825005cc28ec017301fd005cc07bc0173061d005cc205c017302050344402c6026600b18013802c600d200b1800c802c6008a00b1804b802c6110e00b18060802c6088a00b18224802c6089a00b1802e802c602d200b18334802c6028600b1822b802c607fa00b1839c802c602ce00b180b0802c6040e00b18017802c6099a00b18312802c6119200b18273802c6030e00b18337802c6088600b18223802c6089600b18101802c6000600b1803c802c6024a00b18093802c613b600b1822a802c602e200b18582802c6056600b18074802c6016600b18215802c6104a00b1851d802c603fa00b180f7802c60c3a00b1840b802c6040a0688802ec081c00bb002f002ec01a400bb0019002ec011400bb0097002ec221c00bb00c1002ec111400bb0449002ec113400bb04cd002ec189400bb08c9002ec02c400bb005d005cc2c1c0cd1005d804b8017602c6005d822480176089a005d834b801760d2a005d834980176099a005d800c8017600d2005d8337801760886005d8223801760896005d80138017607fa005d802280176005e005d80018017600f2005d809980176024a005d808c80176024e005d80888017608ae005d822a8017608a6005d80a1801760e72005d805c801760bee005d81748017605ba005d83ec8017602e6005d840c80176147e005d8233801760d4a005d8079801760d16005d84358017601d2005d82f6801760b8e005d8310801760d3a005d83b68017614a6005d81088017600ba00c380eb8030e075a00c382f88030e0bde00c380e58030e038600c380df8030e0eca00c3824b810da01730143005cc1334017304e7005cc05c401730b05005cc0b7c017300b3005cc28ec0173061d005cc02e4018700c302ac402c6055a00b180b880aba012f004f004bc009c012f03fd004bc080c012f0045004bc0064012f002f004bc1a04012f0207004bc000c012f0079004bc01a4012f01db004bc04cc012f0125004bc0464012f0127004bc12c4012f09db004bc1164012f0457004bc114c012f07b3004bc2084012f020b004bc2804012f07dd004bc0304012f0445004bc1124012f044d004bc1334012f0697004bc1ffc012f09b7004bc03a4012f07a7004bc19a4012f005b004bc1ce4012f00b3004bc240c012f042b004bc263c012f0825004bc28f4012f0a39004bc07ec012f068b004bc03b4012f01fd004bc128c012f05ed004bc07bc012f0583004bc07d4012f006d004bc1884012f05ef004bc07b4012f0505004bc17c4012f0189004bc06fc012f0109004bc2a24012f0873004bc284c012f0afd004bc05240559004f80138013e07fa004f80228013e0032004f80178013e0d02004f81038013e0006004f803c8013e00d2004f80ed8013e0232004f80938013e13b6004f82298013e0992004f80278025e0182009782228025e0892009782268025e099a0097834b8025e0c4a009784648025e012e00b183d9802c60f4e00b18105802c60ffe00b18334802c601d200b18059802c6120600b1802d802c6131e00b1851e802c60d1600b18263802c60bda00b18310802c6154600b18084817c2012f002f004bc000c012f0079004bc05a4012f0167004bc19a4012f005b02634013e0872004f800c8013e00d2004f83378013e0886004f82238013e0896004f824a8013e0c8a004f80228013e005e004f80018013e00f2004f80278025e012e00b18443802c601560884804bc0114012f04c9004bc009c012f0203004bc00bc012f0681004bc081c012f0003004bc01e4012f0821004bc20d4012f0715004bc2a7c012f00e9004bc131c012f000b04054013e008a004f82648013e0872004f800c8013e00d2004f83378013e0886004f82238013e0896004f824a8013e0c8a004f80138013e005e004f83408013e0006004f803c8013e0232004f80938013e08a6004f852b8013e009e009780558025e098e009784438025e0c0a0097854f8025e0c2a0097804b802c6041600b18235802c60cd200b1846c802c601ea00b1806b802c614ea00b18074802c6016200cb83108032e0d16041c8055c2064015704530055c0eec015701190055c045c015701130055c002c015706430055c21ac134d009783d98025e1042009783d38025e0416009782358025e104e009780748025e01e60097805581072009f00450027c1324009f00190027c01a4009f066f0027c110c009f04470027c112c009f00270027c0ff4009f002f0027c000c009f00790027c076c009f01330027c0494009f01110027c115c009f01430027c1ce4009f005b0027c131c009f08870027c2b8c009f01c30027c013c012f0071004bc1854012f0827004bc1a94012f00d7004bc185c0c7500718007801c6015e05268027c01e4009f00030027c00bc009f00270027c016c009f00190027c01a4009f066f0027c110c009f00450027c049c009f01110027c240c009f00f300274016e017e00d08027c02cc009f01430027c1324009f0a570027c076c009f04c70027c221c009f06050027c2b8c009f0a3d0027c070c009f00d70027c003c0a4d002780228009e0032002780178009e0d02002780018009e00f2002780348009e03b6002780888009e13ee002783128009e099a002782268009e0892002782228009e004e004f80278016e012e005b80388016e00b600cb83378032e088600cb82238032e089600cb824a8032e0c5e00cb83148032e08d600cb80608032e0fba00cb84438032e0fd600cb821c8032e104200cb85718032e10d600cb84bd8032e038600cb85298295a018304410060c10ec0183046f0060c05c408e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5d8027801761372005d810580176105e005d836f80176004e005d81fe801760406005d8022801760032005d810380176005e005d80018017600f2005d80348017608a6005d81dd801760266005d808f80176024e005d808b8017613b6005d822b801760cd2005d8226801760892005d8222801760882005d802e8025e110e009782c98025e0876009784f18025e08de0097821f8025e08e20097828b8025e1496009782218025e1446009782238025e03f6009782258025e08c6009782dd8025e0ada009783428025e092a009782de8025e013a009782358025e0c66009785198025e0936009783ac800ca00bb04b1002ec116400bb0411002ec115400bb040f002ec013c00bb09b9002ec082c00bb06df002ec009c00bb0019002ec00bc00bb0681002ec000c00bb0079002ec01a400bb0133002ec276c00bb0457002ec002c00bb00d1002ec202c00bb00b7002ec02f400bb00e9002ec038c00bb00e7002ec28cc00bb097f002ec11ac00bb0495002ec17f400bb044b002ec04b400bb0447002ec279400bb0443002ec03d400bb043f002ec02b40bd1004f80138013e008a004f800c8013e005e004f80018013e00f2004f80348013e08a6004f81dd8013e0232004f802780176012e005d802e802c6001600b1802d802c60c9e00b18405802c60fba00b18074802c6018200b18222802c6089200b18226802c60cd200b18352802c602d200b18056802c60dda02e8802ec025c00bb0187002ec009c00bb) (ReplayFast.packedGroup 0 0x1760962005d822c801760822005d822a80176081e))))
def a15 : List (Nat × Nat) := [(19,0x38817906081f40f0029), (39,0x38817906082c40fa029), (45,0x1c40bc81e40c20300148080032011), (46,0x38817906081f40c0029), (56,0x880184092030014808002200c), (85,0x57e0e205e4060029010007c032011), (96,0xc6c5d106082c405c02c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85f0027c1e3c009f045d0027c2abc0e2d004980228012600d20049800c80126005e0049800a8012612ea004985118012603f60049822780126015a004984178012600060049809380126022e0049808a8012608ae0049822980126110e004985768012611060049840c80126097600498021801260ba2004980248013e0872004f804b8013e10d6004f81548013e1206004e804bc115c012f0115004bc12ec012f0117004bc2484012f0819004bc0444012f04f1004bc2bac012f06cd004bc25f40f21004f822b8013e072e004f81e58013e0556004f84828013e155e08588024c00640093044f0024c12c4009304590024c1044009304550024c103c009309b90024c082c0093082f0024c1b7c0093002f0024c000c009300690024c04e4009301170024c1f74009307e70024c280c0093093501944011609620045822c8011608220045822a80116081e004584dc80116105e0045800c80116005e004580018011600f20045808b80116022a0045822b8011608a6004580248011609660045831280116008a004f84438013e15da004f84418013e1032004f84908013e0976004f80218013e0ba2004f80278025e0bd20097821f8025e0886009782238025e0896009783148025e0c5e009784228025e10d6009783ee810e2009f011b0027c0454009f09db0027c115c009f0aef0027c2b14009f001b0027c12f4009f07e70027c14bc009f04390027c0e5410d50045800c8011609660045831280116099a0045822680116089200458222801160882004581058011600060045803c8011603b60045808d801160232004580938011608ae00458229801160876004582378011610a6004580228013e087e004f82218013e088e004f82258013e092a004f84ac8013e0c4e004f850c8013e0d76004f82e38013e108e004f842e822d2009304b10024c1164009304110024c11540093040f0024c26e40093082f0024c00640093002f0024c01e4009300690024c076c0093011b0024c0454009305c90024c013c00930a330024c13340093044d0024c1124009304450024c11040093043d0024c0124012f043b004bc11bc012f0853004bc0114012f043f004bc11c4012f044f004bc110c012f0447004bc112c012f0629004bc25ec012f062f004bc1f64012f00970052c21ac014b096f0052c1194014b07750052c058c014b00a504474025e08ae0097808d8025e00f2009780018025e15de009780178025e0232009780888025e08a6009784a28025e11a2009782348025e014607708024c013c009304b10024c1164009304110024c11540093040f0024c26e40093082f0024c00bc009300030024c045c009301150024c115c009308870024c2bb4009308830024c010c009308190024c0294009301ad0024c169400930049004bc025c0163007f0058c13c40163060901a84029608a600a5808b80296103200a580178029608ae00a58021802960ba200a5800180296124200a5808a80296097600a5800c8029600f200a584ed80296089e00a58058802960fe200a58052802de158a00b783f3810e20163011b0058c045c016304f10058c12f4016306090058c2bbc0163034f0058c06bc06a900a583f88029610d600a5800d80296072a052e804bc114c012f082f004bc220c012f0117004bc2064012f002f004bc115c012f0887004bc010c012f05d1004bc000c012f0921004bc0454012f04bb004bc2bb4012f004f004bc12c4012f0459004bc1044012f0455004bc103c012f09b9004bc082c012f0139004bc06b4012f05a5004bc0124012f007f004bc2224012f031f004bc0a74012f034b004bc24d4012f0609004bc008c0905004f82588013e08b2004f82088013e08aa004f82078013e1372004f84178013e0006004f803c8013e08a6004f81dd8013e0232004f80938013e01d2004f84fc8013e0166004f84818013e0856004f81f78013e004e004f80528013e012e004f80498013a014b06250052c1334014b044d0052c1124014b04450052c1104014b04530052c0464014b02110052c0eec014b01db0052c046c014b04570052c11bc014b08530052c2bbc014b00f10052c171c014b05510052c199c014b000700c54025e00320097803c8025e0232009782298025e0fba0097821c8025e00ba009783f88025e10d6009781d58025e01e2009782e381bf200bb0457002ec00bc00bb0115002ec000c00bb0aed002ec114c00bb0119002ec01e400bb0211002ec02940979004f82588013e08b2004f82088013e08aa004f82078013e1372004f80138013e0c4a004f82668013e089a004f82248013e088a004f82298013e0232004f803c8013e0006004f81088013e0416004f84178013e005e004f808a8013e08ae004f80228013e03ce004f85768013e014a04bc8022c01a4008b043b0022c0284008b007f02384009e0032002782278009e0126002780d6811420033002f000cc000c00330079000cc116400330411000cc11540033040f000cc12c400330681000cc0064004f00450013c009c009f004f002ec20bc00bb09b9002ec082c00bb005d004bc016c012f0887004bc025c016305f70058c11bc016307f30058c1104016304450058c11240163044d0058c1ffc016300b3051e4025e008a009780278025e105e0097803c8025e0006009780178025e004e0097802e8025e00b6009784438025e08760097821f8025e0886009782238025e0896009780998025e09620097822c8025e08220097822a8025e081e009784dc8025e04160097822b8025e07fa0097839c8025e0dbe009781018025e0d02009781038025e00d2009780928025e024e009780568025e0a2e0097804b802c60ffe00b18519802c6089a00b1830b802c6089200b1831d802c6088a00b18231802c614960470804bc20bc012f0887004bc10ec012f04b1004bc1164012f0411004bc1154012f040f004bc26e4012f020b004bc02cc012f0903004bc07ec012f0a23004bc17cc012f0471004bc10f4012f0445004bc1fcc012f0449004bc28f40899) (ReplayFast.packedGroup 3 0x49835a8012609620049822c8012608220049822a80126081e004984dc8012600320049803c8012600b600498259801260c4a00498277801260b9e004983138012612b2004984058012604160049809080126024a004980938012608ae0049850c8012608ba004980598012610ba004985578012614aa0049804f8215a008b04b10022c1164008b04110022c1154008b040f0022c26e4008b020b0022c0064008b002f0022c000c008b00790022c01a4008b01270022c0114009300ad0024c00540093044f0024c25d400930a230024c07ec009300490027c10ec009f043f0027c110c009f04470027c112c009f04950027c25ec009f06450027c02cc009f09030027c22d4009f00e50027c293c009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b0024c12cc009306250024c13340093044d0024c1124009304450024c01a40093043b0024c10fc009304710024c110c009304470024c112c009300490027c06b4009f01b30027c031c009f05a50027c0284009f08570027c083402790049824a801260c8a0049852780126005e004982298012607760049800180126008a00498005801260226) (ReplayFast.packedGroup 1 0x24c12c4009304590024c1044009304550024c103c009309b90024c0064009300790024c000c0093002f0024c01140093))))
def a16 : List (Nat × Nat) := [(12,0x1c40bc83040fa029), (19,0x1dac38817908083040e2029), (34,0x7102f20c10580184052018), (36,0x174438817906082c00c2029), (46,0x5d02aa07102f20c105081a0052018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1730027c1fc4009f06f30027c0eac009f0aef0027c20f4009f06bb0027c171c009f004f0022c011400b3086b002cc0a3400b30293002cc0a9c00b302a3002cc059c1365004f83ad8013e13fa004f80788062a008b04390022c1bec008b044f0022c1724008b07050022c00f4008b04430022c10fc008b043b0022c1fac008b0ad50022c221c1365003d8312800f6099a003d8226800f60892003d8222800f60882003d821e800f6088e003d8225800f60c5e003d83ec800f612de003d806b81192001300190004c000c001300790004c01a4001304530004c0eec0013011b0004c0464001301270004c12c4001305c90004c276c001304590004c115c0013003d0004c10ec0013043f0004c110c001304470004c112c001304950004c1914001300450004c0eac00130aef0004c013c00130009002cc0164012f044f004bc1894012f04cd004bc18a4012f044d004bc1124012f0445004bc11c4012f06ed004bc1bcc012f06bb004bc171c012f08f5004bc18fc012f075b004bc1e5c012f0603004bc1e1c012f0667004bc082c012f086b004bc15e414b50009801e8002608760009821f800260886000982238002608960009824a800260032000980048025e08d60097822781892009f00450027c00f4009f043b0027c10fc009f04430027c111c009f044b0027c1254009f06450027c0064009f002f0027c000c009f00790027c114c009f03bb0027c0464009f01130027c1154009f000b0027c190c009f080b0027c01d4009f05b90027c21ac009f00910027c14c4009f039b0027c013c012f000904484013e0032004f802c8013e0092004f80b481c12008b003d0022c0104008b00190022c01a4008b00450027c0304009f00590027c1114009f044f0027c1124009f06250027c13340899003d8020800f60032003d8017800f60006003d803c800f600d2003d8229800f60776003d808c800f60226003d801e8013e0016004f83218013e0c9e004f84058013e0fba004f821c8013e10d6004f80558013e00ea004f83f08013e0cde004f82218013e088e004f82258013e092a004f83228013e008a004f80b280126149e0049822a80126081e00498258801260b92004983d98012610420049840d801260372004983798012601d2045c8022c0104008b00190022c01a4008b00090022c0d24008b017101b0400f60082003d800c800f60006003d803c800f600d2003d8229800f60776003d808d800f60232003d822b800f60fd6003d8022800f61042003d8024800f60fc2003d801e8013e0fbe004f854f8013e0012004f81be8013e06ee004f82278013e1122004f81b08013e14e6004f80b88013e0692004f81d58013e15de004f835d8013e0cce09888024c0104009300190024c000c009300690024c114c009303bb0024c046400930aa10024c0024009303770024c0d84009301710024c0574009303490024c0dac009303ab03b3400f6008a003d8410800f60fd6003d8020800f60032003d8017800f60006003d803c800f600d2003d8229800f60776003d80ed800f60242003d808f800f60236003d808c800f6022e003d808a800f608aa003d8207800f60962003d82e4800f614a2003d84ed800f608ae003d840c800f61242003d8021800f612f2003d8011800f6097a003d801e801261172004984dd801260c16004980248013e0a5e004f81ca8013e10d6004f821c8013e0fba004f81d38013e0752004f84fe8013e1402004f804a8013e026a04328024c006c0093002b0024c19bc0093064f0024c110c009307dd0024c111c009304390024c112c0093086b0024c0f0c009303c70024c18a4009306330024c18940093081b0227400f6022e003d8017800f60006003d8490800f608ae003d808a800f612f2003d822a800f6081e003d803c800f60fd6003d8022800f61032003d8011800f6097a003d83d9800f60416003d8410800f60082003d8034800f608a6003d81dd800f603b6003d808d800f60232003d809c800f614a2003d84ed800f6072e003d80e5800f6007a00498435801260872004983ee80126074a0049834a801260c9e004984f68012613fa0049850080126089a004980df801260cde0049849a801260b5200498283801260886004980e480126088e0049822f801260b5a00498239801260896004980c78012607a206328011c010c004701110011c045c004701150011c0044004707470011c008c009305390024c0724009305410024c06fc009301cb0283401160fd600458020801160032004580178011600060045803c8011600d20045808d80116022e0045808a8011608ae004584438011615da004584418011602d600458490801160012004584488011606c20045825e8011602e20045857780d22008300190020c00bc008300030020c0484008301170020c0454008309db0020c115c008304530020c1b7c0083082f0020c0114008300090020c0df40083044f0020c224400830a730020c18940083046b0020c12540083044b0020c111c008304430020c10fc0083043b0020c0124008300410027c221c009f0aed0027c220c009f005d0027c0394009f00e10027c2064009f09210027c010c009f04f10027c17ec009f04bd0027c1504009f07470027c1754009f003d0027c0e8c0bf90049800c801260dbe004980228012600120049819380126089e004983128012608d60049824a801260896004982238012608860049821f801260876004983ee8012608720049841780126005e004980018012600f2004982298012607760049808c8012602260049808a8012608aa00498207801260962004982e48012608ae004980e6801260016004984068012601560049818b80126110a0049826c8012611e2004984468256a008b082f0022c00bc008b00030022c01e4008b04530022c0eec008b01190022c044c008b01150022c115c008b04550022c0114009301cd0024c002c0093080d0024c193c009300490027c1f74009f04390027c02ac009f08850027c0744009f08f10027c223412b5) (ReplayFast.packedGroup 3 0x44d0000c1124000304450000c0024000300410000c00bc000300030000c01e4000300690000c046c000301110000c0454000304570000c1154000301bf0000c0004000f000f0003c001c009f06670027c2bbc009f066f0027c0304009f04430027c111c009f044b0027c013c00b30747002cc033400b301c9010c4013e089e004f83128013e099a004f82268013e0892004f82228013e0182004f83f58013e0cde004f82218013e110e004f83ef8013e1042004f806b8013e1546004f83798013e0c9a004f85298274a000f00030003c003c000f00010003c001c009f00190027c113c009f00410027c01e4009f00690027c046c009f01190027c276c009f04570027c114c009f06f70027c05c4009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7822a8001e0cde000780608001e0886000783f58001e088e0007822f8001e0896000780668001e0fc2000784418001e029e000780ae8001e10420007819e8001e06ca000783fe8001e0daa000780088001e002e0007800e8001e038a0007825e8001e08c60007827c8001e037a0007833181f4a000300190000c113c000306250000c13340003) (ReplayFast.packedGroup 1 0x7800c8001e089e000783128001e099a000782268001e0892000782228001e0012000780208001e005e000780018001e00f2000780348001e0222000782588001e08b2))))
def a17 : List (Nat × Nat) := [(0,0x39f87102f20fc06080a4030009), (3,0x155038817907e030409002c0148074030008), (4,0x1c40bc83040c0029), (17,0xbc82e014009901f00ec06002000f807402200b), (30,0xed465d2bf871013a04c0240100038018), (32,0x1c40bc8304160029), (34,0x5550e203f018207c0260120038018), (36,0x39f87101c20c105001f00d2029)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158017800560012001580038005600b600158000800560016001584058005603ee001580688005603d2001582c88005608b6001583128005608a6001581dd80056023200158327800560226001583218005600820015803480056022a001584ed80056002e001583ee800560cde0015821c800560886001580558005610d600158223800560896001584a58005612f60015844282082002304530008c0eec002300790008c0464002300030008c001c0023000b0008c193c002301130008c00bc002306430008c11540023080d0008c0734002300090008c0444002300b30008c1b54002305270008c0e3c00230011000ac225c002b07dd000ac24f4002b0439000ac01ac002b086b04b54004602220011800180046005e001180048004600f2001180038004600160011836a8004601660011829380046071e001184058004601c2001182298004607760011808c800460c060011802d800460002001180fb8004601a2001180f4800460b220011822d800460c4a0011826680046089a0011822480046088a001183278004602260011822a80046101a001180208004600d2001180ed8004602360011822b800460182001180828004600ea0011835d800460eba018a8003c0004000f00090003c07c4000f00410003c000c000f00790003c01a4000f01270003c1164000f04110003c12c4000f05c90003c1154000f001d0003c05cc000f007f0003c001c002300a10008c1114002304490008c1134002304cd0008c1a94002306250008c02cc002300930008c009c002309f30008c1144002309f70008c1ecc002301a50008c26fc002309030008c1f1c002301fb0008c07f4002305090008c13cc0023050b0008c165c002308710008c1054002301a30008c057c0915000780008001e003a0007803f8001e0082000780b98001e005e0007800a8001e000e0011818f8013a000f00010003c0074000f01370003c1fac000f00070008c110c002304470008c112c002300090008c00bc002300030008c01e4002304530008c0eec002301190008c0444002300930008c0164002306250008c1334002301dd0008c1134002300cd0008c1f840023015d0008c117c002300710008c03ac002305c30008c00440369005980008016601260059800480166004e005984f98016613ee005983d98016603ce0059807480172009f07dd0027c10e4009f00010027c0074009f01370027c1fac009f007f0027c0104009f01730027c001c009f04430027c111c009f044b0027c1254009f06450027c00bc009f00150027c0024009f00030027c01e4009f01250027c0464009f01150027c1154009f040f0027c12c4009f05c90027c1164009f04530027c209c009f097d0027c0a74009f034b0027c21ac009f00cd0027c1f84009f08830027c1654009f014f0027c0574009f07c50027c082c009f0aa50027c0d04009f07150027c1d5c009f014b0027c1884009f0ac30027c187c009f013b024440076005e001d800080076002a001d80208007615f2001d80ed800760a2a001d80ff80076153a00d28003c0004000f00410003c01a4000f05e50003c01fc0cdd0001802080006005e000180018000600f2000180348000608a6000181dd8000602360001808c8000613b60001822b80006000e0001824a80006141e0001822580006088e0001822180006087e00018337800060876000181d58000615de0001800b800060002001d800c800760fba001d821c8007610d6001d8333800761162001d82a88007600da001d803580076097a001d82da8007614c6001d803b8007607d607b4800cc0f7c003303e3000cc0f9c0f69001782298005e07760017808c8005e00160017803a8005e0c9e001784358005e0fba04388003c0064000f044f0003c1894000f04cd0003c1134000f04490003c1114000f00090003c0104000f002f0003c000c000f00790003c01a4000f04530003c0eec000f01190003c04e4000f01130003c0454000f09db0003c115c000f06450003c293c000f00010003c002c000f06430003c016c000f06b50003c193c000f080b0003c1174000f0aaf0003c1c5c000f009f0003c001c002f066f000bc0304002f0443000bc1f74002f0447000bc10e4002f044b000bc02ac002f086b000bc252c002f0627000bc1984002f0885000bc1ecc002f020b000bc2864002f00a903574001e0032000783228001e149e0007803c8001e0006000780178001e0012000780008001e00b60007822e8001e155e0007838b8001e089e000780208001e00d20007803a8001e041a0007837b8001e02e6097c8000c00640003044f0000c1894000304cd0000c1134000304490000c1114000300090000c01040003002f0000c000c000300790000c01a4000301db0000c0444000300010003c001c002f001d000bc005c0181001d80f880076110e001d8007800761042001d80e1800760de6001d80598149a002f0453000bc0464002f0079000bc16e4002f006d000bc0eac002f0019000bc113c002f0625000bc1334002f044d000bc1124002f0445000bc0104002f03bb000bc076c002f011b000bc115c002f043b000bc19ec002f043f000bc05cc002f0443000bc1bcc002f0447000bc1aec002f0603000bc18fc0895000f822c8003e0822000f822a8003e0fd6000f84438003e0fbe000f83fd8003e0812000f85718003e1196000f85708003e1096000f8543820d2000f00010003c0064000f044f0003c1894000f04cd0003c1134000f04490003c1114000f00090003c0104000f002f0003c000c000f00790003c01a4000f01190003c0444000f04530003c003c000f0007000bc02bc002f0071000bc2684002f053b000bc0044002f0017000ec0304003b04f1000ec12f4003b0883000ec0844003b0821000ec03ac0de5000f837b8003e02e2000f80b98003e0fe2000f83798003e016609a08003c00bc000f00030003c01e4000f011b0003c0464000f01150003c115c000f04530003c001c001f0aef0007c22c4001f07750007c01ac0979) (ReplayFast.packedGroup 3 0x5130003c0764000f01d70003c1e74000f002b02a94000e099a000382268000e0892000382228000e08820003821e8000e0fb2000383148000e02220003808b8000e02260003808a8000e08aa000382078000e0962000382e48000e08ae000382298000e0e9e000382ec8000e097a000384778000e10b6000384358000e0872000382338000e09b207d48000c01a4000300790000c000c0003002f0000c0104000300090000c0004000f00070005c002c002300d10008c016c0023080b0008c07a4002301f70008c16440023045b0008c1894002304cd0008c1134002304490008c111400230011000ac0054002f043b000bc0304002f0471000bc077c002f0173009e4005600220015803c800560006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4470003c112c000f00010003c0474000f011b0003c1154000f040f0003c276c000f04570003c114c000f06250003c18bc000f097b0003c1334000f044d0003c1124000f04450003c1104000f046d0003c271c000f01790003c11c4000f08c70003c01cc000f05b50003c1394000f00030003c06fc000f000d0003c117c000f019d0003c2574000f) (ReplayFast.packedGroup 0 0x3c10ec000f043f0003c110c000f))))
def a18 : List (Nat × Nat) := [(0,0xe205e4182029), (1,0x3811abc38817906082c00c202f0168088040019008802000c004), (3,0x3b5174438817906081c00c20300168080032011), (7,0xba01c407e03801820b10540230038018), (12,0xe7c023)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8207800360962000d82e48003608b2000d800880036089a000d822480036088a000d822080036001a001780ea8005e15be001780338005e0f66001784108005e139a001781058005e104e001782358005e0c4e0017840d8005e0f4e0017853a8005e00ca0017838a8005e08c2093e8006c0044001b044d0006c1124001b04450006c1104001b043d0006c0004001b00090006c231c001b043b0006c10fc001b04430006c111c001b044b0006c1254001b011d0006c046c001b04550006c103c001b04b10006c1724001b09db0006c115c001b04530006c0034002f0013000bc05e4002f09cd000bc25ec002f0827000bc01cc002f046b000bc189c002f05b5000bc1394002f0a75000bc1184002f0649000bc1f64002f0017000ec206c003b07a704644005e118e0017808b8005e02ca001780b48005e002a0017846e8005e08ce001781708005e0c6a09a4800ac0004002b0115000ac115c002b08e9000ac23c4002b09df025e4004e0dbe00138519811aa001b00110006c1134001b04490006c1114001b04410006c0004001b00090006c10ec001b043f0006c110c001b04470006c112c001b04950006c1914001b01cd0006c04cc001b01250006c044c001b04590006c1044001b04550006c103c001b04b10006c115c001b04530006c07c4001b00030006c2734001b046f0006c28dc001b082f0006c26e4001b0a330006c22dc001b040d0006c1bcc001b020b0006c25ec001b0aa70006c2a94001b0aaf0006c02fc001b03fd0006c18ec001b07390006c118c001b05d90006c2304001b01bf0006c0034002709d10009c060c0027016f0009c208c0027059b0009c117c0027091f0009c268c14f100118266800460d4a001180bc828ca0013043b0004c001c0013046d0004c271c001304710004c1114001304490004c1134001304cd0004c1a940013017905194001e0882000782f98001e088a000782248001e089a000782668001e0d4a000780b9828ca000700010001c04740007011b0001c276c000704570001c114c000708c70001c01cc000705b50001c1394000700030003c001c001306dd0004c209c001308210004c05e40013046d0004c1104001304450004c11240013044d0004c1a4c001307cb0004c0024002300110009c1b44002700250009c1d4400270013000ac01bc002b053d000ac0ecc002b04ff000ac0fbc0d3d00118000800460bea001183ec8004602260011808a8004613b60011822b8004608a60011825e8004610d60011821c800460dfe001180b08004608ce001184778004607360011800d800460a56001182c280046018a04828004c045c001301130004c114c001300290004c18040013072d0004c204c001300d5030e4001e0006000782298001e118e0007808e8001e08ae000780398001e09ca0007808d8001e13b6000782da8001e000e0009821d80026087e0009822180026088e0009822580026077a000980008002602220009808b8002602260009808a8002608b200098266800260c520009831380026089a0009822480026088a000982208002608da000980bc800260012001183a7800460bb20011825e8004611de0011842d8004611ba001184ef8004602c2001183d980046131a00118552800460c620011805f80046039205348004c29d4001301790004c11840013044d0004c114c001308c70004c0474001304570004c01cc001304e50004c111c0013044b0004c1254001303bd0004c046c001304590004c1044001304550004c103c00130a510004c276c001301bf0004c00340013045f0004c0024002301c30008c00ac0023001b0008c007c002300130008c14fc0023053d0008c118c002306770008c07640023006f0008c23740023000b0008c133c002306c90008c1cac002305550008c113c002301fb0008c0fb4002301930008c11cc002301c90008c14640023051d0008c061c0023018502794002e13b6000b822a8002e03f2000b81f78002e155a000b80eb82052001301790004c115c001300730004c112c001304950004c046c001304550004c103c001309db0004c114c001305530004c075c001303b30004c0024001701d90005c01bc00170aad0005c07e4099d0009822b8002600e60009808d8002613b6000982a9800260766000981da8002609fe0009822980026118e0009808e8002609ca000982da8002608960009824a800260c8a0009800080026023e0009808a8002608b20009836880026135e00098315800260f3a0009825e8002603fa000981f7800260d5a0009823480026038a000980148002613be00098267800260e2a000980cb800260d22000982cb80026039600098227800261336000982be82372000704530001c231c0007011d0001c115c000700730001c13940007011b0001c276c000705b50001c001c0007043b0001c10fc000704430001c111c0007044b0001c1254000706450001c0004000701130001c1164000704110001c11540007040f0001c12c4000709b90001c28cc0007093b0001c082c00070aa50001c1334000706290001c189c000700bf0001c113400070a750001c1124000704610001c1114000706490001c1104000700030004c11b4001301bf0004c00340013045f0004c0024001701990005c066c00170a690005c07e40017000b0008c154c002301d70008c0ed4002303b30008c13dc0023073d0008c133c002301d90008c05f40023074d0008c1b44002309af0008c18ac002307150008c12f4002301fd0008c11a4002301a70008c237c0023019702874002e08a6000b84638002e023a000b822b8002e00e6000b82728002e0236000b84ed8002e0b6a000b81de8002e0242000b80928002e0226000b822a8002e0062000b80158002e0036000b800f8002e0026000b82ac8002e0a7e000b823d8002e13de000b80488002e0db2000b84018002e0e5605628004c06fc001304570004c01cc001308c70004c04740013011b0004c276c0013095d0004c144c001301d90004c075c0013079d0004c00ac0aa5) (ReplayFast.packedGroup 3 0x175000ac00d4002b0043000ac26ec002b0261000ac167c1125000d80bb8003602f2000d8129800360bea000d8122800360426000d811d80036045e000d83ec80036129e06b08001c0004000700090001c231c0007011d0001c046c000701170001c276c000704570001c114c0007000d0001c17d40007046d0001c1104000704450001c11240007044d0001c1334000706950001c1a9400070a330001c1f64000708210001c05dc000701d50001c177c00070003000ac01cc002b0669000ac16d4002b04e5000ac1ba4002b0169000ac0054002f0467000bc1c0c002f002904d240036038e000d8000800360012000d821d80036087e000d822180036088e000d822580036092a000d83228003608aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x158410800561036001583d380056041600158413800560d4a00158379800560e2a0015831380056089a0015853a8005608920015823080056088a0015849f80056088209cc8006c231c001b01e10006c0004001b01170006c0454001b04570006c114c001b01d50006c2834001b01650006c05a4001b000d000ac095c002b0235000ac0904002b) (ReplayFast.packedGroup 1 0xd8001800360002000d8004800360876000d821f800360886000d8223800360896000d824a800360c8a000d822a80036081e000d8258800360b92000d8006800560f66))))
def a19 : List (Nat × Nat) := [(1,0x2e887102f20c103800c0032011), (3,0x5fb0e203040e002e), (4,0xba21c406081c005c028), (5,0xe204b01920b8054829811006f03580b4054011), (6,0x5d10e205e41c20c105881c0060019), (8,0x6b10e20304152070), (9,0xdda1c406082c00e0060)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd80e6800360002000d808d800360226000d808a800360b92000d822b8003608a6000d83fa8003615d2000d855c8003610aa000d84c280036104e000d81968003603c6000d8416800360bce000d814d80036063a000d821f800360fba000d8221800360872000d82238003610d6000d822580036002e000d854d8003611de000d83bc800360eea000d83548225a000704530001c0ef4000700010001c047c000701170001c044c000704590001c1044000704550001c103c000704b10001c10ec0007043f0001c110c000704470001c112c000704950001c0024000701e10001c000c001b01e30006c2914001b00890006c2154001b0adf0006c26e4001b0a330006c004c001b04cd0006c18a4001b044d0006c1124001b04450006c1104001b043d0006c0034002b072d000ac216c002b0783000ac005c002b05cf000ac1e24002b039d000ac253c002b0083000ac224c002b07d9000ac24bc002b01b7012740036099a000d8226800360892000d8222800360882000d821e800360c52000d82588003608b2000d82088003608aa000d82078003603c6000d84dc8003615be000d842a80036105e000d8522800360bfe000d822980036077a000d8099800360226000d808a800360b92000d85288003613b6000d822b800360e1e000d84e7800361286000d8477800360ef2000d8354800360b0a000d82ec80036006e000d82e7800361246000d806280036013a000d8295800360d12000d804080036070e000d823980036097a000d820080036129e000d8259800360c5e07d88001c0004000700090001c231c0007043b0001c10fc000704430001c111c0007044b0001c12540007011d0001c0494000701130001c0454000704590001c1044000704550001c103c000704b10001c1724000709db0001c115c000704530001c000c001b000d000ac20bc002b0855000ac2b7c002b09b9000ac28cc002b0013000ac082c002b04cd000ac1134002b0449000ac1114002b0441000ac10f4002b0015000ec1c3c003b09cf000ec250c003b08ef000ec1de4003b0585000ec1764003b01cb000ec0244003b003f000ec173c003b0923000ec0314003b01cf000ec0264003b055b000ec14fc003b01ef000ec07141011001580068005614660015826680056089a0015822480056088a0015822080056087a0015821d80056087e0015822180056088e00158225800560c52001582588005608b2001582088005608aa001582078005613720015810580056092a001580098005615be0015842a80056000600158000800560012001580f08005602720015808b800560226001582e48005608a6001583968005610b6001583c180056002e001582e7800560f12001581ce80056129e001582e9800561126001583ec800560e8602508006c000c001b00010006c0024001b01170006c044c001b04530006c0034002b0015000ec0754003b0a0d000ec0074004b01770012c05e4004b02530012c17d4004b046d0012c0914004b02130012c0954004b07d90012c1104004b094f0012c1114004b04490012c1134004b001f0012c273c004b072d0012c216c004b061d0012c13bc004b05850012c0354004b03890012c135c1025001f82298007e077a001f808d8007e0226001f808a8007e08ae001f84778007e0736001f83ba8007e0d52001f82c28007e097a001f830e8007e017607aa800ec0054003b0a0d000ec0754003b000d000ec000c003b0001000ec0024003b043b000ec10fc003b0443000ec111c003b044b000ec046c003b0113000ec0454003b0457000ec114c003b0827000ec1a94003b0257000ec0874003b024d000ec09fc003b044d000ec05d4003b0449000ec0984003b0445000ec1104003b043d000ec1f64003b094f000ec005c003b09cf000ec23bc003b0779000ec1dd4003b06a9000ec00dc09790017808b8005e0226001782298005e1486001783968005e10b60017805a8173a002b000d000ac000c002b0001000ac0024002b043b000ac10fc002b0443000ac111c002b044b000ac1254002b0645000ac0734002b05c9000ac1154002b0453000ac1ecc002b0821000ac25ec002b0827000ac1a94002b046b000ac18a4002b0627000ac1134002b0a75000ac1124002b0461000ac1114002b0649000ac1104002b043d000ac11b4002b09cd000ac1f64002b0985000ac253c002b0015000bc113c002f04b3000bc1f14002f00bf000bc1c54002f0017000ec22b4003b0a4301204005e0272001783d98005e04160017822b8005e118e001782298005e0216001782758005e00e6001782268005e0892001782228005e08820017821e8005e08960017824a8005e077a0017808e8005e0226001782588005e14a2001784ed8005e08b20017822a8005e002e001d829f800760a7a001d8048800760d5a001d83bc800760766001d81ff800760e22001d823980076131a001d80e4818c2002f0139000bc115c002f08c7000bc13ac002f044d000bc1124002f0445000bc1104002f043d000bc112c002f0453000bc0ef4002f011f000bc0474002f0113000bc2944002f0459000bc1154002f01c5000bc005c003b0779000ec0254003b0711000ec0214003b015b000ec1534003b01ef041f4005e118e001782258005e07020017822b8005e08aa001782298005e0396001780488005e00720017827d8005e0c56001782e68005e14da0468800ac0004002b0009000ac115c002b0073000ac2084002b06a5000ac1134002b0449000ac1114002b0441000ac11b4002b0985000ac10ec002b043f000ac110c002b0447000ac112c002b0827000ac189c002b0a75000ac1184002b097b000ac1ecc002b020b000ac000c002b08c7000ac1254002b0381000ac114c002b03bd000ac04cc002b011f000ac0474002b011b000ac12c4002b093f000ac1dcc002b072b000ac0a24002b09f7000ac133c002b03fd000ac01bc002b0691000ac1a0c002b0739000ac1e74002b01cb000ac00d4002b05cd000ac0714002b0241000ac29bc09f5) (ReplayFast.packedGroup 3 0xaa503d940076099a001d8226800760892001d8222800760882001d846380076001a001d800180076135a001d800080076023a001d808d800760226001d84ed8007608a6001d824a800760c52001d8313800760bb2001d853a80076002a001d832d8007610d6001d821c800760fba001d81d2800760752001d8424800760c92001d80158007608c2001d8582800760aa6001d80bc81772002b08c7000ac000c002b07e1000ac0034002b09ad000ac114c002b03bd000ac0474002b0113000ac0454002b0459000ac115c002b0455000ac1b44002b08f1000ac0244002b07df000ac2214002b0a17000ac1ecc002b0821000ac18c4002b097b000ac0724002b0aa5000ac02fc0a65000d800180036135a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27808d8009e08b2002782088009e0962002784ed8009e074a002784248009e13fa002782a98009e038a002783ef8009e110a0027850b8009e0386002780ad8009e0c720adc8012c0034004b00030012c26b4004b04530012c0ef4004b01130012c0454004b09db0012c0e64004b0a0f0012c192c004b09ff0012c25f4004b00bf0012c2214004b) (ReplayFast.packedGroup 0 0x9e08ae002780398009e118e002783f08009e023a))))
def a20 : List (Nat × Nat) := [(1,0xba21c40bc83040e0019), (6,0x7102f20c10380184032010), (10,0x1abc38817906081c00c2030017807803200b), (11,0xe046af2aa07102f2061017808003e019), (14,0x70235787102f20c105881c00c205a01800bc03c019), (15,0xd625540e205e40c2030016808003a019), (18,0x38817907803040e00610168078032013), (19,0xba01c40bc830406002f016808c03c011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1130002c07c4000b09ad0002c0034000b0005000ec074c003b0035000ec1acc003b001d0012c0094005b002d001bc110c006f0447001bc112c006f0031001bc0054006f0987001bc1f74006f01d1001bc10e4006f002f001bc21ac09e10015808b8005610b6001580898005608a6001583968005603e200158092800560dba001584fa800560b9e0015830680056002a0037805a81572006308190018c114c006303bd0018c045c006301130018c192c006306290018c1f04006300bf0018c1894006300d904fb400be022e002f842d800be0226002f8229800be0e5a002f801a800be1032002f80e9800be135a002f822b800be128e002f83dc800be0f12002f806c800be0dba002f8312800be13ee002f83ee800be017e002f821c800be10d6089c8016c114c005b03bd0016c044c005b00350016c1acc005b08190016c0004005b011d0016c045c005b04570016c10fc005b05e70016c2adc005b09c70016c22dc005b05e50016c19cc005b00890016c00a4005b09fb0016c1394005b07dd0016c10e413490025822980096077a002580068009602260025800180096135a0025800280096006a00258359800961032002580e38009600020025808e80096022e0025822b80096004a002d8225800b6088e002d8221800b6087e002d82f3800b6156e002d84e3800b603be002d8449800b60bca002d8339800b60112002d84fd800b609ca002d83ee800b6087209a48012c1a94004b044d0012c1124004b04450012c1104004b08270012c114c004b03bd0012c0034004b01130012c000c004b09ad0012c0014004b00350012c1acc004b01170012c216c004b072d0012c071c004b00010012c18a4004b05d90012c1e24004b09090012c224c004b086b0012c271c004b0731021c40076022e001d80028007610b6001d80898007608a6001d839680076001a001d800180076135a001d80f880076024a001d83d9800761042001d810580076104e001d800e80096088600258223800960896002583068009614560025800a81572003b082f000ec078c003b0821000ec114c003b03bd000ec0034003b0113000ec000c003b09ad000ec0014003b0035000ec1acc003b0819000ec071c003b0001000ec0474003b0117000ec115c003b043f000ec179c003b09c7000ec05d4003b0893000ec1794003b0673000ec12fc003b09a5000ec2124003b07dd021c40056022e0015842d80056022600158229800560e5a001582ec80056005a07888002c0034000b00030002c26b4000b01f10002c0494000b01150002c1164000b04110002c1154000b040f0002c12c4000b04d30002c115c000b07e10002c0014002b01eb000ac23bc002b07df000ac2214002b0a17000ac295c002b015b000ac1ecc002b0821000ac18e4002b07b7000ac2a9c002b020b000ac29ac002b0ab1000ac0554002b0957000ac106c002b01ef000ac104c002b017f000ac101c002b0869000ac226c002b08a9000ac07b4002b01a9000ac1eec002b00a301b940016001a000580e3800160006000580028005603c600158522800560112001584178005603be0015844280056003a0015822580056088e0015822180056087e001582f280056138e08be8002c000c000b07e10002c0034000b09ad0002c0004000b01110002c044c000b04b10002c1724000b04590002c114c000b00150002c00bc000b001b0002c1f7c000b08850002c285c000b083b0002c0544000b08210002c18e4000b07b70002c18c4000b04470002c209c000b00250002c0c8c000b0ab10002c0724000b044b0002c1764000b07dd0002c0d64000b05810002c0014006304390018c028c0063062d0018c21ac0979001b808d8006e0226001b808a8006e13b6001b822c8006e08ae001b82298006e0736001b84788006e13fe001b800d800c60b02003181cc800c60132003184628154a005f00070017c000c005f00010017c2adc005f09d70017c110c005f04470017c112c005f002b0017c1134005f04490017c1114005f04710017c0544005f09cb0017c00740fbd002b8003800ae0d4a002b8008800ae015a05dc800ec114c003b0003000ec26b4003b0113000ec0e6c003b0585000ec0034003b0125000ec0454003b0459000ec1044003b0455000ec103c003b04b1000ec276c003b09b9000ec28cc003b020b000ec1764003b05cf000ec0314003b074b000ec00c40a5500158006800560006001584d6800560002001580928005602260015808a8005608b2001582088005608aa00158207800560962001584ed8005608ae0015822980056002a001d8417800761372001d851980076110a001d8105800760736001d847880076005e001d82c280076156e001d821f800760886001d8223800760896001d82ec800760b9e001d8062800760e96001d8018814aa002b000d000ac000c002b09ad000ac114c002b03bd000ac0004002b0113000ac00ac002b0015000ec0074006f04e7001bc1b74006f0827001bc2c14006f07dd001bc2084006f0179001bc10e4006f0885001bc0e6c006f0585001bc00bc006f05dd001bc0a5c006f0441001bc21ac006f0445001bc196c006f0449001bc1ad4006f061d0226400be0226002f8229800be0736002f82c0800be0236002f808a800be13b6002f822b800be00e6002f84ff800be0036002f81cc800be118a05528015c231c005700030015c1f840057000d0015c26b4005700010015c04740057011b0015c0444005701150015c11540057040f0015c12c4005709db0015c1164005704570015c114c0057044b0015c111c005704430015c10fc005705e70015c2adc005701790015c01cc005705b50015c1394005700250015c009c005707dd0015c10e40057086b0015c18d4005704bd0015c201c0057079d0015c1f0c0057053d0015c0704005708f10015c1d44005705e30015c07640057006f0015c17ac0057086f0015c1f7c005708850015c0ecc0057086d0015c002c005706390015c1edc00570a570015c17e4005706b90015c2ac41229) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8ff0006c1acc001b000d0012c0074004b00250016c21ac005b04390016c1f74005b03e90016c1a54005b09fb0016c1924005b0a750016c1134005b04610016c1124005b044504b34009610320025800080096022e00258314800960f7200258413800960052002583768009602f20298800ec0ef4003b0035000ec044c003b06b3000ec074c003b01cd000ec0444003b0117000ec196c003b09eb000ec13c4003b095b000ec2764003b0539000ec073c003b01c9000ec070c0b95000d80098003603c6000d840c800360002000d808e80036022e000d82298003608d6000d84138003602e6000d80bc800360fda000d8197800360f4a000d8272812f2000b00030002c114c000b03bd0002c0734000b) (ReplayFast.packedGroup 2 0xd8002800360006000d80008003608aa000d8207800360962000d82e480036001a002583fa8009615d20025850680096130a002584bd8009606660025840d800960f4e08c88006c0014001b04950006c004c001b01e30006c114c001b00350006c2064001b00030006c0ef4001b00010006c0474001b01170006c044c001b04590006c1044001b))))
def a21 : List (Nat × Nat) := [(2,0x38817906081c00c2019), (6,0x35787102f20c1038008003e019), (10,0xd5e1c40bc83040c2023010007c032011), (13,0x5d00e205e406002d0100074032011), (14,0x5d02aa05e41c20bc01f00dc06002000f806402200a), (21,0x1ac43880c103800b8058028), (23,0x357974038817906082840c201f00e006402200e), (24,0x6af0e205e4182061010007c032013)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2584d5800960b020025832d800960ede00258081800961266002584fb80096008e08fc8006c1f7c001b08850006c285c001b0a570006c1ecc001b09930464400160fea000580f1800160006000580ff8001600020005828a800160656000580a880016003602e68001c0004000700030002c0014001b000d0012c1f84004b00250014c00a4006b0443001ac111c006b044b001ac1254006b0013001ac078c006b002d001ac2084006b0ae9001ac1ba4006b0177001ac05e4006b0885001ac1fd4006b001b0195400b6092a002d822a800b6081e002d8258800b60b92002d8413800b612f6002d8235800b613e2002d845d82322005300250014c000c0053000d0014c1f84005300050014c00040053011d0014c046c005304b10014c276c005304590014c115c0053043f0014c179c00530ab70014c222c005309c70014c077c005307f50014c1794005306730014c231c005300890014c16d40053001b0014c1f7c005308850014c285c00530a850014c295c005308210014c18e4005307b70014c236c005303790014c2ac4005306350014c233c06e10025800180096001a002583f080096000a002580e68009600020025808e800960236002582588009613b60025822c8009608ae0025822a8009603aa0025856f800961042002580f180096004a0029824a800a6089600298223800a608860029821f800a60bce0029855b800a61116002984e3800a602ea002983fa800a60bca00298339800a600c2002983e7800a6019200298463800a60b6a0029850b800a614ae0029846d800a60c72002983db800a606f20029831a800a615620029846780dc2004b01d50012c2084004b08270012c1ecc004b020b0012c000c004b000d0012c1f84004b00050012c114c004b03bd0012c0734004b00010012c04cc004b01210012c1164004b04110012c1154004b040f0012c12c4004b05c90012c2944004b09db0012c115c004b06450012c11ac004b081b0012c1e9c004b06c30012c2a14004b06f30012c1c54004b08e10012c1f3c004b07df0012c0ff4004b009f0012c1cfc004b05a30012c04a4004b07f50012c0e6c004b004d0012c2ae4004b09850012c11cc004b04330012c01f40659000d8002800360006000d80e6800360002000d822a80036081e000d8258800360b92000d822c8003603a6000d80068009603aa0025856f800961156002583d9800961042002580f18009615720025856380096130a0025810580096065a002582f380096066200258199800960dde0025821f800961036002583d38009608860025819a80096066e0025822380096127e0025824a8112a001b04530006c00d4001b08190006c000c001b03bd0006c0004001b011d0006c045c001b01130006c115c001b000d0012c112c004b04470012c110c004b043f0012c179c004b0ab70012c271c004b09850012c077c004b05e50012c1fd4004b06730012c0224004b00290012c27ec004b06b30012c1394004b07dd0012c10e41349) (ReplayFast.packedGroup 4 0x8190012c0734004b04530012c2664004b01170012c044c004b04590012c1044004b04550012c103c004b04b10012c115c004b082f0012c2154004b09b90012c247c004b07f50012c2a94004b01d10012c27ac004b089d0012c012c11f900058000800160bce0005821f800160886000582238001608960005824a8001608d600058312800160fda0005822980016077a0005808980016022a0005822c8001608220005822a80016081e000582588001608ae000580e980016000a002584178009610aa002584dc80096110a002583fa80096154a002581cd8009611e2002582c0800960cb600258499800960a6a00258023823f2000b01d30002c0004000b05e70002c10fc000b04430002c111c000b044b0002c2364000b0a750002c1fb4000b04950002c11ac000b031b0002c000c000b04530002c0ef4000b01cd0002c0474000b011b0002c044c000b01150002c115c000b01e30002c0014004b01c70012c2ae4004b0ac70012c2a3c004b0a9b0012c0cac004b032f0012c1aa4004b07750012c231c004b04990012c225c004b04bd0012c2354004b038d04ad4001603c6000580e9800160002000582f380016087e0005822180016088e0005822580016092a00058235800160c4a000583f68001600060005822980016077a000580e680016023a0005808980016022a0005822c8001608ae0005822a800160fea000580028009602e20025819780096118e002580068009603a2002581cd8009611e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x258222800960c52002583ee80096088200258238800960872002582ee8009609320025847580096120e00258435800960c7e0025852080096076206ba8002c0004000b05e70002c10fc000b04430002c111c000b044b0002c1254000b00030002c0c6c000b046b0002c1fb4000b07dd0002c1894000b04390002c0014004b03010012c0094006b01e3001ac00a4006b06e1001ac2b1c006b020b001ac1b2c065d0029840c800a6039a00298229800a613320029824a800a608d600298312800a6077a0029808b800a602260029822b800a60fea0029847f800a61212002984f5800a60d66002984f3800a613b200298025800a609e2002981cf800a611fa002982a4800a60c660029806d827da004b) (ReplayFast.packedGroup 1 0x96141a0025855c80096158e00258573800961036002583d380096089a0025846480096089200258312800960c5e))))
def a22 : List (Nat × Nat) := [(1,0x1c40bc83040e0019), (2,0x5d00e205e41c00c10540180040019), (6,0x3b597403880c1056808003c01c), (18,0xd5e5f92e8071025c12c08f03c01c20c105f02e01500910388100076030014008003e019), (20,0xd5e5d02bf1550388179070030413c090030008003e019), (22,0x35787101e00c104f81c00c0020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1419 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1419 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1419 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1419 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1419 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1419 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1419 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1419 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1419 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1419 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1419 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1419 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1419 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1419 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1419 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1419 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1419 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1419 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1419 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1419 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1419 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1419 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1419 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1419 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1419 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1419 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1419 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1419 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1419 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1419 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1419 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1419 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1419 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1419 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1419 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1419 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1419 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1419 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1419 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1419 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1419 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1419 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1419 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1419 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1419 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1419 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1419 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1419 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1419 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1419 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1419 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1419 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1419 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1419 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1419 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1419 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1419 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1419 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1419 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1419 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1419 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1419 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1419 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1419 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1419 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1419 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1419 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1419 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1419 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1419 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1419 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1419 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1419 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1419 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1419 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1419 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1419 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1419 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1419 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1419 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1419 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1419 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1419 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1419 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1419 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1419 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1419 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1419 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1419 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1419 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1419 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1419 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1419 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1419 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1419 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1419 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1419 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1419 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1419 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1419 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1419 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1419 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1419 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1419 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1419 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1419 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1419 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1419 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1419 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1419 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1419 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1419 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1419 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1419 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1419 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1419 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1419 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1419 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1419 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1419 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1419 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1419 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1419 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1419 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1419 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1419 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1419 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1419 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1419 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1419 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1419 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1419 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1419 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1419 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1419 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1419 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1419 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1419 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1419 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1419 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1419 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1419 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1419 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1419 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1419 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1419 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1419 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1419 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1419 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1419 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1419 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 54, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1419 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9718) : outRef i%2≠0 → outRef i/2<1419 ∧ newAt (outRef i/2)=i := by
  by_cases he0_76 : i<4864
  · by_cases he0_38 : i<2432
    · by_cases he0_19 : i<1216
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
        · by_cases he9_14 : i<896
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
              · by_cases he12_13 : i<832
                · have h := routePg12 ⟨i-768,by omega⟩
                  rw [show 768+(i-768)=i by omega] at h
                  exact h
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
          · by_cases he14_16 : i<1024
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · by_cases he17_18 : i<1152
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
      · by_cases he19_28 : i<1792
        · by_cases he19_23 : i<1472
          · by_cases he19_21 : i<1344
            · by_cases he19_20 : i<1280
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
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
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · by_cases he26_27 : i<1728
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
                · have h := routePg27 ⟨i-1728,by omega⟩
                  rw [show 1728+(i-1728)=i by omega] at h
                  exact h
        · by_cases he28_33 : i<2112
          · by_cases he28_30 : i<1920
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · by_cases he31_32 : i<2048
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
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
    · by_cases he38_57 : i<3648
      · by_cases he38_47 : i<3008
        · by_cases he38_42 : i<2688
          · by_cases he38_40 : i<2560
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
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
          · by_cases he42_44 : i<2816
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
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · by_cases he55_56 : i<3584
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
      · by_cases he57_66 : i<4224
        · by_cases he57_61 : i<3904
          · by_cases he57_59 : i<3776
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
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
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · by_cases he64_65 : i<4160
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
        · by_cases he66_71 : i<4544
          · by_cases he66_68 : i<4352
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · by_cases he69_70 : i<4480
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
          · by_cases he71_73 : i<4672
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
  · by_cases he76_114 : i<7296
    · by_cases he76_95 : i<6080
      · by_cases he76_85 : i<5440
        · by_cases he76_80 : i<5120
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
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
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
        · by_cases he85_90 : i<5760
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · by_cases he93_94 : i<6016
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
      · by_cases he95_104 : i<6656
        · by_cases he95_99 : i<6336
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
          · by_cases he99_101 : i<6464
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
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
        · by_cases he104_109 : i<6976
          · by_cases he104_106 : i<6784
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · by_cases he107_108 : i<6912
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · by_cases he112_113 : i<7232
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
    · by_cases he114_133 : i<8512
      · by_cases he114_123 : i<7872
        · by_cases he114_118 : i<7552
          · by_cases he114_116 : i<7424
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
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
        · by_cases he123_128 : i<8192
          · by_cases he123_125 : i<8000
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · by_cases he126_127 : i<8128
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
          · by_cases he128_130 : i<8320
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
            · by_cases he130_131 : i<8384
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
      · by_cases he133_142 : i<9088
        · by_cases he133_137 : i<8768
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
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
        · by_cases he142_147 : i<9408
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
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
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9718 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9718 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9718 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9718 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9718 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9718 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9718 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9718 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9718 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9718 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9718 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9718 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9718 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9718 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9718 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9718 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9718 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9718 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9718 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9718 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9718 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9718 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 11, newAt (1408+i.val)<9718 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1419) : newAt i<9718 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
