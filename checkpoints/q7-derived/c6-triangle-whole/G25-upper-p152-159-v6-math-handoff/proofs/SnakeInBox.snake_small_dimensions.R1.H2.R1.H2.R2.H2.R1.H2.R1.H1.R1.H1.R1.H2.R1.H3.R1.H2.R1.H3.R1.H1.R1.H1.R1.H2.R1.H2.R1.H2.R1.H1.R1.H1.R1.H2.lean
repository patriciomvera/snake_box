import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xa02e7f73828e063820cfd33eda9e2d598cd63318cb1f047c063182d90b602d7613d84e05058536146868a186857a13283da0a681ca0227f339215a25a84dca3751348376c988a09a7f014f67ef479d1e69fb907e075507c07527ed14bc52c07102aa147031c0fe83110c342cc0af82b9 else (if page < 2 then 0x836e22482362c38295f997b95ee27a1ddc5a2ee8b9a2c6878a17a8319fee8baa2e28b0a1de7faa2b1aa56aa1b6ca2de8afa1da852a10a80d9fe55485555a826d4e8aea1d685ba14682e9fe1a294dfd3814e0d37e6d3d3806da52b64acdb6746b91ad635d8d56352874a16a850a10282d else 0x9c4e7158bc23009bf62fc9bee765896274b851e1469bd61499c2e1459bb26eb66b597f9bd9faf7eba6987eb66969a55fac9a526939b6986a61c58708d3d82060ad81c607582f60a5832607d82a93ee57f93ca5e093de48353654e3537212e911e0f892c211093b243492923eb7a7a3e1)) else (if page < 4 then 0x17205ba16dc58315866856115bfe6fe1be46f81bca6f19bb26e25b766d89b546c45acd6ad5aa96a59a2d63680015ae538c4ae11fd46f509740e4cfe2f6099a1f64553107c2df078e67499da67a99de67b99fe77097e26069646590951a50a9c824cb9c1e7059eaa466918e79d8e3a711 else (if page < 5 then 0x34f4d3b34b4d1e3474d183434c813200c7f31d4c6a31a0c0f2f9ca7629d4a742994a632988a5f296ca1f277c9db220887f21e887321c8871218083d20bc657194064f19386491920647191464018fc63e18f463c18ec63a18e463818d863417f45fb17e45ee17a45e117805df17705db else 0x4be12f74bd92f54999265497125b4961254494d252493d24e493524c491d12e44b512c44891214465118445d1164455114444d11044390e543910e242c4fd13f34fc63f10fc13f00fbe3ef0fa13e50f7b3648d8e3634d8c3620d873604d7d35f0d7b35e4d7835d4d7435ccd7135c0d3f))) else (if page < 9 then (if page < 7 then 0x51fd0243e74f843dd8f7523dc81a203431007268faa3ddb9b6e59b946badaea6b95ae16b81adf657595b65699576555954654d94a6525948651d946645d9166455910643d907641990557955db57615d153054c052ed4b952cd31e4c753154c4130f4c353094c113034c093014bf52f9 else (if page < 8 then 0x9d35d16988e5d7970a23d914256e861e3c585f6626956617f954a1757be9ef47b75ddd7761dc77709d7474e5d2c7741d2d747dbc26ee5bb647edb6a47e9b6642518866d40bd56a8cbd46a85a9d2665a7d22016a933a529d58695a92d2d197542490d40e16b82421032241d0315681483 else 0x6a69a526eb1b656f71bd76f7573f66a5bfd6fce8f6a3c68e7a3928e3a38a8e1a3828dfa37a8dc6fc403d5a4ddba967049d925a7048f38d83361930e6f2d6e04ff98be9efe6e29ea63f78fda3f59e7a79c8f0a6a29a867949b8628f9b827669d927509ac61c49d326b09d2a69f9a7a69d)) else (if page < 10 then 0x7dadc2f70b2493791e67309b5a2c020554b5599374181e66687f4089983167056712a19a6db18a3b61833239aed6f55e8c76a64f3667c03733a9f5a6609d4c3af9bd4650537519119033d70f9c495ca6a4a1a8ea8a747ef0044f71003d4fb4c8926b44c56146c019be6d25b296ca1a9b else (if page < 11 then 0x5b7969b5a48c621358ee43b88ffd0f342800f5958f5b6d6dd121449e502540011ec4e8085c37409001ff80324b578fe15b8df5f449875d9979463db7e265bb89c263e9dd664498821d60a1da878a65e1594ea72294c630d8e05e25784e37b94ca53694d25b298fe6418e62404815e494 else 0x68bc73c6c4873b68cda425b7dd9368fdad16ca991c49b5133670161653f532442e9ad48b75a325a513059bb5d8f755e4bf2b15ace596d4f43f715830dc81814a0651d9a6a45378125e87d5defe3e39f3b7581efb46a825597915d552dd4b67af5ec97b28e473a5c39c222958b9bc6613)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x4c813214be91303f6406a14016883a5929122b8e311c90ccd12a111a4688da50a0635f55506191cd93cf7d620ad569de6d1cf937a6ea1b17a3b9a46423865a66dd2186bf87a11c28e016c7d2b15a688836d148193f628f208e00706c5994d01c808268b9f8b3f588856eee8f565c875a else (if page < 14 then 0x140937939a04d29d0a5a11a4d50401b54b80f7962a09c4e794dc1b1d4260dac380cdfe5b4ce2d10ddb1e4dcd3824e1e3fe8ff5b1c119da86112c3d40db82e957dcafe1d3910f6b3c334597d5812c9c75c4a81e5d31ecdfc5ed9a7e9c624b454f5bf06e8c5a316f458b279ca72271887c else 0x113639b9e640713964e5c27017045c05911196cd9736251232a15a316bc8d9c323cf733dd0d009449b208d45e5a6df1b848175bbd96d8509091e06169c083619ade17454428684e476911cc1d356367445441bd29ade51f4b3e79b53ad70b764570e37a15903a415737448ce09c011fe)) else (if page < 16 then 0x39d5aee36589c7662ca0a4c5dac465814b079e5fba71d480b71f1fc1701de4460e63d65e8229e5b516d26362518877d092084273591c99c266e103a6b419ab39399397de45277544e5770961d713157cb404c4ef65784594ab01ee095dd76609e60e6ea952c6359b139571d7a225a6ff else (if page < 17 then 0x3ba8ae44564e292be4e7e2be8eb11404ff70a440a338dc28d0911c913b8029898ea20b468d4d298c8fff4dec7bb8c0a436725cb2f3628c7d5f5df055ee17b74abd8268011bdb99c4d8f3209ae36ba278e3aec06393fe0857575b838205c2196d02547321ca37cfa7317ab9ca8023112f else 0x987e091963e0fd221c6f41c50f8133d4225096c230862cdd07415700979e0c59d5597d608ce4d603234e3861a6e8888a696ea5ba74ec661066319bd6b682160861d0861b2637436020766f0dff923262d5ad5b43a3adad69e3db3e0a4806c873055813f44532bdcebd13e00c4011020c))) else (if page < 21 then (if page < 19 then 0x9551388982624987b55fb95394d1760cb939605c986c85b2253e61d0965a5299859d0073fe34c945596c661e24873fa57b6629b8f7199cfb73e9ad37429d0680166f9846225a9e8a551853dd119cce527911650d9431c659c3a71a6ed1bb39e3670f9c6e7469d5a506891e72f9e328f8 else (if page < 20 then 0x66944bc996a525998e4bd45040a060d04c2744e52087bdf4c4f019905c1500a416dc4f72dd6ab5afe1308a5d45172b99785ff57ff5e9dd468249d0493024be800dcfc65599bb97265e53f38331a36c660a368fda485cce8378d1f2953d3c73d0601b858d60382120c78d55c904e11cb9 else 0x2c110a9564ce0595d04b607919a1272431953e84a401cd9a072d9d0948b1be96ef93f93f546596fbc63269c5e0c3bae0cd831a4905baa064741e43b90f038f9775ba279add94669cec736b59b960cd9c19a7105615999614f2983799759b366d57ab7b425f4669199c4e71e3b394a59f)) else (if page < 23 then (if page < 22 then 0x4d859406645acb6e05e5f4dd99945abc50866259924609cb51c8d99656958031c7a52a1c0994563e1c7028a00ab4e7e5731a68aeb8a48e3f025cb065c1e1d81ca967d59f18ba5ebd7065295cf616b05f316c626d53de53773f4dd16e216ba7329bab6fb9613322e59726f90a852494de else 0x37942321d7846c1c5c7796fecdc51ee572376416fb95e97036fae4f1938dbe795425db5bd1b142c394cc983d5f673be2e1530d48f69ad5b5588157159d47f15b059515ea56c365716c25044dcd3738d9a6b30e0d6ef0c43568d3a1197d6ec65b4f914bf16a51c600804ee9af1874e4dd) else (if page < 24 then 0x4e646024678e245ad8618662077a26a82501ca02511c2445763058c263658c0652d8bf3990e7d651224639c0e6239bce6e39d0a82664c06613c199a60186bd1ae9d1511784021d3d965650845c71dcb03026c7ee1ef86b475ae5d9752ce7656996a860d4af802964fe56b427592463c9 else 0x28fb088461b39e1be65c5061a46a4582)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xa3468d1028d6ea5e0a8d1a3468d1a3468d119ba8d1029e8d188228d1a3468d190928d1a34489f59e5546038e063a346064a34578ca3440a100059640294b15018539b5b6d65a3741abb1c4d6936621935625071247553875de80a618340a268559876245892624164e624d37b6259895 else (if page < 2 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d14f728d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d101ce8d1a345388a3468d1a345259a3468d1a346425a3465b6a345d2e65756941d328d15a2993d38de8d1 else 0xa3468d1643c779a3468d1a3468d1a3444baa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d198ce8d145528d198ca8d1a3468d1a3468d1a345981a344470736df01)) else (if page < 4 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d164f28d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else (if page < 5 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d15b468d1a3468d1a3468d1a3468d110068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a344da9a3468d1a3468d1 else 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1))) else (if page < 9 then (if page < 7 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else (if page < 8 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1)) else (if page < 10 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else (if page < 11 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a345fd7a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else (if page < 14 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1)) else (if page < 16 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else (if page < 17 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1))) else (if page < 21 then (if page < 19 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else (if page < 20 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1)) else (if page < 23 then (if page < 22 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1) else (if page < 24 then 0xa3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1 else 0xa3468d1a3468d1a3468d1a3468d1a3468d1)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x2c2119b08447f81840be01fc205f02b807f0817c0b601ffa06102e8077081740b601dfa06102e816fc8164092019f206102c8127c81640ae049c205902b812788144092011c20510248047881840a2049d20490228026c812408a009a2049022802748144092045b2051024811714092045002e28194092045c502a812408b4109dd0426f41097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001060810407e039c102080fc07b0407e02f00fc101f80dc03f0407e037017c101f80ec03fdc06e02700bcbc23f2f088fe02f013803e5a111d602f01680afb01780b405729088e701b80a404fb80a404e007ce02f014809ef014809c00f1f088fe01f00b803fe01b00b803fe01900b801e200f0068026f00f804401ff008803c0176807402200db403a00d005da011006802e480a403200992029008802648064022009,0xa2a0a1409fe09d009a209740946091808ea08bc088e08600832080407d607a8077a074c071e06f006c2069306640635061f060905f305dd05c705b1059b0585056f050b04dc04ad047f0451042303f503c703b1039b036e0358032a02fd02e702b9028c025e0231021b01ee01c20196016a013d011100e400b7008a005c002e0000) else (if page < 2 then (0x3841820a1048f08304142099c10508264123c20c105082770414209d048e682b412208dcd04e82341179a091046822ea4132091044d48244112087bf85e6fe171bf8586fe141bf84befe11fbf8446fa179be85c6fa161be8506fa111bd8577f81ec0d605bfe07d03d816ff81f40f606bbc85c6f2161bc8506f212dbc84a6f2119bc8447c81dc0ae037fe07903b80dff81e40ee057fe07903b819ee2161b88506e212fb884b6e211fb88447881bc0da051fe06f03380bff81bc0d602ffe07103780bf881bc0ce02ffe071037819f881bc0d602ffe07103781afe81c40da02de206d03580b7e81c40da06bf206902480a7881a4092029f20710348127c81a40ce049e20690338126c2141b084bec212db084a6c211f,0x8a208730844081507e607b707880759072a06fb06cc06b606a0068a0674065e06480632061c060605f005da05c405ae058005520524050e04f804e204cc04b604a0048a045c042e040003d203bc03a60390037a0364034e032002f202c402960268023a020c01de01b001820154012600f800ca009c006e00580042002c00160000) else (0x7f837c1b60cfff070837c19ffa0dd0668277f41c20dd04efe83841ba0cdfd06e836c13bfa0dd06d8337f41c20dd06df083641ae099f907083641afe20d10668247841a20cd048f883841a20cdf1068833c123e20e1068833f4419e0cd048f8834419e0cde1068833c19bdc0de068033c1940c602777034019e0ca063023809de20ed0688337b419a0c5046ee833418a08ded06e833418ba20cd0628237b41a20cd062ee834419a0c5cd065831411bda0cd06583177419a0cb062f5833c19a0cbe5062821408bca0d506281175419a0c5022c001820be05e02e01600a0808304142041808304162041c10588284083820b90508106020c105e81070417a0b1020c041820bf020e082fc142041c105f82c4083fe0c105f82bffc1820bf05be082fc16e0afff06082fc177820bf05d82bfec1760b3055df02e016e0b2053025806dec0be05c02dc16409601b7b02f81700b7053025806de20c10588247c41820b1054e082c4152091f106082c415b820b10568247c41820b1057e082c415e0a9c105882bc15bde0b1057829ec41520a7044db82bc1520a7,0xcaf0c800c510c220bf30bc40b950b660b370b080ad90aaa0a7b0a4c0a1d09ee09bf09900961090b08b508860857082807f907ca079b076c073d070e06df06b006810652062305cc059c056c053d050e04de04af047f0450042103f203c3039403650336030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 4 then (0xce0480138046010f804f02400f001e00878027812007000f00433813009002700600219c090027004c021c5062714089fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06de9034f3819f840c3be05fdd02eed816f640b3a2051c9024df80fef407b5e02fad016d580aea40534e027a5012ce80766c0372e01791008c7803e3401b1200987003c041e20e1060c041fa0e1060c041fa0f1060c041fe0e1060c041fe0f1060c041fe0fd060fe83ec1da0ddff07d836c177fe0fd07d82effc1ee0e705bfc83dc1ce0b7f107683a4163fe0ef06782bffc1e20ef067f883b419a0adfd07883b419be20ed0758337f41e20ed075fc83c41d20a9f1074839c153f20f1074839f841ba0d1050ff837c1ae0cf,0x888084c080307ba07710735071f070906f406df06ca06b506a0068b06760661064c06370622060d05f805e305ce05b905a4058f057a05650550053b0526051104fc04e704d204bd04a80493047e04690454043f040f03df03af037f034f031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x1f00ae04f01e005c01ef005702780e002e00f7c02b013c078016007bf815009e03f00a003df80a804f01f005001ece054027809c02800f7c02780f002300f7f03c013807e0380073f01e009c03e01c0039f00f004e01e00e001cf007002700e006000e7f033013807e0260073e019809c03c0130039980a804e013005001cf004f02700e001e00e7f03c013007e0380063f01e009803e01c0031f00f004c01e00e0018fe06702600fc04e00c7c03381300780270063c019c0980380138031fc0cc04c01f8098018f006602600e004c00c6702b813004e0170063e013c09803c00780319c09e04c013803c018fe07c01f80f0013fe07801f80e0013f807001e00c0013f006701c009c013e0067018009c013e00660180098013fe05b01f806c013ce0540138050013f804f01e003c013fe07e02400fc07c0087f03c012007e0380043f01e009003e01c0021f00f004801e00e0010fe07002400fc0600087e038012007c0300043e01c009003c0180021e00e004801c00c0010fe06702400fc04e0087e033812007c0270043e019c09003c01380219c0900398138021e00ce04801c009c010e006702400c004e0087f033012007e0260043f019809003e0130021f00cc04801e0098010f006602400e004c0087003301200600260043e015c09003c00b8021e00ae04801c005c010ce057024009c02e0087c02b012007801600433815809002700b0021fc0a804801f8050010fc05402400f80280087c02a012007801400438015009003000a00219c0a80480138050010,0x11b11168111f10d6108d10440ffb0fbf0f760f2d0ee40e9b0e520e090dc00d770d2e0ce50c9c0c530c0a0bc10b780b2f0ae60a9d0a540a1809dc09a00964092808ec08b00874083807ef07a6075d071406cb0682063905f005a7055e051504d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1f80cc05701f009802ef806602b80f004c01778033015c07002600bb801980ae030013005dfc0f805601f80f002cfc07c02b00f80780167f038015807e03000b3f01c00ac03e0180059e00e005601c00c002cfe06702b00fc04e0167e033815807c02700b3e019c0ac03c0138059c00ce056018009c02cfe06602b00fc04c0167e033015807c02600b3e01980ac03c0130059c00cc056018009802cfe07e02a00fc07c0147f03e015007e03c00a3f01f00a803e01e0051fc0e005401f80c0028fc07002a00f80600147f033815007e02700a3f019c0a803e0138051f00ce05401e009c028f006702a00e004e01470033815006002700a3f81980a803f0130051f80cc05401f0098028f006602a00e004c01470033015006002600a3e016c0a803c00d8051e00b605401c006c028ce05b02a009c0360147c02b015007801600a3f81f007e03c008ff81e007e038008ff81c007e030008fe01c0078030008fc019c070027008f8019c060027008fe0198078026008f80198060026008f3816c04e01b008f3015c04c017008f3815004e014008ff01f009e03e01e003dfc0f004f01f80e001efc07802780f807000f7c03c013c078038007bf81c009e03f018003df80e004f01f00c001ef007002780e006000f7f033813c07e027007bf019c09e03e013803df00ce04f01e009c01ef006702780e004e00f70033813c060027007bf819809e03f013003df80cc04f01f009801ef806602780f004c00f78033013c070026007b8019809e030013003dfc0ae04f01f805c01e,0x11b11168111f10d6108d10440ffb0fb20f690f200ed70e8e0e450dfc0db30d6a0d210cd80c8f0c460bfd0bb40b6b0b220ad90a900a4709fe09b5096c092308da0891084807ff07b6077a073e070206c6068a064e061205d6059a055e052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0xe4067680a404b9808eb011ce02394047d00c80576013b804f600d005ce017003f6a3abf40396ff03f01e007e03e01c3f81f00f003f01e00e1f80f807801f00f0070fe07e03800fc07c0307f03e01c007e03c0183e01c00780398183f81e00e003f01c00c1f80f007001f00e0060f807803800f00700307f03f019c07e03e013bf81f00ce03f01e009df80f806701f00f004efe07803380fc0700277e03c019c07c038013be01e00ce03c01c009de00ce03981c009dfc0e006701f80c004efc07003380f80600277c038019c078030013b8019c073030013bc01c00ce038018009dfc0fc06601f80f804cfe07c03300fc0780267e03e019807c03c0133f81e00cc03f01c0099f80f006601f00e004cf807003300f00600267003300e60600267803801980700300133f01f00ba03e01e0075f80e005d01f00c003af007002e80e006001d70033817406002700ebf01e00b603e01c006df00f005b01e00e0036fc07002d80f806001b78038016c07003000dbe019c0b603c013806dfc0f805701f80f002efc07c02b80f80780177f03c015c07e03800bbf81c00ae03f018005df80e005701f00c002ef807002b80f006001778038015c07003000bbf819c0ae03f013805df80ce05701f009c02ef806702b80f004e01778033815c07002700bb8019c0ae030013805dfc0cc05701f809802e,0xf880f750f550f420f2f0f1c0f090eea0ed80ec60ea70e870e6f0e570e0e0dc50d7c0d330cea0cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09e10998094f090608ca0881083807ef07a6075d071406cb068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 8 then (0x1b60d7e406a03301900c50427e830417b820bd05dfc8304173820b904ce082e4153820b905bfa8257d414b4a095f505efa82cecc12b760b7059ce826412b9608f045cd823c1171e08d045d3823c10f2e08f043cb822410f1e089043e2829410b8a08d042e2822410b160878b042c38217e81e40ebec0e7dc0e7bc0d602bf606f035ed03580af781b40d7bc0ce027de067023f7037819ef816c037ec0be05bba05b00dfb02e816ef81740b7dc0ae017ee05f02bf3009fd02080f6080f403b0407a02d8203d01df902080e6080e4033040720298203901bf500af5012f501efa015f404bc80579012fa039ea033,0x761074c070306e106bf069d067b065906370622060d05f805e305ce05b90597057505530531050f04ed04cb04a90487046504430421040c03f703e203c103ad0399037803570336031502f402d302b202910270024f022e020d01ec01cb01b70196017501540133011200f100d000af009b008700730060004d003a002700140000) else (0x1bb0d860da02d6d835783500a9d58e820f003875639683a80d5da41fc0f803f01e3b483f01f007c03c76b07c01e38a04e02071418004eed60fe03f76b07e01f39f1c5f8a1bb7571a1f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315ffb483f81f807e03e554043021000c004be01fc0fa07a03c8170079cc0d6064031c10d0007c83941b00c505c4001840bc05802800f804001f00d003bf01da0e706602b38a0e5066fa83a01600a905340418209e03f01e00c001e80830413c07e03e018003d0106082b80fc07c03000ba020f106081f80f8078bf02000fe07a03b017807d7004001c40d806802800c38a04d024fe83e41ebda0eb065f783b41d7ee0e7053f7839c14fd20e7053fb83a41cfde0e9073f2831414bda0e5062f4839418bd60e5fb06d832f7c1b609bdf06d832fec1ba0dbdf06e836fdc1be0d7df06b831f641ae097f706c835f641ae0c7df06c835fd41aa0c5dd06a8317641aa0c5,0xafd0acb0a990a670a3509f609b70992096f094c0927090208ea08d208ba08a2088a0872085a0842082a081207fa07bb077c072506e9069f062205e605c30587053004d90482043803e1038a036703450323030102df02bd029b027902570235021301f101dc01ba0198017601540132011000ee00cc00aa00880066004400220000))) else (if page < 10 then (0x3b01780ad0550290119980ac04e0234114084ac04e024011a08a0427803b41d40e406602b36018209d04c8223f41f40f906e03063007502c0080032008e283c01c00d50480146aa007c02200f0025e0100079038819c0b0037e282dc06fd00dda071037819005f6c09001b0043f41f40f106e03341830006082f816009d04cd54017807c01e0048003f41f40f40668314179c505d80eef008003e81e40ec06801c75638181c40da06602280b6000e106f03541a00c5e806ed03501980c9c08d63c80cc064031412b69813801ce283f01c00cc06401f00c1c507e03e01980c803e01e3901a80cc06282a4122089d604f026012e086ce05f82dc15f820bd050813aaa002800c0049c03d00eee02f014009d04d0233b81bc0cf066831811c04ed006282c0140091042d8010006102f017009204501076b08083040f8078e006701a80cc064030013bab1c0c0e206f03200bf8012006a03301900c0010e006601a80cc0640300133f01c80de06a033019009c02e0114b80dc03e01800bc047c80e005601a80cc06403000b3901c009803501980c806000c75638185c01c808003881b80a004901800b7761abff01c00dd06d0350139c80d406603201680ac054011004b901a80cc06401100480140060025dc0e406a0330190045c80b405602a008802400a00300131b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403ae046ed0700183581a1c19c04ee58717073019b961c0c1c8064e2c6ed0720193811b641b405a,0x1156110d10c4107b10320ff60fba0f700f260ee70e900e6d0e210df20da90d5f0d200cc90ca60c4f0bf60bac0b6d0b550b190af40a9d0a4609f009b4098509560924090308ba0864081b07b70778072206d60680062a05bb0571050e04ab041e040603bd034e02df0295022601f401c20190015e012c00fa00c80096006400320000) else (if page < 11 then (0x5f80fe07a03b01c40bc03ebe02000fa07a03a01b00797c04001f40f407402e00f2b807c02e81680a804c00e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840b805802800825806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112c03600f006002d0120032f008003c81d00d005801c5f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00b003a3c05e01f008003e01a0075c010007103701b00d0030b802000e206e03401400611e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c00888014006002000880380191802c00e004001900a002220050018008002200c0047703041760af056823a000fd07a03ac1760adb805002741320960446e02f014009d04d0252000e106f03701a00a0bc05002741340940464001fa0f407603701795c09e048023c114086e805c02a414c0a40447b03b81d00e7063029bb01b80d006683281190007c83d81e80e805c7d03781b80db065026bfc1f40f6077037817d0007f83e81ec0ee06f4001fe0fa07b03b817d0007e83e81e80ec05e7c03641ac0d406402625006801800a404c008bc02000f20760340163801ba0da06a0330139a00b004882381180888003c41dc0ec07402c2000f107703b01d00d0f107703b01d00d00587f03801be0da06b027a000e106f03701b00a0d0058028012208e04458028012208e0460222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b88003fc1ec0ee06f02fa000ff07d03b81bc0bee805c02c01520a60527c03a41cc0e406402a3c01c00d10660320121f80ed07503901980ac,0x13a3134c12f5129e124711f01199114210eb1094103d0fe60f8f0f380ee10e8a0e330ddc0d850d2e0cd70c800c290bd20b7b0b320ae80a9f0a560a0c09c30979093008e7089e0855080b07c20779072f06e5069b0652060805be0575052c04e20498044f040603bc0373032a02e00296024c020201b8016e012400db009200490000) else (0x3b501c80d406603201680ac054b002000fe06102b8124040011ed46af03901a80cc064b002000c205e02b8124040011d6205a02b01535881fc0c205f02a5f810007f039817807dab838a085d620d702d0153a003800d406603201838a03900c9ab819804cbf00ac0165f805400a357033809d97017403ac680b601b63405700bafd02b015002c01471607203800c80608003f41e80db05d8277811abc0b405602a5f010007d03d01e40b803cd600ce057013805d0007e83841bc0d806783378a0cd042e282e014009904b0216000f1077034019a0c1056fd03c818409204500e8067e01c007803501980c8060be02000fa07903601ac077ec0e705f02dc1640a901b4a009203801800a404c024bc02000f207603a01240711002480c0040011007003222046013005801c008003dc00fe07d038814005e02d8003c41ca0cf06282c3fc1e20e106a833c18bf20f107703b01820a9e805c02c01520a4043c001fa0fa06a8314177c20cd05e027413208cbb05802b4148091045cb00d803c01800b4047a00c1054826412208cd806282e0140099042dd828013a094048822ef007d03c81840920298c016008201d00c8023fc1fa0ee06f03041777a03e01ec0d405a01d5d80fc077033015806d7603c01dc0cc05601b6f827813809b0455d02b81580ab0457502b81580ab0454001fc0f406e02f010407c03c01c00c00410007903b01d00c205e02c01400700208003e81840bc050010007402800c8c012407002000c80580297804001e40e805f02b80e2000fd07883b81d00cf066c001fa0f4078837019a0bc,0x122a11c41160111410b0107e103f0ff50fd00f9e0f520f2d0f080ee30ebe0e990e740e4f0e2a0deb0dac0d620d230ccc0c8d0c360c130bca0b730b1e0ac80a710a1b09c4096d091608bf0868081e07d5078c074306f906b00667061d05d4058b054204f804ae0465041b03d10387034b030f02d3024901cc015c010500ae00570000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2aa83f015c07c01755507f02b80fc02eaaa0cc057013005d5541fc0a803f00a381808f58955023c0d402f015007c02000f807401c0048003f81c40ce05e02800f806002f0074001f40f407403881b80d806802800f2000f207403401840bc05802800e00417c09602000fa07103781ac06002d8003c81d00a20490228080032014ba04001e808203b01b80c0054020b002000fe06102c012403e011b002000fa06102f016004001d8f017807c03b010007c03a00ee407002a00d406603201800517004001c40dc05002481040534004001c4082037016808003f2803c81240600290120022000e106f036019a0c50505e010007f03c81d00d0037fe057027812004101f80428007d038810407c0380100046e008003881b80d804902280c37018209d04c8232000c105f02e016009d048f802d813007002080e6000f907b03a01700b00548222c008003081780b00490100047a01bb40fe06f03200bf5883c00e1ac40d4066032757358f0234383380fe05f02a6362e882b8150037013d7e0480043b81ce0de06b834019e0ca02763406082c405c02cd620e00305c0100071037019c092030008d540880140092030016808003e011e046af03f817c0a801feac70303f81c40de064e806ed03e81b40cc02dbe02000fa07303600f2aa004fb51abc0fa071036819a3005801c0080032013e806ed011f3e376c6007002000c804c011d58e0655409701b80c803e01800bc05200e00276a35781a80cc064fc06701f00d4066032013bab1c0caa812e037019007c03001780b401c004aa802f008803c009abc1c006002d01580a9e20eb06e033c19a08ced46af011f02357804f811abc0e7da8e07dc0de068033c1940870274a00d004901800a404c011,0x13de139f1360132112e212ca123011b3113610b910480fd80f680f040ea00e3c0dd90d750d110cba0c630c0c0bb60b520aee0ab20a5b0a1209ae094a08fe08d908a7088f084307f707d2076f0730070b06a7063405e8059c0550050604ee04a204580433041b03d1033702f802a2020801c9017d0134010f00ea00c500ad00570000) else (if page < 14 then (0x35884b80f6077037019007c030017803b5881fc0de064017dc4100079034016008203e01800825c03e01d80c005e02d013003b58197438a0d58003e41e80e706382e230058024810403a019008f3e38a84e826c0ba05b01bc07c03c01d80e006fbb0aa811e02f015007c037010007c01c004e407002d80d4066032018006d2c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03b80034010407c03c01800a404c0200045fc10007103701840bc04902280c0041d001c007103781900c002fd0e0ce03f81c40de064c680b605702a004fc08d5e16004001840b0050022808003fbb00fe05f02a007f7601840be05400ff4035785f810007f03e81b80c805e02a00fbe81c40dc050024810407c0290104400e2049018008003201100776a35781fc0e206f0326af07f01c40de064017f1507f03f00f807103780bf9f1c540e206f017c001f20f407803601900c505c02a2000f907803901aa0c806282e0151d58e060e607201980c94104001c40dc04902280c004001100775638185e01c807f03c81c40d406402c55408802100a0049018008003a0110074001c40dc06c02800f006002d0120032480f006002d01500900400110070032aa04a007003001480980480110057d03b81d80eb05f02f017608b01d4001e40e204901800a40400199401c40920380148090023980a803501980c804c0147f03800fc06a03301900c12c01e00bc05a024008802ef808003f81f40e806c01dde00f2074038818409203894019c0920300148090033000710370124052026008dc00fa071034014008202df907882c01520a40445a82aa838013806000e70235781840be05400fde00fa07903b01600837803f81e40d006102bff83c41d80e8070833ffc1d60cf06682ec15b7803f81f40f204901bf3f07f03f00fc07ce7e0fe07801f80e174813809000e0042e9027812001e0085d204c0240030010ba409e04c00780315541c00980300062e9027013001c00c76a03501980c8013,0x16ce164e160f159e153a150814be146713cd134012dd128611ec116f10f11098104c100d0f8d0f4e0f0f0e820e130daf0d630d170cbe0c7f0c0e0b9d0b510ad30a5309d3095608da086707f70794073d06e70691063a05e3058c053504df0488043f03f303a7035d031302ca0281023701f801b9017a013b00fc00bd007e003f0000) else (0x22004902080b403a01100774030416e0af054829358197438a0e5eac7032aa04b80dc06402080f805e0290070013c81840bc058028010407c03c018008280079030810407c03c0180082e8037018208c00e00631a02d813c04101fe34057027808203faaa0f006601c0099740120010aaa0fe04f01f803d5541c009e030007aaa83801500600145d004c0063b5169c0b405602a55507f03800fc060ba009e00f5d004e0072e8169c045748b52022ba45a704f008803d0007c83c41d00d806802e0161fc0ce05701c40de064f9070830417c0bc0580283e01e00e406402e01600a905202235787141f00cc06401fc0f0071037e5d0e283f81aa071037ec02e01520a004c8250123ac40e70007e83e41ec0d805c65c09702e815c0ac03700f806000e8c01e40c202000c8058011fa0cd0500274128091dd81c502d015a3c05e01f008003e01380030817809203800c8050023a00c104882381180889601f40d602f01680a7e81c40dc06802800c00520260047f83c41d80cf0608247e81e40c204901680a40231e01f008003e0130074a00f204901800a4048007bc02000fa079034015c071ab838a0d5e284d80be05702080ec06fdac1d80dc06081f00f1ac0cba1c50660322000f1072834018a0b0c680c105f80d805dab838a0e5ff06b82f81700b7059026406dbe0b6057010407fac0cba1c5042e362fc82d815c04101fe3605b02b808203f00fde010007d03c81a00b0038bf0140078830416208002080f8070020bf05e010007f03c81d00ce05e01f00e2000fd07603901980c806282f010940040018408203e01c00c003b0007e83e81d80e1066e5c05d02b815802b,0x12f2129b125212201186110a10a6105a101b0fdc0f9d0f780f390efa0ebb0e960e570e180df30dce0da90d840d450ce10c980c420bd20b5f0b130abd0aa50a5b09e809910948091608cc0869082007d60767071e06c9067f062805d105ac0555050904ca04800441041c03b9037d034b02ff02b3025c01dc015e00ed0089003f0000))) else (if page < 16 then (0x7e03e41e00c102080c00415541f80e003e0182aa83f013c07c00f5d00608284038018ee07603781b80db068033c19a0900275550540260050018c6c55507802b80e002ed600ce04f01fc0c205fd6055507f03380fc04ec6c55506602d8098036c50548244114089d006682c0140099048823b3c12208f04257e2aa804b3c15e08f0426803341600a9050024411d140860426c028013209604465f06081078a0f605f02e016e0b20535e00fa0790388160092041fc070037c1ba0d404e6b10bf02000fe07d03701900bc05401f6b10bf035010007f03c81b80c805e02a00fbb583f41ec0c103881a4093e20ec07383841a00c10587e838413a09a04cde0100079033816004f1002800bc0520200088038011b0838a0d4fa07703b01d60cf06682ab8a0ff07c813ba41ce0de068033c19404ebf45d105602a004babc1c006a03301900c1fe0f9060813be81840bc058028010407c0380180083c01c00ce06402400a204ef107583341820af0568233f019c0ae04f01f009c011007e282f01740a004f0274128085c680ba05b02b815808003d01040760300107403201700b0052026012008904270037c1b20d406402625c03e01800bc04600ebc02000f207303401072e18d02580ba05702b00d804101e00931a04b81820bb04d025807c03a01b00c005e00ee283f819c0a103f013a200500248104052020008803bb51abc0e4071036819805ba0070030014809004001100700300111803c812406e02000f80640118a0b805802a414c085e283e41e20ec072034019e0b0020c001fa0e506e0314179c0c1e00708003f81e80f207402f016007c037d6207903501a4093c0c0e406a0330192000fe07c83d01d00e605c02db0416c0b005702a410b1802480dc04001f00c8052000fd07d03ac1c20cd,0x1473141d13de139f136012e312a41258120c11c01174113810e210b3108e105f10090fe70fab0f860f2f0ed80e8f0e0f0d820d290cd30c970c4d0be90bc40b6e0b3e0ae80aa90a5d0a2e09b2095c090608a3084007b3074306fa06b0066605e6054c0502049e044503c90365031c02ab0261023c01cc018d014e00ea00a1004a0000) else (if page < 17 then (0x70232e87142c008003e81840bc0500107903a01c409204101f00f006001f00ceae0e2850410007d03c80e006002d014c001c40dc061024810407c03c0148082a00fe07902481040600290100067c81c40dc06102f01400920300104a023005102481140600290100067c81d80e806102f01700b00410104001ec0e206b02800f806002f00750410007d03c812408a0300148093b51abc25007103500e005e029004554088014009202f0148080022004ba04001e808203b01b80bc05a020f003e81c40a004902080b4052008fa079038812407002000c80580119e0cd06583141400990488212c007903881840b60580280082c208003c81600920300148022000ff07e83b81c80de06a02fbf81f20e1067831418209e04cdc01e00710370184092041014df02dc1640a904c821c06d0007f83f41c80d406782fa5807d03580c005e02d01271507f03c019c06f03200bec00790308178092041008c001fc0e106a831414009ee283d81760b805b82bc1539e0cd06082a413a0910424a00e204901800b4052019f004f01c00d4066032007bc013807003501980c801cfd066830415a09d03e01076c19a0a004e82641177c03e81e40d805c020df00fa079036016c083abc1f8071036819805bf40c105d82dc154041ee06082dc15e0a904773f07f03e00fc078fd07c83ac1b80c1aaa0f004f01c003d5541e009c0380072aa83c01c00700306af07001cc0c1f60f70778393811abc2c00d404001f40c205e028012408a0209701c80dc06401f00dc06002f016804801c0048003c41d80d0067830415fac0cba1c506782c0140099048eb03141700b60500278132085d6065d0e283f819c071037ea83141700a90500264123c80cc06403141700a004c8220109f20f607a03c41b00b88c018409204100e8064011b80bb05b82a414009d04c8213901a80cf06282c01520a004882134019e0c5058028012208cfb06f83581a9b00b8050026412808d0456783341600ad0500244109e00ae04801c003e00f00255507e02a00f8028,0x173316b3163715b7153a14ca145b13ea137b130b129a122711b4114410d4106510020f9e0f3a0ed60e730e0f0db90d620d0b0cb20c5b0c040bad0b570b000aaa0a5409fe09b5096b092108d5088c0843080407c80789074a070b06d906aa06100578052104bb045803ff03a9033902f00299023601c60170014100eb0095003f0000) else (0x3f41f40f40760384179c20cf05802b4132091fd07c83c41da0e807202de000f907883b81a00a9048eec009cb0078030016808c03a0119700f806002f011807c0232802480e0060029011eaf07001f40ba05602a00763003801b807c0320140088022000fd07c83d81820b801e80c005202000c80238814007c03001780a804c02000f8044011b00c104e826412d3605b01e40ae03b01c00dc03fc80cf06082ec15e0ad04265e31b02e815c09e02080fffc1fa0f40760304177a00cf06682c01520a0048c001f20f60740363b81c80dd06a033c19a0c5047013b0415a0a9020c001e40ec06102f01600a004101f00e0060020f0077033c1980ca06403181820900470107fc1c20c105e02ec1700b00505b02000f2076034010407c03c01b80c004c020e0465d0e281680ad0007c83d81d00b805802a4142099e046af2e805801820a104001840bc0560280063b51bb41e0070ed46af07801c2000fe07a03881b80d805e02800f80610007e83e81ca0c505e6b032e87141600a004c824409dac038a0e5067013b8a0f0072838015c06f0304401e00e0066032008a030010004401c008f0066032010006102f01700600200088038011c80cf05f02dc1600af0424001fe0fd078039019e0c505f02f0158045d5c1c508003fc1fa0cf05f636078830416202e0145001f00c004001f00d005802200e00465d0e2839419c04ee006701fc0be05400ffd03b81d80e607203581940c806382e815c0ac8003fc1dc0e406f035019e0c705f65e05d02b008203de7c1c5035019bb51d04d5f97438a0e003501980c1c58d6065d0e283932e87141e0070035019b5784a01fc0f003f01a807002f0148022aa04780bc03b01b808003e00e0027142000f807083501a00cd06082741316a0aaa0900090043b51abc10007f03881900bc05001d80c005e00e8f044018209d04c817807c030010007c02200ea804001a00b004902080f80780300148080033ac42c00f906082000fa061028012408a020c680b605602a009204501f00ec06002f007702357955023c06102a00dc05e02000f8012aa01b80d003e01c00bc05a02900700200090005002080f807003000e804401c008,0x18ce1885183c17e6178f1777172016c9167f162615c2152a14a11465140113ab1352130912b31276120611d7114010b610530fbc0f7d0f0c0e720e400e0e0d910d470ce10ca20c4b0bc00b290ad30a4809ef09a3092708e8089f0808079707580726070106b50676062a05aa053704b9047a03e0034802b102240197010a007d0000)))) else (if page < 21 then (if page < 19 then (0x8003e41b00d705d02e016797438a0ce03f81bc05ffa0fa07a03841b80c105e6b032e87142000e106a033c182099e283501820bb05b828013a099e283501820bb05b828013a09901d7a03901a80cc06403141780b80596803041760b7058028012208701b7141f80f806a02f01700b2042f1427403e01e00ec06402a00d4001fe0e406a033c1820b7e406a033c18a0c10568274122084bf20fe05701c40de064d620fe03881bc0c90007c83c41d40e405f02dc15e036e283e41b20d606a034019e0cd0500262000fd07c837c1a80bc05c4001fe0f1074034019a0b08003f41e80df06c83501790007883b81a80d006283041520848003c41c80d406783141820a90427142000f1070836019a0b00578283e41e20ee072034019a0c105855407203781a80d0067831415e0840277703901bc0d4068033c19a08e0277c83841a00cd0608266000f107703501a00c505802a4109fe0fd07d03c41c80d405f02df58197438a0ee06f034019e08e02776838a83c00e4070ee072030417c0af0548238109c80cf06082f815e0a904272033c1820be05782a4109c00ce05701c40de06403072033c17c0bb05802bc109c80cf06082f815e0ad0424001fe0e406f030415e0a90477083741ac0cd8003e41e20cf0568247e41b40d904cfc83c41d40e9ba05b02cf7c1a80b8050026c1320948003c41d00d40678314160084ff070837c1a90007c83c41dc0e406803341610007883b81c80d006682c0153fe0ef07202bfc41de0e4057f7039017c0b005782a411c084e106f835019fe20ef072033fab81cbb51d040e5fe0f10778393fc1be0d4067ff83bc1c80cffd07083741adf20e106d0367bc1c80cf057c001c20d40678334182099da06b0353a81cc0e4ed073f,0x13ec1395134912f31280121c11ab113b10cb106710030fac0f3c0ef00eb10e400dc20d6b0d140cbd0c4c0bdb0b6a0b070a870a1709ce095d08fa0887084807e5078f073906e3068d063705d305a4055a052b04fc04da0484042003f1038d032902fa02cb02680239020a01f201cd019e016f0140011100e200b3005c003a00180000) else (if page < 20 then (0x4001fa0f907703901bc0dc067833418a0bc05c013b1a03f41e00e006783341820b005702b414008403c81c00c0049022810407c03b01b80c003e00e8003f41f20ef072033418a0c18003f41e20e40678334161c508003f41e20e1067033418300078839019e0cd06082b6220fe07001f80fa06f032018007003001780b40535500dc049022810407c03801780b405202000f80440090007c83c41c80e10678334182041d5c1c505b02b81580a804e0240098038010003a000ff07c03c41d80e406a033c1900c506082f81090007f83c41d80d006282c3f81fa0e1066032018a0c105d828013a099db060828013a09404676b07c83c01980c806283041320910420104061c5057824409d97017409e02080fe5806f03580f006002d01265c06082fc16c0af04c020008203c01c00c004dc80d4067832018e0c5058028012208e0427203501a20cf06282441099701c80c105802bc11c04101ef6b0e284001e00cd05e01fc0e206e030817809c04901f7883841980c80628304123fa0f107283801a80cc0628304139c502700c7e41e20e406403141820b00548244109ac0cba1c508003f41f00f007703901900bc05802a412208e0274001f00f107683a41c80d4068033c1900c50608238108041f1072035019a0c506082c015c0ad04f02441080418003e01e20e406783301900c506082c015a0910420138083f00e006a032018a0c104c824410b0006082f815a099048c001e20e4070835018a0c105802bc15a0848003c41dc0e1066830415b0007883b819e0cd06082b78a0ef072030416e0b005782a411d0007883901c20d406683141820af05482132e87141fc0e405782a410807e038013b2e87141aa0ce0274001fe0fc07b03b81d40be05d7141fe0fd06f0304177da81e0070011c400a003001780b4040011005eb12e815563c03e017808003e013008f6a3579740aabcf80478d8ba20c105880b80597c03e81e80f206101e0076fc08003f81cc0c203e00fdc010007103581a006002bfc07c03901a80cc06403141780b80597c83541820a902080c304082021cf06282c0140091047ef836c1780a004e82532f18d41f40be05e02c813403ae406a034019e0c50580280132091e406a034019e0c506082a4140091ff07083701a80d00608283e01e00e406803341900c1054828013209104265d0e2833819007103780bfc41c80d40688314122084,0x1b331a8e195818f4189d183917e2173d16891618157e14d9148213f813af131512e512a6124f11b5112b10d5106f0fbb0f650ef50ed20e550d870cc80c240b650af50aab0a2009c909720901087607f607b70753070906d70673064e05f705c505ad0561050a04b3045c03df03960374032b02e2027c020c019c014600af00560000) else (0x50010004101f00f006002000cdf80608104058028bc02000f207302c00e3811abc1c005f02a007e000ff07703901bc0be05d82df8a11e07e03901b40c105d82e016e05e01f008003e00eba0555003e5d0e2835416e0b0057813ae915fc1a80cf06082f810802200f006358197438a06101e00c005e02d012008002200e005c001fe0ee06b82f81700b705900db761740aa811e072035018205e02080f803e01b00755409701b80ce03e01800bc05a00e0025f90e283c41a20cd05f82b809d0007883b81d80e406a031416009104272033c1820b705802bc109ac0d0e1c507f83901a80be05b82bc10804e02080e8059dac1ec0ee06082f817607e03e6ec039f030b802000fe07903901c40d406402800c2aa008fb51554120010ed610106081f80f9c5070033c12008003881b00c00510248043811abc0fa06102e815b8a0f607382f81700b7059021f8a16007e03e01980c8060824410006102f0140041fe0f106082ec1700a0048c001820be05e02a41400918003f41e80f007203701980bc05670332f03fc1f80e406b033c1980c8062830412208403901c009c04101ffa03c41d40e406783301820b605802a4128091ff072033c1820af056821358197438a0cf06082f815e0a9d5c1c5067830417c0af054c7007802000e804c0190007f83f41dc0de05f02ef8a0fe078033019007e0387283141700b005482233c18a0c105802741220880437141fe0fd072835019e0cc05d013b2e85801980c804001c40c205e02e0114041c08d5e16004001840b8050022808003fc507f83f41e20cf066013bfc1fa0f107603901a00cf0628304083c507f83f41c204e8003c41dc0e506803172f17e425c0ba05701b807c030016809b8a11c066032013c09c04801700b604e01e0050021c5040813a000f907383541900c50608104061fa0f907883b81c20de06803040830007c83941ae0c5060c001f80ee07483841b00d4068033c1980c80277c83b81d60e607083781b20d0067832009d0007e03e41e20e807203841a80cf066030409c0418003f41e80da066032c17808a8003f41f20e106c82ee000fd07c83a01c80d406783301900c506082dc09d0007e83e01e20e4070835019e0cc062828009d7e02000fe07e83c41c80e106f033c1980c105081f809c04c02080e0061f00e006a03201700a004c8250111a182000fd07603341900ae05602a014009e04801a00820380180082000f907a035c18e0b8,0x1bbf1b5b1b1c1ad21a861a221970194b18f2187217cb175a16b3163315cd154f14f9144513df13c7133a132212f012b1122611da117610d1107b10240fb30ecb0e340dde0d780d1f0cd50c7e0c270bde0b7b0b0a0a7d09fd09a6092908ec08a20822077d075a06e90679062f0597050d0468040403ba0315027d01950125004a0000))) else (if page < 23 then (if page < 22 then (0x6af0bf03f81f007d03c01900c205402080bf8a0f1067833019009102f813b8a0ff07883b81bc0cf066032012204ed5e1c507f03801980c804f017f5787141fc0cc06402b80e206ff807803a41c80c806082c0148088d5e0fe07e01f00de064017f141c20cf048813afd02b013804101ee5c05d02b815809e04e01b807c03c01900c001ddc0de06e83641a80d0067823809dc507703781a80d0067833412204ea082000f205102481140600298003f41e20ee072035019a0c50580244109c507f83b819c0cd06082f815e09e04c813809201f008f141fe0fd06082f817609e04e013be019c0a80270104073fe0f807703901a80c506082f815e09d04c82100831007c03c01c80ce06403041600a904c823c108050027012408203000f8046000ff07883b81d00cd0585f808003c41dc0d4068033418a0c104201a00a004902080c003a0118083fc19c0c1038018009dfe0ce060826009c04c8003fc1f80f807202f81600af0470213fc19c0cd060826009c02f00c5fa2e895502200c104201400920410178044009e40e807103701840920380184001fe0ee06f035017c0bb05bd5404001e40e204901800b404001f00c8046e807141fe0fd07803901a80ce064030415c09804801c409c01f00cf141fe0fd070030417c0bb04f02735882000f207103201840b0054028012406002f010554040017809204101f00f006002000f8064022004bf00a804001e409203001000672e04001fe0ee072037817c09e02080ffe01ee0d906a0320131d00dda55404202000e206c032014009204501800bc05a020008df010007d03c81ac0b804101e6b10be05e010007f03e81e40c205402080f3381980c10270130093ac428208003e81e40be05802a01072e07141fe0fd070030417809e02080ff501820be05d82dc15e0a904c8210082036f1067830417c0af05302131b071413c04e01700780218d038a0c802700fc05c010ba41c507883901900af054821009c03f00f00438a0fa06082ec16e09a8003fc1fa0fb07703901a80be05c02dc15e0368003f41f20f107703401610007883901c20d4062830415e0a904271427407f02d80f807803b01b807f58197438a0fe07803380df9c03de406f835018a0c10500274132084ed473f07801c39f84041e20c103f01f3b818a0c105d82bc15a03aba00c506082e016c09e04c8214039fa0f9075036018a0c105c5d006b83141820b804280700317e8ba20c102080b00519701ec0c104b00e806d8d8bf20c105d829812c036,0x1c771bea1b861b081aa21a3c19cc1973193618f7185d17ed177c1718168d15db156a1521147d138a13331258120111b8113a10d7103d0fdb0f770eea0e0f0d9e0cf70c500bea0b6a0b210a5309ef0962091908a60826079c074606ed069405fa05b0051804c1044303d20379036402f402c20276022001ad015700f100a500590000) else (0x17e438a0d406082e015e0a604f021810804101f807ee807141f00f0066032015c08003c01240600290100044011c507f03301900c105782780fc0710270104050011c680fe072033c1980c8062830415e0a404f02200e204e02080f80500110077141fc0e506603201820af04001f80e2041014007c0237401fc0cc064030415e07e03880fc052011aaa1c507f033019007ed6065c06082bc08203f016007ee803f81980c806082bc13807e01f80470415e08501ff141aa085c1057821408203f8003fc1dc0e406f035017c0b7cbc0ba05b027808203fed60ff07703901bc0d406082f80fc07ce283fc1f60f807883901a80c105f02dc15f0007f83c41cc0e406a030417c0bb05c02d81600afed61c507703501820be05d81f80f9c506f83581a80be05e02ec1650007f83b81c80de06a02f81778207f02080ff579740afc55503501980c97808c02000f20760248114040019e406a033c19a0cb05f02dc1080368003f41e80e606e0314179c507d02f81780bb059022c075fa0e4070835019e0c50608280109fa0e106a03401820bc04ec201fc0fa07b03c81dc06d9701f40f60608210074036d6065d0e281c80d406602d015a820ce03f81f40f407903b817807c03ae0414106701fc0fa07902f016409c03e01dd0419c07f03e81e40bc05802700f80714104001fc0fa074035817807c03ce0614107201fc0fa07903901900bc05402080f8025c50a083c41c20ce06682800f205e02700fbab07142f80e106e833819a07f03e81e40cc04eff07883901c20d406703341900c10270107b507142820f1070833819a05e02700fbb507142820f1070833819a0a003e81ec0f204eed61c50a003c41c20ce066817809c03ee283e41e00e10670334061c507e03c419c0cd05802b813c09803f81b80bc04e02480c003fac438a0fc06702b813007f037017809c049018007f8a0f9070833819a09e00f7141f20e106703340bf97438a0fe06703200be01feac6af039f6b31a035018208c02080e40398d038a0e406082bc11c08402701040730007903b01d00e206e03401400700308e00f005a02000e804c0239701fe0d4067830415e084027010407fac038a0ce042813b2e83040f2071027010407e02e011d550e282b80fc07c030013805d7e018a0c1048821009c04101eeae0e283040e204e01780a403e011ba00f8072033c1820ad04201e00e6012008803c009dac1e00ec06e03040f00410187141fc0e006603200fc0608003e41ca0e006a032018a0c104c4001fc0f107283141600ae,0x1cc51c1e1b5d1ab819c319111884183817d217521723170016c41660161415941509146413f1138d132912fa12a1123011c0116911051095103f0fe90f900f2a0eac0e1f0da10d300c890bfe0b640ada0a5a09c0094008e9081d0776071f06d5067c065705f1057104f4049d041d03de036b0305029f022c0185011f00c800570000)) else (if page < 24 then (0x8003e81e80f2071036012408a03c01c00c38a07103781a809c04901f80bc021c503c81c409c04901f00a6000f2068028812408a04101f00c0052020ba20ee062830415e04101ef141fc0af03c81c40de050027012407c010ee07203841a80cf066823809dc503c81c409c0490148046fc871410a04e01f80700317401b00c806082a012008400e00600117104001c409204101f00e00600290100046e8155438a11007e03b812008e04601e40e2050027012407e01800455403e81c40d0050024810406002d010007c023f40e2050024810407c029010004401ddac38a0dc06601e00e206f0300138093c506e034419807103781a00c204e024f6a0e2833015c0710378127b587140fe07903881840a004e024eb032e87141fc0f8070034419e0cd030813bb59abc38a0fe07001e40e206403081500a004e024c001e40d006102f01600a004101f00c0041c08d606af0e2838019e09004001e40e206c02a01400920300106b032e87141fa0cd04c81a80c004efd070835019e0cd0608267b597e82e20d4066830410007f03c81a009204502080c00410007903881b80c204902080f8060020ed46af07f03e01e00e006082000dc06402a012408a0410180083a01c08d5e0c104001fc0e206e03201840a804902281040600208003e41e00df06a03041700410180083b51abcba455504c00638a0ff07203501a00cf066824409dc08d5e5540a081780a804901f008003e01900700131b17e438a12e06a030417c0bb05901b807c03601800bc01dc504f813b8a10007803901c00d406783301900c105e02dc1600a9053829013809804a02200834104001e40e20490100064023c08d5e16008c02000c205d02c015009202000c8047901c20de06e03601a80cf06283041095502820b6028010407603701800b40400110075d0060826813202d0088036e804b018209a04c810406002d0150090023e20e406f035019e0c8062823810804ee006702b80fe06f032018009dd58e0655409704400dc06402280f806002f016808002200ec104e826411e0848003081780a004902080f80780300100066aa02000c205e028012406002000c80440099702fc0c104202000fe07d03701900bc054020808802597438a0ce03f81f40dc06102f013809201180030817809204101f00f006002000c8047141820a004e826810b0007f83901bc0d406782f81779e0c505802801220858083e41820410180083e01c00a80300104073c00cd06082e80c004101ef142000f9077839019e0cd0608106e012808c02000e206e02481140820300148080033da8d5e5d0088027010805002480c005e0200088013e41e20e406803341820afbf40a804c01040737e02200ac04e02400a003001000238a0ff07e83c01c80cf06082f8159ca0c505c02c01520a6,0x1fc01f361ec51e6e1de41d8b1d001c9d1c461bed1b6d1ae21a07196d18f1187117f3179a1727169a15f31569149b142813d21311129411c610f8107a102e0fbd0f160e550e320d250cc10c1a0b9d0b030aaa0a1d09a0093d087c084007b60729067505e8055e051504b10468041e03d5037f030e026901c2016c012d00ba00490000) else (0x6ed3439974c6a1c506081f80f807903881b809c04902080fc052010c6a1c506a02bc0f206802c013807e02900c00400118d038a0c802700fc021c08d5e16007002000fc07903901c40dc054027012408a03001076b0e283901a80cf06082f817607e03e65d0e2835019e0cc06401f009c03fe283c01aa07c027012407e010e281e40e206f0270124053cfc38a0e106a033c19a07e03e0138030010,0x4d703fc03550309023b01bb014800e4008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1545 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10491 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000008000000000200000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000002000000000000000052024000000042028000020000010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10492 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10492 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10492 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10492 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10492 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10492 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10492 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10492 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10492 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10492 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10492 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10492 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10492 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10492 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10492 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10492 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10492 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10492 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10492 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10492 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10492 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10492 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10492 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10492 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 9, refAt (1536+i.val)<10492 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1545) : refAt i<10492 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10492, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1545) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10492, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1545
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a70284401ae00d600db80368036e03e600db802c8036e00de00db80e98036e078a00db82388036e074200db804a8036e011e00db81cc8036e03ea00db80298036e08de00db83ed8036e08c200db822e8036e08b200db84c98036e177a00db850e8036e139a00db82ae8036e016600db806d80416007e010580e680416020a052b8470814ae0ede052b81fc814ae09ba052b822f814ae08c6052b8232814ae047e052b81f1814ae0a560593822b8164e150a059382478164e09260593804c8164e0072059383388164e10720593841d8164e0d0e059380f68164e0bee059383078164e03ae059385508164e169a059383898164e0dee059383bd8164e09120593807e8164e101e059382c982ed20a57046f0295c11c40a5707db0295c11840a5703990295c264c0a5709cd0295c28740a5703a10295c15740a5700b30295c00fc0a570bbd0295c23840a57023f0295c0f8c0a57076f0295c117c0a5704630295c11940a5704dd0295c0fe40a5701cd0295c036c0a5703c50295c07d40a57075d0295c1d8c0a5700390295c124c0a570a7d0295c17940a5700990295c19c40a5708390295c20ec0a5701ed0295c17dc0a57060f0295c075c0a570aa10295c2d340a5707130295c1bdc0a57077b0295c12240a5700fd0295c203c0a57059305da408fe0e22023f8387808fe08ae075c8082c11c4020b03990082c11bc020b09930082c2734020b0a1d0082c0e84020b008f0082c07cc020b00590082c1574020b00b30082c00fc020b01cd0082c0f14020b0b190082c07a4020b00db0082c02ac020b006b0082c07bc020b00950082c07d4020b00530082c1f6c020b04610082c1174020b0bbd0082c0414047f0771011fc117c047f0463011fc08fc0a570a850295c123c0a5700990295c20e40a5705f70295c28f40911023f8238808fe08de023f80e4808fe177a023f83b8808fe08be023f8588808fe13c2023f85ab808fe03e6023f802f808fe00b2023f8037808fe03ea023f802b808fe086a023f83ed808fe08c2023f84c9808fe139a023f83ae808fe0ed6023f83ac808fe006e023f82ab808fe0aa2023f822a808fe036a023f8277808fe0366023f83f6808fe0fca023f85f4808fe088a023f8490808fa020b01f30082c017c020b00590082c0254020b01cf0082c11bc020b04710082c1f6c020b04610082c1174020b09930082c2ef4020b09cd0082c14ac020b05570082c06d4020b05a90082c1794020b048f0082c116c020b010503ae416a607e205a980fa816a6021205a98419816a6020205a985c0826da020b09cd0082c07cc020b00590082c017c020b046f0082c11c4020b09930082c073c020b00950082c14ac020b05510082c06cc020b05570082c06d4020b03f10082c2784020b0b570082c0734020b006d0082c01bc020b01f50082c015c020b07db0082c1184020b045d0082c00cc020b04ef0082c1234020b03f90082c2124020b03e30082c19e4020b048f0082c1d94020b07f50082c1f64020b0be90082c03f4020b01050468414ae08de052b81f8814ae13c2052b80e4814ae08e2052b83ed814ae08c2052b822e814ae177a052b8606814ae154e052b83b5814ae0066052b8247814ae1092048c804ac023c012b0471004ac0e64012b01cf004ac11bc012b07db004ac1184012b045d004ac1164012b0993004ac2ef4012b0a1d004ac2734012b01f3004ac1ad4012b0bf1004ac2fec012b01cd004ac300c012b0c0d004ac3044012b03c5004ac02540a5701c90295c27840a570aa70295c1a240a5700330295c00dc0a5703f50295c12340a5704e70295c0f8c0a57052b02d4c01640b53005f02d4c2c640b53073102d4c07a40b5301c103ec414ae17e2052b804a814ae13c2052b8238814ae17f6052b8237814ae0fb6052b8230814ae177a052b80e4814ae154e052b801b814ae09ce052b83b5814ae1822052b80e7814ae181a052b822f814ae1806052b84e6814ae1326052b850e814ae0d6a052b8047814ae03e6052b83eb814ae0196052b82ae814ae0abe052b802e814ae0132052b8607814ae133e0a70804ac3044012b0c03004ac2fec012b0bf1004ac2734012b046f004ac11c4012b0993004ac2874012b06b5004ac023c012b07db004ac1184012b0bbd004ac07d4012b01f3004ac2384012b00950295c2a9c0a5704930295c00dc0a57070f0295c115c0a57076b0295c1d8c0a5700fb0295c14ac0b5307d702d4c032c0b5300c302d4c15740b53055f02d4c07440b53005d02d4c02640b53065b02d4c179c0b5301bf02d4c04340b53097102d4c16a4112f04b903ef414ae08de052b8238814ae0fb6052b8230814ae17f6052b85de814ae11c2052b85f8814ae012a052b8553814ae0e1e052b81f1814ae07e2052b8608814ae078a052b8601814ae039a052b8047814ae0732052b850e814ae139a052b80f9814ae00b2052b802f814ae1632052b8398814ae03d2052b80e081f62012b0c11004ac300c012b0bfb004ac0734012b09cd004ac11bc012b0471004ac264c012b0a1d004ac1ad4012b008f004ac0e64012b07db004ac1184012b045d004ac1164012b0bbd004ac07cc012b0039004ac00d4012b075d004ac1a1c012b0457004ac0fd4012b0495004ac0f8c012b00950295c1c340a5704db0295c01640a57005f0295c07a40a5707310295c07040fb1009582378025608e2009583ed8025608c20095822e8025608b2009584e68025613260095850e802560d6a009585de8025617f60095801c802560d0e009585f8802560d16009583ae802561806009581cc802561822009581e2802561596009580e780256181a0095822f8025608c6009582328025616ae009580e680256011e009580f28025603e600958065802560186009582ae802560abe0095802e80256012a052b804c814ae0a560897844b826fe092209bf800e826fe137e0c1380d382272182301cf0608c2fc418230bfb0608c30341823045f0608c118c182304650608c128418230c030608c11c41823046f0608c2d5c1821) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf0284c032c0a1303c30284c0ef40a13003f0284c169c0a1304db0284c2d5c0a1300390284c0ecc0955010580f98041603ea0105802a80416039e010582378041608e2010583ed8041608c20105822d804160926010584b38041608be0105805080416013a010584c1804160c820105844e8041602fa0105838f80416034e0105807e8196201b7006b006dc078c01b7006d006dc11c401b703a1006dc025401b70399006dc07cc01b701f5006dc015401b701cf006dc11bc01b707db006dc118401b7045d006dc287401b709cd006dc115c01b70a85006dc116c01b70493006dc259c01b70099006dc117c01b700a1006dc027401b70983006dc049401b70bff006dc227401b7017d006dc07b401b7) (ReplayFast.packedGroup 2 0x20b006b0082c01b4020b01f30082c0164020b006f0082c074c020b04710082c0e84020b00950082c023c020b03990082c07d4020b00550082c11bc020b09930082c2ef4020b0a1d0082c2734020b075d0082c1d8c020b01050284c29f40a1300990284c1a8c0a130bff0284c02cc0a13))))
def a0 : List (Nat × Nat) := [(53,0xe281f40f2071037016409c049), (74,0x38a0790388138092029), (109,0xba21c505b82b80fa079038816409c049), (130,0x5d00e282b80fa079038816409c049), (287,0xc6c0b6057027808203f), (724,0x38a0c105b82bc15208e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4930035c2c4400d704630035c179400d7006b0057c02bc018b00c5006ec03740203067f0080c19ec0203067d0080c269c020309ad0080c04f40203091102444037608e200dd823780376026a00dd81f880376177a00dd83ae80376011e00dd80f98037603ea00dd802b8037600aa00dd84c980376143a00dd84e68037609de00dd831780376158e00dd805580376017e00dd83b1803760aba00dd821b803760f4a00dd842a80376077200dd825580376076600dd81db80376076a00dd82948037603a600dd802f803760b4600dd8228803760b7200dd80dc80376023600dd808181f72018b01e50062c07ac018b00170062c0254018b046f0062c11c4018b07db0062c1184018b0bbd0062c1d74018b00390062c124c018b05e50062c02bc018b023f0062c0fc4018b08e10062c0fe4018b0b570062c0734018b09930062c2874018b09cd0062c031401bb0b0f006ec10f401bb0ac7006ec04ec01bb0763006ec03f401bb04e3006ec0c4401bb0ac301894031603ca00c580f580316002e00c5804a8031608de00c58238803160fb600c5823080316177a00c583ae80316007200c58249803160bca00c5805780316036e00c580e68031616ae00c5847080316047e00c581f88031600d600c583b78031608be00c58588803160eb200c5822a8031608c600c582328031607f200c580e780316132600c5850e80316139a00c580fa8031603e600c5803680316018a00dd806d803760c0a00dd82358037614a600dd84d680376033a00dd8570803760b5a00dd848880376118200dd827180376158a0250806dc182401b706dd006dc1f9401b7007d0317403160cfa00c58236803160c5e00c583028031600fa06dc8057c11c4015f0bbd0057c1dbc015f045f0057c118c015f04650057c1284015f061d0057c11bc015f07db0057c1184015f023f0057c0fc4015f08e10057c0fe4015f075d0057c00e4015f0b570057c0734015f01f50057c07cc015f00530057c0154015f04350057c073c015f09930057c2874015f09cd0057c1dac015f0c050057c0444015f00af0062c076c018b00c5006dc0c0401b7046d006dc0c2c01b70691006dc111401b705cd006dc181401b70bcb006dc1f9c01b7080d006dc134c01b701e3006dc04e4139100c5823780316022200c581f88031607c600c581fc8031608e200c580fa80316018a00db809c8036e034600db817f8036e061200db84b78036e088a080c8062c11bc018b03f10062c0fe4018b0bbd0062c04ec018b064d0062c03ec018b0ac30062c2b4c018b02ff0062c111412d500af8237802be07f200af85de802be087a00af809d802be0c9a00af807f802be062200af856180c4a00d7046f0035c0fe400d70bbd0035c019c00d700630035c1dac00d7043d0035c044400d7013b0035c193400d700ff0035c0c4400d70ac301894005e012a001780478005e08e2001781cc8005e03d6001780f28005e039e001782378005e0fb6001782308005e1326001785de8005e143a001784e68005e03ea001780f98005e0742001780358005e0fae001780638005e0196001780628005e007e001780e68005e002e00af8470802be047e00af81fc802be09ba00af81f1802be07e200af80578036e0eba00db801c8036e092600db853e8036e0bca00db80e38036e013200db83518036e17fe00db80338036e03da00db83b58036e106a00db85a68036e022200db80e28036e0b1e00db83f58036e0ae200db820e8036e037e074c8057c005c015f04710057c0e64015f046f0057c264c015f09cd0057c2874015f03a10057c01ac015f07d70057c031c015f003f0057c0374015f00c50057c032c015f00950057c023c015f07db0057c1184015f045d0057c07cc015f04570057c2a14015f04930057c0264015f06a30057c1944015f00670057c19b417f9001782388005e0732001782378005e1326001784e68005e143a001781d08005e00d6001783eb8005e018e0017801f8005e01960017804a8005e011e001783ed8005e08c20017822e8005e177a001780e48005e13c2001785b68005e002e00af822b802be150a00af8247802be08b600af8351802be07e600af8084802be08be00af8033802be154e00af801b802be006600af8273802be091a00af8080802be0b5200af8538802be16fe00af81eb82a02002f09e1000bc11c4002f0399000bc11bc002f0993000bc2734002f0a1d000bc0e84002f006b000bc1f5c002f00c7000bc00fc002f00cb000bc02fc002f0095000bc023c002f0bbd000bc1d74002f076b000bc019c002f055d000bc1a8c002f01e3000bc0414002f0763000bc1b4c002f0001000bc005c10c5006b8238801ae0742006b804a801ae011e006b81cc801ae03e6006b80fa801ae00ae006b802a801ae039e006b8237801ae0fb6006b8230801ae08ba006b84c9801ae177a006b850e801ae139a006b8037801ae00b2006b8036801ae00be006b8035802be03c600af806d802be039200af84f0802be015e04db853e8136e150a04db822d8136e0eba04db83b18136e0ed604db822f8136e08c604db80828136e007e04db80208136e016604db80638136e0aae04db821b8136e09b6050980da8142609de050981dc814260766050984d381426113a0509838f814260dee050983bd8142617e604888082c11c4020b046f0082c29f4020b045b0082c117c020b0bbd0082c1f6c020b04610082c1174020b0a850082c1d74020b01f50082c0734020b0b6d0082c00dc020b00330082c1254020b048d0082c2a34020b05db0082c0424020b0a710555402be074200af8047802be073200af84c9802be013200af8351802be17fe00af8059802be015e01058065804160786010581de80416007e010582d38041609b6010585ab80416076604aa806dc07cc01b70059006dc11c401b703a1006dc025401b7008f006dc0e6401b7046f006dc1f6c01b70461006dc117401b70993006dc287401b709cd006dc041401b70457006dc2a1401b700db0284c1a8c0a1307110284c02cc007d) (ReplayFast.packedGroup 3 0x670057c2ee4015f062f0057c1574015f04370057c1d8c015f0a730057c269c015f03b90057c02bc018b09a50062c23cc018b09a90062c0284093500af850e802be08e200af83d2802be03ea00af80f9802be00a600af802a802be086a00af8237802be132600af84e6802be0bba00af833f802be0cf600af82e8802be08be00af809e802be17a600af8231802be17a200af8036802be17ae00af8232802be0a5200af853c802be076607888035c2ef400d7075d0035c005c00d700950035c07ac00d701e50035c10d400d7046f0035c11c400d707db0035c118400d701f50035c07cc00d701cd0035c2d5c00d708e10035c1dbc00d7023f0035c00e400d700370035c0f8c00d7045f0035c0fc400d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc58340803160e3200c58392803160be200c582f1803160bd200c582368031613ae0bc28057c2874015f008f0057c11c4015f03990057c11bc015f09930057c2734015f039d0057c01ac015f003f0057c031c015f07a50057c02cc015f004d0057c011c015f00410057c2ef4015f075d0057c005c015f01f30057c07d4015f00570057c0154015f) (ReplayFast.packedGroup 0 0xc580f98031603ea00c5802a80316086a00c583f28031616aa))))
def a1 : List (Nat × Nat) := [(11,0x38a07d03c81c409c049), (53,0x5d00e282b80f2071027012407e02d), (87,0x5d00e282b80f2071027012405a011), (98,0xba057e2aa871412207e035019809c049), (109,0xe046af2bf02000c2058028012408a030016808003e011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf8237802be0fb600af84c9802be143a00af84e6802be03ea00af80f9802be0aba00af8059802be015600af837d802be007e00af80e9802be00de00af802f802be073e00af81cd802be0ec600af83ad802be0ff200af8246802be07ea00af81f0802be11ce00af827b802be0b4600af81ea802be0fbe00af82d0802be0ed600af80078155a00d7045f0035c118c00d704650035c11c400d700390035c005c00d7008f0035c0e6400d701f30035c07d400d700550035c073c00d7046f0035c1f6c00d709930035c287400d709cd0035c028400d7009d0035c260c00d706cf0035c190400d706170035c1bdc00d7046b0035c244400d70a250035c26b400d7089d0035c123400d700630035c01b400d70bd70035c01e400d700770035c0e6c00d70b430035c00fc00d700c703d240056177a001583ae80056012a001580478005608e2001581cc8005603d6001580f28005603e6001580fa8005600aa001580e78005608de001583ed8005608c2001584c980056143a001584e680056073a0015803580056007e001580218005601120015805980056018e00158057800560ed60015800a8046e0926011b82ee8046e0bca011b822f8046e07e6011b80888046e01ba011b82ae8046e086e011b81dc8046e023601bf80e9806fe00de01bf83b1806fe01f601bf8077806fe0e8e01bf8519806fe07d6074c808dc118c02370465008dc287402370471008dc1e940237046f008dc264c023701f3008dc14a4023703b3008dc1e2402370641008dc1b7402370489008dc2bc4113900dd823780376022200dd81f98037608e200dd81cc8037603d600dd80e780376132600dd850e8037603ea00dd80f98037603a200dd802e8037600b200dd82b48037609e600dd83b18037601f600dd807780376102e00dd825c80376146600dd84c280ff2002b00af000ac1dac002b0a1d000ac023c002b0471000ac0e64002b046f000ac264c002b09cd000ac0e74002b006b000ac00fc002b00c7000ac1e94002b00b3000ac0224002b004d000ac011c002b0bbd000ac1d74002b01f3000ac07d4002b0057000ac014c002b0055000ac005401bb0625006ec295c01bb04e1006ec037402370af1008dc040c02370763008dc046c037f01d100dfc018c037f005900dfc14a4037f01e900dfc0674037f055f00dfc299c037f082100dfc1564037f009700dfc2274037f002500dfc0414037f01b905414067615e2019d80f28067603e6019d80fa8067600aa019d821a806760146019d805080676013a019d845d806760f76019d835780676095a019d839282f0a0237046f008dc03ec023703f5008dc2bc40237008f008dc0794023701f3008dc07d402370055008dc10d402370a1d008dc27340237055d008dc028c023700a1008dc02740237011b00cec074c033b006d00cec168c033b07bb00cec22ec033b06af00cec12b4033b072500cec275c1785011b82378046e01f6011b81fa8046e15e2011b850e8046e011e011b82388046e0f4a011b80f28046e03ea011b80f98046e00a6011b802a8046e086a011b84c98046e0a52011b80828046e0372011b81d38046e0b96011b824e8046e10be011b83dd8046e1176011b83578046e095a011b83928046e13ae0bc28082c156c020b05630082c0ec4020b03a5024e4040e011e010381cc8040e007e010380638040e0f4a010380598040e0086010380378040e10fa010385a98040e0722010382798040e0b0e010383c18040e00ba010381d38040e0aba010380518040e01420103804e8040e09320596806ec02bc01bb076b006ec287401bb008f006ec11c401bb0399006ec11bc01bb0993006ec273401bb039d006ec01ac01bb003f006ec031c01bb07a5006ec245c01bb00b3006ec010c01bb0bbd006ec1d7401bb01f3006ec03740207005d0081c0164020700c50081c15a4020704f303b1403760bc600dd800b80376011e00dd80fa8037603e600dd80298037600aa00dd82378037608e200dd84c980376143a00dd84e6803760aba00dd825880376014200dd804e803760ea200dd830a80376144a00dd849e8037614f200dd803682f5a018b046f0062c03ec018b04350062c2ac4018b05cd0062c1114018b05e30062c005c018b00950062c023c018b04710062c0e64018b01eb0062c0794018b01f30062c07d4018b00550062c073c018b0a1d0062c2734018b01d10062c018c018b00590062c2614018b05690062c0b44018b02cb0062c079c018b03fb0062c2894018b01770062c06ac018b06cf0062c150c018b01e102af4005608e2001581cc8005608de001584c980056139a0015850e80056073a0015801f80056018e0015802180056012a001580478005603d6001580f280056086a001580e78005603e6001584d380056002a00c580e88031600ba00c580318031600b200c582b48031609e600c583b18031601f600c5806280376091200dd845e80376156200dd85898037608c600dd84c28037608be00dd822d81792018b046f0062c03ec018b03f50062c07d4018b0af10062c1d94018b01110062c03bc018b08170062c28cc1311001584d38005608e2001581cc8005608de001584c980056139a0015850e80056073a0015801f80056018e001580598005600a2001580268005600960015802180056177a001583ae80056012a0015804780056039e001580f9800560aba0015821b8005603c6001580518005601420015804e8005603c2001580628005608aa001583ac8005606ea001581bc8005606f6001583d3800560ade001580da8005603660015806e800560ec6001580378005610fa001585a9800560722001582798005603d2001582c3800560f06001580d88005603720015800a8040e0e6a010384b68040e15060103838f8040e02c20982806ec07cc01bb01f5006ec015401bb0435006ec11bc01bb0101006ec1ac401bb02a5006ec04f401bb05cd006e4040601f6010180888040601de0516806ec11bc01bb00fb006ec07d401bb0445006ec218401bb08d9006ec05840a75) (ReplayFast.packedGroup 3 0x1585de80056143a001584e6800560eba0015800a801ae14fa006b822d801ae0926006b822f801ae0072006b8035802be179a00af80578040e00ce0103802c8040e0ed60103837d8040e02360103801f8040e0086010380268040e018e010382548040e01ba01038081806fe0bb601bf83b1806fe021a01bf807d806fe018a01bf847e806fe0c66081c808dc118c02370465008dc1284023701cf008dc11bc02370471008dc264c02370a1d008dc07cc0237038b008dc0e3402370a95008dc0e7c0237066b008dc2bc40237075b008dc1fe402370763008dc18cc0237048b008dc0f840237071f008dc18140237073d0235402be177a00af83ae802be00d600af8238802be007200af8047802be0732))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46f0035c11c400d707db0035c118400d7045d0035c005400d7048f0035c044400d700c70035c02cc00d701d10035c115c00d704930035c07d400d700fb0035c031400d700ef0035c26440a310015800b80056012a001580478005608e2001581cc8005603ca001580f98005603ea0015802a8005608de001583ed8005608c20015822e800561326) (ReplayFast.packedGroup 0 0x35c025400d7))))
def a2 : List (Nat × Nat) := [(10,0x174038a0ae03c81c409c049), (53,0x38a1410570264122079038814409c049), (110,0x2e807142f011807802a4122079034014409c049), (128,0x1820a904c824411c08c), (130,0x23c07703901a80cc06402a00f804402000f805802400e), (206,0x7141a00cf05702440e206f030013809202f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa184f080286011e00a181cc8028603ca00a180f98028600a600a1802a80286039e00a184c980286143a00a184e680286013a00a184b280286152e00a18236802860e3e00a18389802860ef600a1851e8028606d200a18302802860fc600a1853080286039a00a1858f8028617e600a1824a80286007e00a185ea80286091600a18063802860f3600a18036813b2013b0463004ec11bc013b03fb004ec11c4013b0399004ec10d4013b07db004ec264c013b0bbd004ec2874013b09cd004ec07d4013b0127004ec2894013b01a3004ec01ac013b0ab1004ec22ac013b0489004ec2b4c013b085b004ec18cc013b04e3004ec0764013b006d004ec2b84013b0777004ec19bc013b0b65004ec079c013b04eb004ec2a7c09bd006b8237801ae0346006b8488801ae1706006b851b801ae088a0a2e800ac005c002b0095000ac023c002b01e5000ac07d4002b01f3000ac014c002b0055000ac073c002b046f000ac11c4002b07db000ac1184002b045d000ac264c002b0a1d000ac2734002b00150035c115c00d70a850035c116c00d704930035c071c00d7039d0035c117c00d704630035c119400d7006b004ec028c013b00a1004ec0274015f09830057c1b3c015f06170057c1904015f046b0057c294c015f06f70057c1dec015f03fb0057c2894015f08b30057c25ac015f089d0057c0734015f01210057c1254015f00630057c01b4015f0bd70057c1dd4015f048d0057c219c015f004f0057c0f0c015f03af0057c1c8c015f078902ea401ae002a006b822b801ae08b6006b822f801ae08e2006b8237801ae0fb6006b8230801ae08ba006b804a801ae150a006b81ce801ae038e006b8249801ae002e006b8047801ae0732006b80f2801ae086a006b80e7801ae08b2006b84c9801ae177a006b850e801ae139a006b80fa801ae03e6006b8035802be0aba00af8059802be015600af801f802be039a00af85ab802be007200af8057803160d1600c5808180316018a011b85588046e0516011b86038046e027e0b828062c005c018b00150062c11bc018b04710062c1f6c018b04610062c115c018b04930062c01ac018b008f0062c2874018b09cd0062c1574018b00ab0062c0e64018b09930062c1174018b00950062c2a14018b039d0062c02cc018b003f0062c00e4018b04590062c2ef4018b00af0062c1a2c018b01030062c2d5c018b01f30062c07d4018b00570062c04f4018b05cd0062c031402370acd008dc1da402370a2503b34040e03e6010380fa8040e00ae0103821a8040e08de010382388040e0fb6010382308040e08ba010385de8040e0512010383fd8040e0b9a0acc8057c11bc015f04710057c1f6c015f04610057c2ef4015f03990057c264c015f09cd0057c2874015f045d0057c0254015f00150057c2a14015f039d0057c023c015f006b0057c1574015f00b30057c00fc015f08e10057c0fe4015f04570057c124c015f00390057c2d5c015f01cd0057c123c015f00170057c0794015f01b70057c3014015f00c50057c10fc015f00af0081c291c020700ff014c4031608de00c58238803160fb600c5823080316177a00c581cc80316132600c584e680316143a00c5822e80316012a00c5800a80316150a00c581ce80316011e00c58035803160aba00c5805980316007e00c584708031616ae00c580e680316019600c583d280316016a00c5822b8031608b600c5822f8031608c600c5823280316092600c5800b8031603ea00c580f98031600a600c5802a8031603b600c5803680316158200c5860580316091200c583bd80316181206048057c11bc015f01110057c0fe4015f03f30057c2ef4015f043f0057c291c015f064d0057c03fc015f0ae1014d401ae08de006b804a801ae08e2006b83ed801ae08c2006b822e801ae002a006b8247801ae07e6006b8542801ae073a006b822b801ae0926006b800b801ae0732006b822c801ae1326006b85de801ae143a006b84e6801ae00ce006b8031801ae00d600af801f802be039a00af85ab802be11c200af801c802be07f200af821f802be0d1600af8088802be148e00af8326802be01fe00af814c802be1586029a8035c07cc00d700590035c019c00d7005d0035c11bc00d704710035c1f6c00d704610035c005400d704570035c124c00d7008f0035c0e6400d7045d0035c116400d709930035c2ef400d70a1d0035c010c00d700c70035c15a400d704f30035c02bc00d700390035c1a2c00d7006b0343402be03e600af802c802be008600af802e802be08de00af8238802be132600af8047802be143a00af81cc802be018e00af82b4802be09e600af80f3802be0f4a00af848b802be0fb600af8230802be08ba00af804a802be002a00af8542802be139a00af8059802be0abe00af804b802be0a5200af8026802be00c600af8033802be08ae00af822d802be08be00af8231802be08ca00af8250802be0c3a00af800b802be039e00af822c802be015e00c5834480316018a010382698040e09160103838f8040e0dee010385e98040e106e0103805b8040e180204888062c0784018b06050062c1364018b046b0062c02dc018b07c90062c11b4018b08df0510402be03e600af802c802be008600af802e802be08de00af8238802be132600af8047802be143a00af81cc802be018e00af82b4802be09e600af83d2802be122e00af83ed802be08c200af822e802be012a00af800a802be150a00af84e6802be016600af82af802be012e00af8026802be00c600af822b802be08b600af822f802be08c600af8232802be094200af8249802be03ea00af802b802be00aa00af822c802be177a00af8035802be0d0e00af80578031615e200c58245803160d0a00c582708184a015f0a1d0057c023c015f04710057c1e94015f09170057c0054015f04570057c116c015f045f0057c118c015f046f0057c1f6c015f04610057c124c015f01f30057c07d4015f00550057c10d4015f0ab10057c22ac015f04890057c2b3c015f04d30057c1b0404b5) (ReplayFast.packedGroup 3 0x9d80f98027603ea009d802a80276039e009d82378027608e2009d83ed8027608c2009d822e8027608ae009d85428027617ee009d82478027608b6009d80e38027607e6009d80848027608be009d82318027608ca009d805780276013a00a180508031612ca00c5854b80316013600c5804f803160da200c5838f803160e2600c583bd8031617ba00c583f18031617e6089c8057c11bc015f01f50057c07cc015f0b6b0057c04fc015f07490057c26c4015f012704a04028608ae00a1822d8028608be00a182318028608ca00a1825080286002a00a1823780286012a00a18238802860fb600a182308028608ba00a1824780286021200a181f980286150a00a180e38028603ea00a180f18028617ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76b0050c11bc014303fb0050c023c014304710050c0e64014307db0050c264c01430a1d0050c2734014308d70050c28f4014301cd0050c047c0143012d0050c228c0143003f0050c02cc014300c70050c2ee4014304370050c1d8c014301e10050c0ee401430bd30050c150c014301e703544027603c6009d800a80276012a009d80478027603ca) (ReplayFast.packedGroup 0 0x50c073c0143071f0050c0054014309e10050c02740143))))
def a3 : List (Nat × Nat) := [(10,0x38a0ae03c81c409c049), (53,0x38a0ff07e83c01dc0d406782f815804e), (78,0x5d10e283f40f2071037814009c049), (80,0x6b032e87141fa0dc06782a40f2071037814009c049), (87,0x32e87141aa0af05481c40de04e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa10035c027400d700150035c278400d700170035c025400d7008f0035c079400d701f50035c07cc00d700530035c073c00d7046f0035c11c400d709930035c287400d709cd0035c07c400d701270035c289400d701a30035c065400d708b10035c02a400d70bcd0035c02bc00d7055d0035c019c00d704f10035c080c00d708d70035402be011e00af81cc802be0fb600af84c9802be016600af805a802be019600af83d2802be181600af8302802be007e00af81c6802be073a00af81cd802be0b7a00af853e802be03d200af822d802be14ba048c8054c28940153046f0054c0fec01530bbd0054c11c4015301f50054c07cc01530b6d0054c2ab4015301030054c11140153013f060340286013a00a1800a8028613c200a180478028608e200a181cc8028603d600a180f280286086a00a180e78028608de00a184c980286177a00a1850e80286139a00a180fa8028603e600a1854a80286156200a1822280286027a00a182e680286014200a98093802a6144a00a980d1802a615a600a98490802a60f6a00a9842d802a615ba00a982ae802a603b200a98561802a6016600a9843a802a6064a00a9801f802a60066028c8050c178c01430a950050c02740143046f0050c0fec014300150050c2784014301c90050c02540143008f0050c11c4014303990050c07ac014301e50050c07d4014301f30050c014c014300550050c264c01430a1d0050c2734014300a10054c019c0153055d0054c02cc0153003f0054c073401530b570054c11b40153079f0054c0b4c01530bcb0054c0fcc015301090054c06ac027500a180f98028603ea00a1823780286086a00a1855880286027a00a1854a8028608e200a181cc8028600a600a1802a80286039e00a183ed8028608c200a184c980286177a00a1850e80286139a00a18553802860ed600a181148028608ae00a185ab8028608b600a1801f8028608be00a180728028608c600a18590802860fa20488804ec0054013b09e1004ec0254013b01e5004ec07cc013b01f5004ec0154013b01cf004ec11bc013b0471004ec1f6c013b0461004ec1174013b009d0050c019c0143076b0050c115c0143048f0050c116c0143045f0050c118c014300af0050c0284015307b50054c1b8401530a2501144028613c200a18033802860ed600a1822b8028608b600a1822f80286015200a180318028603a200a180f18028603e600a180fa8028600aa00a1850e8028614a200a1848d80286144a00a184b2802860e2600a183f18251a013b046f004ec0fec013b0015004ec2784013b0095004ec0794013b01f3004ec07d4013b0055004ec10d4013b01cf004ec2ef4013b0471004ec02740143076b0050c0284020f0b6b0083c04fc020f013d0083c100c020f04050083c2ac4020f01030083c2dec020f009b0083c027c020f06b10083c235c020f09410083c04b41489010380938040e147e0b828050c0274014301e30050c00540143046f0050c0284020701270081c068c020700c50081c2444020708530081c28dc0207044505174031608de00c580938031613c200c583b580316177a00c583ae80316086a00c585588031615c60ad28050c0054014309e10050c02740143076b0050c2ef40143075d0050c078c014301c90050c02540143008f0050c07ac014301e50050c07cc014301f50050c0154014304350050c073c0143046f0050c11c4014309930050c2874014309cd0050c2594014300c50050c028402070ab10081c2a5c02070b130081c117c0207045b0081c29f4020705e50081c071c020701090081c041c020700410081c031c02070bb90081c040c0237062f008dc1d8c0237005f008dc1fbc02370adb008dc14a402370943008dc02ec0e350107822f8041e152a010783ae8041e0732010784c98041e007e0107832e8041e039a010785ab8041e13be010783b88041e0fde010785558041e158e07628081c1dac020700410081c2ee402070b850081c1544020707630081c05ec020701b303274031603e600c580fa8031600aa00c584b280316002a00c584f0803160ed600c585de803160eba00c5804a80316011e00c5821a80316039e00c582378031608e200c584c980316143a00c584e680316088a00c5821180316083e00c585bb803160ef600c585ab80316013600c5804f8031608be00c583588031608b600c581f980316021200c585c0803160efa00c5853e80316038200c582ef80316073a00c5805d8233a014300150050c27840143009d0050c1dac01430bbd0050c1d74014301e30050c0254014301eb0050c0794014301cf0050c11bc014301f50050c0284018b045f0062c116c018b05e50062c0fcc018b01090062c0314020703fd0081c0f34020703d103a64031608e200c5804a8031608de00c5822d8031614fa00c581ce803160bca00c581fd80316002a00c580e480316011e00c581cc80316132600c5850e80316139a00c580fa803160b9a00c583f180316128200c585f98031611b200c580e680316025a00c5838d80316007e00c5802080316016600c58063803160c5e00c5821b8031603c200c582a18031603ce00c58354803160cae075e8050c07cc014301f50050c0154014309650050c2ef40143009d0050c1d74014301e30050c0054014300950050c023c014300530050c073c0143046f0050c11c4014307db0050c11840143045d0050c264c01430a1d0050c2734014304630050c1c7c014307130050c1194014307e30050c2fcc014308d90050c0284018b01030062c01b4018b0bd90062c0314020f06050083c176c020f0a790083c041c0237054f008dc2f5c02370a6105b24040e0942010380478040e0fb6010382308040e08ba010384c98040e0916010384138040e05ae010383028040e0136010385e782962018b00150062c2784018b076b0062c2ef4018b075d0062c07d4018b01f30062c014c018b00550062c11bc018b04710062c264c018b0a1d0062c2734018b006d0062c2f64018b06050062c268c018b06dd0062c01f40c5d) (ReplayFast.packedGroup 3 0x7db0065c11840197045d0065c07d4019701f30065c18cc019700af0065c1574019700b30065c1bec0197003f0065c074c0197006f0065c017c0197039d0065c0e7c0197039b0065c29f401970a850065c1d6c0197045b0065c1d8c019704f70065c117c0197048d0065c0f340197077b0065c047c0197094105f6402be002a00af84f0802be012a00af8238802be073200af821a802be08de00af83ed802be08c200af822e802be132600af850e802be139a00af80f9802be00ce00af802c802be0ed600af8101802be14a200af810a802be08ae00af8542802be021200af8222802be0b9a00af822d802be073a00af804b802be14c200af822f802be007e00af844e802be09ce00af8063813b200d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10780598041e0df60107801f8041e03a6010780378041e073a010781cf8041e150a010783ad8041e0ff2010783b18041e07c2010780bc8041e0f96010784258041e07ea010784958146a019709cd0065c11bc019704710065c264c01970a1d0065c027401970bcd0065c0284019700150065c2784019700950065c023c019703990065c073c0197) (ReplayFast.packedGroup 0 0x10780d58041e0732010783ed8041e08c20107822e8041e1326))))
def a4 : List (Nat × Nat) := [(53,0x7141fe0fd03c81c409c049), (78,0x7141fa07903881bc09c049), (80,0x7141fa0ce03c81c409c049), (84,0x38a0ff07e83c019e0c805781f009c03f), (87,0x38a0e006781e40e2060028813809203e), (98,0x2e807141fe0ee06702bc09c049), (101,0xe283f41c0079038813809203e), (129,0x1c507f83f41e00e4067830415e084), (131,0x5c41fc0fd070831418209e04001e40d004902080f8060028)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb850e8032e139a00cb804e8032e0ed600cb84f08032e0ba200cb82708032e014200cb80588032e181a00af8533802be0ab200af80138185a014303690050c2c7c0143055d0050c19440143008b03cd4027606d2009d858f802760c5e009d8055802760ca2009d831881e6a00d705e30035c005400d701e50035c11bc00d704710035c264c00d70bbd0035c273400d707ff0035c11cc00d7034f0035c0a4400d706050035c134c00d704890035c118c00d7045f0035c116c00d7008f0035c025400d7006b004ec1b5414f90095822f8025608b60095822b802561346009583028025609a6009580f98025603ea0095802a80256039e009582378025608e2009584c980256177a0095850e80256139a009583b7802560072009585b880256002e0aa48047c0054011f04730047c1814011f04d30047c1224011f04630047c117c011f045b0047c115c011f05e30047c227c011f04a10047c07cc011f01f50047c0154011f01e30047c13a4011f06d10047c0c1c011f00c501a8401ae002a006b80f2801ae08de006b8238801ae1326006b84e6801ae0ffe006b8239801ae0bc6006b8302801ae09a6006b8244801ae08c6006b822f801ae08b6006b822b801ae1346006b844f801ae177a006b8148801ae069e006b8250801ae03e6006b80fa801ae00ae006b802a801ae143a006b804c801ae002e006b83b5801ae13c2006b82e8801ae09d2006b8270801ae0ca2006b8058801ae14ce006b82ac801ae004e0616800bc0264002f0be7000bc18bc002f008b000bc00a4002f00ab000bc0354002f0617000bc19b40ca1001582378005608e2001584c980056177a0015850e80056139a001581cc80056012a0015800b80056002a006b84f0801ae00d6008f82358023e0c0a008f82698023e013a008f80508023e011e00af854a802be0bc600af8113802be052600af8168802be091200af801f802be00ce00af846b802be08c600af8020802be05d600af822f802be0c5e00af822d802be08ae09a28050c0274014300170050c01ac0143046b0050c1814014304d30050c0054014309e10050c0254014304710050c0e64014304350050c073c0143046f0050c264c01430bbd0050c2874014309cd0050c17a40143021b0050c0a24014302c70050c1c7c014300670050c235c0143045f0050c0b8c0143045b0050c0e74014304570050c00fc014309a30050c01040c5d008f804e8023e002e008f80358023e08d6008f83028023e002a008f804a8023e011e00a180f98028603ea00a1802b8028608de00a1823880286132600a185de80286143a00a184e680286088a00a1809e802860b9a00a18484802860fc600a185f980286014200af80578032e00da00cb85eb8032e01960107849f8041e0bca0107813b8041e08b60107803c8041e00ee010784668117a019704450065c0054019705cd0065c1f8c019701f30065c07d40197013d0065c2424019704710065c273401970a1d0065c11bc019709930065c2fcc019700a10065c0274019700570065c0254019700170065c01ac019700af0065c01b40197008f0065c2f5c019701d90065c253c01970bcd0065c0154019705eb0065c11ac019706050065c134c019701c90065c0e64019701eb0065c2ef40197011f0065c049c019701230065c04a401970bdb0065c2fd40197045f0065c1784019709d50065c116c0197071b0065c00fc019704570065c013c019700510065c02240197075d0065c1bc4019706670348402be0fc600af84f0802be08de00af8238802be132600af85de802be143a00af84e6802be053200af816a802be045e00af83fe802be11ae00af84a0802be0b5200af8277802be05e200af808f802be063e00af8194802be1766065c8050c02740143006300574027600d6009d800a8027613c2009d800b80276012a009d80f280276086a009d823780276039a009d85b680276013a00a18065802860fc600a180ca802860142010780338041e00c6010786028041e0436010781178041e088a0bf28065c11ac019706050065c134c019709e10065c10d401970bbd0065c11bc01970ab10065c089c019702930065c22f401970ad30065c248415c500a182378028616da00a18235802860c0a00a1826980286086a00a180e780286177a00a18238802860fc600a180508032e051200cb81638032e0e3e00cb801b8032e0b5200cb822f8177a014304350050c0274014301950050c11bc01430b6d0050c1f8c014301cd0050c11ac014306050050c2784014304710050c1f6c014304610050c1174014309930050c2ef401430a1d0050c2734014301f50050c07cc014304450050c04f401430bf30050c24e40143093f0050c2c54014302770050c081c014305db0050c2004014302d50050c118c0143062f0050c01b4014304650050c01f40db9009d82378027616da009d82388027616ae009d80e68027605ba009d819d8027606a6009d82228250200d700150035c278400d700950035c023c00d704350035c073c00d7046f0035c11c400d707db0035c118400d7045d0035c264c00d70bbd0035c287400d709cd0035c027400d700a10035c01ac019700cb0083c0734020f0b570083c2db4020f0107008dc019c02370b7b008dc157402370445008dc02ac02370939008dc24fc02370679008dc09e40237062f02ed4041e043a010781048041e088a09408065c01ac019700a10065c02740197046f0065c0fec019700150065c2784019700950065c023c019704710065c0e64019701f50065c07cc019700530065c073c019707db0065c11840197045d0065c1164019709930065c2ef401970a1d0065c2734019700cb0083c06ac020f0107008dc15740237055f008dc017402370067008dc0164023701e1008dc1dac02370457008dc2a140237045b008dc0e740237045f008dc00fc02370045008dc010c023700c7008dc15a402370391008dc079c023704f3008dc150c02370689008dc075c02370403008dc05dc0237090d008dc05e402370979008dc287c0bdd) (ReplayFast.packedGroup 4 0x9cd0083c0794020f0b2b0083c1114020f09fb0083c1734020f01f30083c04f4020f05e30083c2a54020f00550083c264c020f0bbd0083c2874020f09650083c1d44020f009b0083c027c020f08190083c2784020f04b30083c117c020f07f10083c116c020f0ba50083c115c020f0a7d0083c1794020f07630083c1d74020f076b0083c0424020f0107008dc2d5402370455008dc1d6402370379008dc046c02f7017900bdc16a402f7091d00bdc0aa402f7011f00bdc19a40bc1017980da805e6174e017983bf81d6a02370379008dc0dd402370993008dc010402370029008dc00fc023708f5008dc15bc023701b3058e4041e14ae010783178041e00820107806f8041e00fa0107832e8041e1336010782bf8041e0bf20107824c816520197046f0065c01ac019703fb0065c178c019704a10065c07cc019701f50065c0154019704710065c264c01970bbd0065c2874019709cd0065c18140197089f0065c134c019704890065c118c0197045f0065c116c019704570065c29f4019705e50065c1d74019709a30065c0fcc019700cb0083c13a4020f06d10083c023c020f05dd0083c1ee4020f0b950083c2784020f01090083c1e7c020f02290083c04ec020f062f0083c1c6c020f0041032e4032e0bc600cb83028032e09a600cb82448032e08c600cb822f8032e08b600cb822b8032e134600cb85de8032e0eba00cb80f98032e03ea00cb802b8032e00aa00cb80e78032e08de00cb82388032e1326))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcb0083c0054020f04730083c1ee4020f046d0083c2d5c020f006b0083c10cc020f03fb0083c07d4020f04350083c2ac4020f01ef0083c12d4020f04df0083c07b4020f) (ReplayFast.packedGroup 0 0x20f04710083c11bc020f))))
def a5 : List (Nat × Nat) := [(10,0x1c503c81c409c049), (11,0x3b51abcaa808003e81c40c80500248114082030016808003e011), (53,0x7141f80ce038814009c049), (71,0x7141f00ce03881bc09c049), (74,0x1da8d5e65c0e281f40e2050027012407e01f), (78,0xed46af2aa02000e206e028012408a030016808003e011), (80,0x1da8d5e17004001c40dc050024811406002d), (87,0x3b51abcaa812e037019007c03001780b401c004), (101,0x3b5071419c0710280138092028), (131,0xe283380e206f0280138092028), (188,0xba0110060826411e084024810405a011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45b00cac117c032b046300cac1194032b04a100cac11cc032b089f00cac13a4032b060500cac1824032b060b00cac1f6c032b046100cac1174032b045900cac0074032b075500cac07f4032b045500cac019c032b07e500cac2b34032b061100cac00b4032b00ab00cac02bc032b065f05424007608ae001d822d8007608be001d82318007608ca001d82508007608e6001d844f8007609d2001d81b480076163e001d83ed8007608c2001d822e800761326001d80ca8007614aa001d827080076040e001d801f80076009a001d805980076015e001d82bb800760ab2001d832880076150a001d800e80826077605fa8103c1f6c040f04610103c1174040f04590103c0e74040f039f0103c0e84040f04910103c1a34040f083f023a406560fb6019582308065608ba019584c98065600ce01958007806560d860195801f80656073a019585428065617d6065e8047c01ac011f04450047c07cc011f01f50047c04f4011f05cd0047c06fc011f091b0047c0574011f0af10047c0054011f046f0047c11c4011f09930047c2ef4011f0a1d0047c2734011f075d0047c1dac011f01950047c023c040f03fb0103c06ac040f0bd10103c2d24040f05cf0103c1d8c040f075b0103c074c040f04bf0103c1bcc040f0043001f4023e08de008f82388023e177a008f800a8023e00d6008f82228023e03e6008f80fa8023e027a008f82e68023e037e008f83ae8023e032a008f85788023e0ed6008f802a8023e143a008f84e68023e011e01068101c019c040709930101c027404070a7d0101c2fac0cbd0195801c80652037f090900dfc1f8c17e5019585ab80656039a0195848d806560fb6019582308065611c20195818c80656034e0b988083c1734020f04450083c11bc020f04710083c264c020f0a1d0083c2734020f06530083c00fc020f04750083c0e74020f039b0083c2404020f02f50083c0cac020f061d0083c235c020f08e30083c1284020f02d90083c2c2c062d008f83ed8023e08c2008f84c98023e0082008f80598023e011e01078083806560d860195832880656036a019580078065617e60195848480656062e019582498065601320a7c8083c264c020f01e30083c2fcc020f01b50083c1f8c020f06d30083c1d8c020f09070083c05e4020f01a70083c259c14f9008f80598023e0082008f80338023e0cbe008f83ce8023e03c6008f80da82fca00d700150035c079400d701f30035c07d400d700570035c015400d704350035c073c00d7046f0035c11c400d709930035c2ef400d70a1d0035c273400d70a950035c178c00d70ab10035c128400d704450035c173400d7006b0047c0744011f005d0047c019c011f00630047c016c011f00cb0047c1224011f04630047c117c011f045b0047c3034011f04570047c1d74011f076b0047c2784011f05d10047c041c011f048b0047c2cac011f00ff0047c11cc011f008f00cac268c032b04e100cac0654037f003f00dfc0124037f004d00dfc02cc037f00af00dfc1564037f0a7d00dfc266410d5019581cb8065615be019584c280962020f09cd0083c0794020f00150083c11bc020f04350083c2ac4020f006b0083c018c020f00cb0083c019c020f04890083c118c020f045f0083c116c020f04570083c1dac020f09e10083c1744020f0bbd0083c1d74020f01cf0083c3034020f05e30083c1284020f04670083c2a54020f01f30083c07d4020f00570083c014c020f00550083c11c4020f09930083c2874020f06770083c1814020f07590083c11cc020f04550083c1ee4020f0b950083c1ffc020f04330083c2cac020f046d0083c213c020f03fb0083c05ec020f033f0083c090c020f04df0083c245c020f07e50083c07b4020f04e10083c1634020f05650083c0e54020f00e30083c184c14f900cb82698032e0c6600cb83028032e165604728035c178c00d70a950035c073c00d7046f0035c11c400d709930035c2ef400d70a1d0035c273400d700cb0035c0e5400d701070035c181400d704d30035c122400d704630035c117c00d7045b0035c115c00d7075d0035c268c00d7006b00cac00fc032b076f00cac00e4032b0b7100cac2a94032b037d00cac18bc032b00230359401ae08de006b8238801ae139a006b850e801ae03e6006b80fa801ae00aa006b854a801ae0bc6006b8065801ae020e006b808d801ae177a006b8302801ae09a6006b8244801ae08c6006b822f801ae08b6006b822b801ae0eba006b8048801ae0386006b803580656086a019585588065603ca019580e780656132601958044806560166019582ae80656011e019581fb806560f72019585ca80656086601958595806560d92019581a28065603a606dc808dc0e5402370993008dc2d5c023706d1008dc00fc023700b3032f4041e08e2010780658041e072a010780e18041e08de010780358041e07f6010780f78041e086a010785588041e152a0107800a8041e03ca010780fa8041e03e6010780298041e00aa010780e78041e1326010785de8041e143a010784e68041e08e60107825a8041e07ee010783dc8041e0866010785958041e0d920107826f8041e08da010780e98041e03da010785ab8041e02f60107801f8041e0b1a010780448041e01360107804f8041e0aea04b28065c11bc0197006b0065c0fec019701ef0065c10d401970ab10065c0054019701e50065c07d4019701f30065c014c01970bbd0065c2734019704710065c032c020f04730083c12d4020f07b90083c2cac020f046d0083c2d5c020f0107008dc05ec023709d3008dc046c032b02cb00cac235c05cd017b8454805ee051a017b82fa81fc202370107008dc11c40237046f008dc032c02370015008dc11cc023707b9008dc11b402370b57008dc01ac02370433008dc0fec023701f5008dc10d402370ab1008dc07bc023704b5008dc137c023701ed008dc2734023701e5008dc2cac02370445008dc178c023704a1008dc2874023709d3008dc15940237033f008dc122c023700e9008dc245c0945) (ReplayFast.packedGroup 4 0x437046f010dc11c404370bbd010dc07cc043701f5010dc015c04370015010dc01ac04370af1010dc04f4043705cd010dc1114043701bf010dc023c04370395010dc0e5c04370207010dc00f404370473010dc1814043704d3010dc014c04370055010dc1f6c04370461010dc117404370459010dc264c04370a1d010dc273404370457010dc2a140437045b010dc124c0437045f010dc118c0437089b010dc119404370469010dc12840437089f010dc13a404370209010dc241c04370689010dc2f1404370067004e4082612020209823980826113e02098302808260356020980d38082608ea0209841880826013202098316808260ca20209807481b5a040f01db0103c1f6c040f04610103c1174040f04590103c1d74040f023b0103c09cc040f01fd0103c09fc040f024f0103c2a14040f07550103c019c040f0bd10103c241c040f04550103c0a8c040f04410103c1f94040f05b70103c02ac1599008f800a8023e08e6008f83028023e09a6008f80358023e088a008f80f98023e03ea008f809e8023e0b9a008f80df8023e15e2008f80ed8023e00ae008f802a8023e08de008f82388023e0fb6008f82308023e177a008f850e8023e139a008f80478081e08ae0207822d8081e09260207822f8081e1136020782348081e1202020780ca8081e16ae0207801c8081e047e020784188081e0882096a80cac115c032b))
def a6 : List (Nat × Nat) := [(14,0x1da4ba20f8066830412008003c01c40c8049022810407c03801800bc03e004), (53,0x1c506701c409c049), (71,0xe283e01c20cd0388138092038), (101,0x35887141e00ce06681e00c0030), (131,0x1c50a003f01f00cf06681e00e204e01f00e003e011), (141,0x76a357830410007f03881900a004902080f0060029), (189,0x38019c09e03f817c0a804e), (202,0x3b497441f00cd060827812008404001e00e2064024811408203e01c00c005e004), (223,0x7203841a80cf06682bc10804e), (257,0x3b51abcbf055406082000e206e024811408203e01c00c003e011), (259,0x1f00e106a033c19a0c1057027812008403c01c40920410140078030004), (260,0xe7e6af08083e01c20c104001e00e206e032015009204501f00c005a01f), (269,0x2e887141f00e106681c409c049)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa983bf802a603660772804ac0054012b0473004ac1814012b04d3004ac023c012b006b004ac0794012b01f3004ac07d4012b0057004ac014c012b0055004ac10d4012b01cf004ac11bc012b0471004ac264c012b0bbd004ac2874012b09cd004ac17a4012b0331004ac0ab4012b0287004ac1c7c012b04a1004ac018c012b069d004ac117c012b061d004ac116c012b0457004ac268c012b0759004ac1154012b00950054c04c4015304ef0054c036c0153009d0054c18bc015300170054c01a40153005f0054c1b4401530bdf0054c0064015304cb0054c1754015308b70054c20c4015303ad0054c02a40ac10131804a804c6002a01318239804c6086a013182f4804c6039e01318302804c609a60131838f804c608be0131822d804c608ae013184d1804c6011e01318198804c600c6013185de804c6050e013180f9804c603ea0131802b804c600aa0131850e804c6139a0131810c804c6181a013184f0804c605fa013185ef804c609c201318050804c6016200ae804ac073c012b0015004ac11cc012b0605004ac134c012b071f004ac117c012b045b004ac023c012b0435004ac0cc4012b006b004ac11bc012b0471004ac264c012b0a1d004ac07d4012b02e1004ac29f4012b00950098c086402630c0d0098c27840263010d0098c2f7c026308790098c0e7c02630b0d0098c099c026300f705cb40256039e0095800a8025608e6009583028025609a60095838f8025608be0095822d8025608e2009582378025614fa0095804880256072a0095821a802560bd20095822b802561346009585de80256050e009580478025603ca009580f98025603ea0095802b8025613260095850e80256139a00958277802560006009585be802561172009585b88025600820095801180256007e009581c4815b2011f006b0047c0054011f01e50047c07cc011f01f50047c015c011f00550047c10d4011f01cf0047c11bc011f04710047c264c011f0bbd0047c2874011f09cd0047c2bc4011f008f004ac17a4012b04a1004ac1874012b0109004ac11cc012b0287004ac0864012b0605004ac019c012b04d3004ac1c7c012b045f004ac116c012b0457004ac268c012b04ef004ac04c4012b0831004ac2894012b0337004ac025402db001700b6c2f9414f90131800a804c6039e013180f2804c600d601318047804c6021201318239804c6086a013182f4804c60c0a01318269804c60e3e0131822f804c608b60131822b804c6134601318578804c6043201318033804c6177a01318143804c608de01318238804c613260131850e804c6139a013180f9804c616ae013183a5804c604060131804e804c6072a0a7c8084c11bc021304710084c264c021309cd0084c07d4021303f70084c2e54021307ff0084c047c021301090098c26540d8d011f81fd8047e142e011f848681e420213046f0084c11c4021309930084c2734021307ff0084c0fec021304330084c2e54021303f70084c07d4021309730084c0424023f0117008fc2834023f090b008fc24b4023f0171008fc282c023f042505a74045e07f6011782198045e07ee011783a18045e1512011784128045e085e08fe8084c07d4021303fd0084c0f24021303c70084c11bc021304710084c264c021309cd0084c1ffc021303fb0084c10cc021303f70084c25cc0213091b0084c2e5402130af10084c2ef4021301170084c2434021301710084c28040213016d0084c25fc02130a0f0084c1b24021308d30084c056c021305410084c060c02130109008fc047c0e9d011780fa8045e07fa011781e48045e078e011782378045e08e2011784c98045e139a011783ff8045e07f6011782198045e07ee011784b98045e0f72011785de8045e10b2011785ca8045e15e2011784178045e09ea011785a78045e15120117837a8045e141a011784858045e02da011784968045e0836011782638045e09d6011785058045e0332011784698045e0852011782a08045e024601168047c01ac011f01e50047c11bc011f04710047c264c011f09cd0047c07d4011f01f30047c1114011f013d0047c246c011f008f0098c0fdc02630b950098c2e3c026307ff0098c0fec0263017704ff4023e00d6008f82228023e03e6008f80fa8023e027a008f82e68023e037e008f85788023e002a008f802a8023e08de008f82388023e0fb6008f82308023e143a008f84e68023e08e6008f8047804c60706013181c2804c6072a013181cb804c60436013183b5804c60ec601318033804c617a201318483804c60262020780d38081e040e023b8249808ee0bba023b818c808ee062e023b853e808ee08be023b804c808ee045e023b8231808ee0d7a023b836881192040f046f0103c07cc040f01f50103c04f4040f006b0103c11c4040f008f0103c0e5c040f021b0103c1d8c040f09070103c069c040f012d0103c2f44040f0af10103c1dac040f00670103c2ef4040f00570103c0054040f05cd0103c1114040f01bf0103c0e54040f0207011dc00f404770393011dc11cc04770605011dc134c04770053011dc0154047707db011dc118404770a1d011dc27340477000f011dc08ec049f0a7d0127c116c049f04950127c259c049f045f0127c118c049f089b0127c1194049f04690127c227c049f09010127c20c4049f04750127c18b4049f088f0127c1b5c049f048d0127c038c049f03e305df408ee08de023b8238808ee177a023b80f9808ee03ea023b802b808ee002a023b8035808ee15e2023b809e808ee0b9a023b8222808ee037e023b8047808ee072a023b81cb808ee040e023b810d808ee0ed6023b8007808ee0ec6023b8483808ee034e023b8098808ee17a2023b8033808ee007a023b81c2808ee0706023b802a808ee0bd6023b84c9808ee139a023b8117808ee0d76023b82aa808ee06f2023b8013808ee0032023b8014808ee005a023b83ac808ee134a023b82b5808ee08aa023b804c808ee0fca023b823a808ee0d9a023b8533808ee120208a08117c06cc045f000b0117c16ac0eb5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1182378004608e2001184e680046012a001182228004600d6001184848004603ea001180f980046027a001182e6800460fc60011846c8004608ae0011805480046002a001182398004613260011803380046177a001183ae800460c5e001184d180046011e001180e7800460eb600118008804c60aa2013180d8804c6000601318000804c60bca013183b1804c60ff2013181f9804c607c20a048008c115c0023075b0008c1194002304630008c11c40023039d0008c01ac0023046f0008c264c00230a1d0008c2734002301b30008c00440263064f0098c1dcc0263061b0098c2114026307e50098c1794026304550098c28ec026305a90098c1d640263037704ed402a6132600a982dd802a60da6) (ReplayFast.packedGroup 2 0x2300950008c17340023006b0008c1f8c002300670008c11c40023039d0008c11140023046f0008c264c00230bbd0008c2874002309cd0008c116c00230b1b0008c115c0023003f0008c1d74002300450008c0104002300430008c01240023004b0008c18bc002300110054c002c01530a390054c23d4015307e50054c1d6408a9))))
def a7 : List (Nat × Nat) := [(8,0xc681c507c02bc0e204e02480f805a011), (71,0x1c507081c409c049), (74,0x38a0f806601c409c049), (132,0xe283e41e00e1067833019004e), (139,0x10007e83e41de0e4070836018a0c1), (143,0x4001fa0f9072838418a0c1), (279,0x2e8038419a0bc04c80b402200d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x673004bc1714012f009700b6c21bc1185007b822b801ee1326007b803d805b610f2016d85d2805b60bca016d83b1805b601f609888098c00440263009d0098c0254026300150098c11cc026306050098c023c0263006b0098c07cc026301f50098c015c026300530098c015402630bbd0098c2874026309cd0098c11c40263046f0098c12840263089f0098c18740263048b0098c13a4026300a90098c018c026300a10098c00f4026300b10098c07f402630a550098c1384015d009d804a80276088a009d800a8027608e6009d83028027609a6009d80478027600d6009d80fa8027603e6009d80298027600aa009d80e780276177a009d850e80276139a009d82388027608de009d86068027608be009d8231802761136009d82328027608d2009d805480276002e009d801e8027603fa009d801c8084a007b01f3001ec07d4007b013d001ec1114007b016105e14005e03e6001780fa8005e027a001784888005e088a001784878005e039a001782e68005e08de001782388005e0fb6001782308005e177a001780e48005e13c2001783f18005e154e0017825d8005e006e001784528005e09ce0017809b822d2002301c70008c0254002305cd0008c1114002300150008c11cc002306050008c134c0023008f0008c01ac002301e50008c07d4002301f30008c014c002300550008c11bc002304710008c1f6c002304610008c1174002304590008c264c00230bbd0008c2874002309cd0008c019c00230011000bc0734002f0017001ec115c007b045b001ec117c007b0463001ec226c007b0465001ec11a4007b04a1001ec182c007b089f001ec1824007b0901001ec02a4007b0b83001ec11d4007b0099001ec00f4013b0493004ec2504013b048f004ec000c10c9003d8033800f60072003d855b800f60eaa003d822a81f92002f0471000bc11bc002f0011000bc00f4002f0b57000bc0734002f0067000bc071c002f0095000bc1734002f01f3000bc07d4002f013d000bc1114002f0015000bc11cc002f006b000bc0794002f0055000bc264c002f0bbd000bc2874002f09cd000bc1d74002f0039000bc00dc002f0029000bc18bc002f0023000bc022c002f009d000bc1dbc002f0319000bc117c002f0b83000bc118c002f0317000bc005c08c9009d85ab80276039a009d84a0802760582009d816d80276116a009d809b825aa011700910045c0df40117000302b6400a616ae00298239800a6134600298232800a608c60029822f800a60bba0029858a800a6057200298125800a60eb20029822a81f92002300670008c07cc002301f50008c02540023013d0008c1114002300150008c11cc0023008f0008c01ac002300570008c014c002300550008c11bc002304710008c264c00230bbd0008c2874002309cd0008c00440053009d0014c1194005304630014c117c0053045b0014c1774005304570014c1d740053000f0014c00a40117002d0045c022c026300d50098c1f94026304550098c1d64026303770098c0de4026308f30098c23a4026300870098c017c0ae900d581b78035606e200d582248035600be08ac8045c003c011700670045c01e4011700770045c1b64011707610045c1154011707e50045c0dbc011703710045c0e8c011709a50045c22b4011709150045c02b4011700610045c13a40ab9002d8123800b60566002d83f2800b60eb204548014c117c0053045b0014c115c005305dd0014c019c0053039d0014c11cc005309930014c18bc005300410014c0064005300290016c00b4011700ab0045c29fc0117065d0045c00fc011707630045c177c011703850045c1ab4011704c10045c04c40117008b006ac0d6c01ab0915006ac1b8c01ab0651006ac18c401ab009702e24022e08e6008b84c98022e00f6008b803c8022e00ee008b8045803560db200d5830e80356120200d584188035608ea00d580d1825aa011700670045c18bc011700d50045c00a40117039d0045c2f9c011700990045c21440117008b00b6c189c0bfd0131822f804c60bba01318007804c608b60131822b804c6038e013184c9804c60ac2013182b1804c60376013180dc804c606d6013185d7804c60df2013183d081c02013b0067004ec0054013b0473004ec1814013b008f004ec07cc013b01f5004ec015c013b0053004ec11bc013b0471004ec264c013b0bbd004ec2874013b09cd004ec1284013b048b004ec02740263075d0098c268c02630a790098c13bc0263062f0098c00640263007d0098c158402630a2b0098c17e4026303ad02ea4027603e6009d82378027608e2009d84e680276143a009d80fa8027600aa009d802980276002a009d8047802760942009d830e802760152009d84808027608e6009d8302802760916009d830480276113e009d8305802760022009d803380276036e009d80e380276012a009d82e680276027a009d82228027600d6009d80f28027600ae009d83ed8027608c2009d822e8027608b2009d84c980276177a009d822b802760926009d80ca8027609d2009d81c980276072e009d805080276092a009d805580276016a009d809280276159a009d85c1802760fca009d823a8027614de009d853c8208a002300670008c0254002305cd0008c1114002300150008c11cc002306050008c134c0023008f0008c01ac002301e50008c07d4002301f30008c014c002300550008c11bc002304710008c1f6c002304610008c117400230a1d0008c2734002309090008c1f8c00230011004ec117c013b0463004ec226c013b0465004ec11a4013b0901004ec0274026300a90098c049c026301030098c250c026304750098c123c026300030432402a608e600a980f2802a6132600a98418802a60da20bca804ec2404013b0067004ec0254013b05cd004ec1114013b0015004ec11cc013b006b004ec0794013b01f3004ec07d4013b0055004ec11bc013b0471004ec264c013b0bbd004ec2874013b09cd004ec1d74013b09a3004ec005c013b009d0054c11d4015306d10054c040c1061) (ReplayFast.packedGroup 3 0x2782228009e0bd60027809e8009e011e002780358009e002a0027802b8009e00a6002782378009e1326002785de8009e143a002784e68009e0262002782328009e08c60027822f8009e08b60027822b8009e0eba002783b58009e02c20027801e8009e004e002f81ae800be1062002f8031800be0c3a002f8365800be0db2002f843c800be174a002f816d800be0ec6002f807d82622004f04570013c11cc004f06050013c028c004f00970013c018c004f048b0013c00b4004f06db0013c1384004f016d0013c00bc004f0a670013c1564004f002702e2405b61326016d853481582012f00a3004bc115c012f039d004bc11cc012f0605004bc01ec012f048b004bc00b4012f06db004bc1384012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f30017c07d4005f00950017c04f4005f04450017c0054005f04730017c023c005f006b0017c0154005f0a1d0017c2734005f02130017c124c005f030f0017c1774005f01610017c00f4005f00630017c117c005f03190017c01ec005f04630017c1b4408c9002780088009e013a002782388009e073a002780f98009e03ea0027802a8009e012a) (ReplayFast.packedGroup 1 0x5f046f0017c11c4005f07db0017c1184005f00110017c2ef4005f00270017c2a9c005f009d0017c0e74005f))))
def a8 : List (Nat × Nat) := [(8,0x7141f0071027012405a011), (11,0xe283fc19e0cd057813807e010), (19,0x7141f0071027012405e02d), (20,0x2e815541f00d40678304108078027010407e02e), (22,0xba055507c03800f0060), (23,0x7141f00ae038813809202d), (30,0x38a0ff067833412204e), (69,0x9401c409203801800b4052011), (78,0x7141f0071027012407e010), (84,0x1cfcd5e0fe07c038018208003c01c40c80540248114082030), (106,0x8003081780a004902280f806002000f804c02200e), (182,0x3761740aa811e072035018205e02080f803e00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd82378003608e2000d83ed8003608c2000d822e800361326000d85de80036143a000d84e680036001a001f80108007e14fa001f85428007e08b6001f800f81d72004300670010c2fac0cbd001f80068007e003a001f804a8007e002a001f82398007e011e001f80358007e03ca001f80f98007e03ea001f802b8007e00a6001f802a8007e08de001f82388007e1326001f850e8007e139a001f822f8007e08c6001f82328007e1346001f85e58007e09de001f8361800ba001b00270006c0074001b00110006c0254001b05cd0006c1114001b00150006c11cc001b006b0006c07cc001b01f50006c0154001b0bbd0006c2874001b09cd0006c11c4001b046f0006c007c001b000d03ae4007e03c6001f80338007e0fb6001f82308007e08ba001f84c98007e08ae001f85428007e133e001f822d8007e0926001f80488007e0006001f85f58007e14c2001f822f8007e17ee001f821b8007e092a001f82318007e0dce001f81dc8007e0042001f830b81192001b00270006c0074001b00670006c0044001b00950006c1734001b04450006c0054001b04730006c1814001b04d30006c023c001b006b0006c0794001b01f30006c07d4001b00570006c014c001b00550006c11bc001b04710006c1f6c001b04610006c264c001b0a1d0006c2734001b000d000fc116c003f0493000fc117c003f0463000fc226c003f0465000fc11a4003f09a3000fc2404003f00a9000fc13bc003f0a3f000fc049c003f0103000fc2504003f0475000fc2f940575000d801380036003a000d8033800360022000d804a800360b9a000d822280036002a000d823980036011e000d80358003603e6000d80fa8003600ae000d80298003600aa000d82378003608e2000d84c980036143a000d84e6800360bce000d853e800360122000d80018003617d6000d821b800360772000d803d8003608ca000d82318003608be000d82ee800360c6a000d83f180036147e000d8471800361272000d84ea800360bc2000d838d80036007e000d837380036003e000d8010800360082000d8028800360112000d81bb800360b8a000d8450800360d02000d83ce800361062000d80068025e16120097854c8025e0bfa0496803dc268c00f70617003dc13bc00f703b7003dc1e7400f7002303004009e003a002780338009e00220027800a8009e08e6002780f98009e03ea0027802a8009e08de002782388009e1326002785de8009e143a002784e68009e004e007b822b801ee14fa007b83ae801ee072a007b801c801ee1616007b85f5801ee0942007b844f801ee09d2065e8013c0074004f00670013c0044004f00950013c1734004f01f30013c07d4004f013d0013c1114004f00150013c11cc004f06050013c134c004f008f0013c01ac004f00570013c014c004f00550013c11bc004f04710013c1f6c004f04610013c264c004f0bbd0013c2874004f09cd0013c116c004f045f0013c118c004f089b0013c1194004f04690013c1284004f089f0013c2404004f00a90013c122c004f04e90013c009c00f7075d003dc268c00f70039003dc003c00f70a79003dc1b0c00f70ba3003dc1d8c00f7002f003dc0e4c00f70495003dc25ac00f701a3003dc11d400f70823003dc020400f7007d003dc22341715002f80f9800be03ea002f809e800be1222002f8222800be121e002f8237800be08e2002f83ed800be1326002f850e800be139a002f801f800be020e002f81cd800be0b36048c8015c0794005703950015c2fac10ad002780338009e036e002780f28009e0fb6002782308009e08ba002784c98009e150a002781ca8009e10ae002783528009e032a002780558009e0056079c800ec0044003b0095000ec1114003b0015000ec11cc003b0605000ec134c003b008f000ec01ac003b01f3000ec07d4003b0057000ec014c003b0055000ec11bc003b0471000ec1f6c003b0461000ec1174003b0bbd000ec2874003b09cd000ec0274003b0027000ec00bc003b045b000ec117c003b0463000ec226c003b0465000ec11a4003b0901000ec02a4003b003d000ec1dac003b01fd000ec2a14003b0395000e400be004e002f80e4800be013a002f8008800be012a002f82e6800be03e6002f80fa800be027a002f8222800be00d6002f8237800be08e2002f84c9800be143a002f84e6800be08ae002f82f3800be14fa002f83b5800be072a002f80b0800be021a002f807a800be12d2002f8586800be0fce002f801f800be100a002f839a800be0eb6002f8021800be0092002f8059800be01f6002f80d8800be0ec6002f8408800be033a0b8c8013c0274004f00110013c0254004f05cd0013c07cc004f01f50013c04f4004f04450013c023c004f006b0013c0054004f046f0013c11c4004f09930013c2874004f09cd0013c009c005f04570017c179c005f0a7d0017c1dac005f03950017c2784005f01610017c0434005f00f50017c25a4005f0b0d0017c1f9c005f003f0017c2014005f07350017c1d6c005f00430017c03ec005f01b10017c1d8c005f081101874009e00220027804a8009e0b9a002782228009e002a002782398009e0c0a002782698009e011e002780358009e03ea002780f98009e00a60027802a8009e08de002782388009e0fb6002782308009e143a002784e68009e08b6002782498009e08be002784f08009e08c60027844d8009e041a002782328009e08d20027851f802a2002300950008c1734002301f30008c07d40023013d0008c1114002300150008c11cc002306050008c134c0023008f0008c01ac002301e50008c014c002300550008c11bc002304710008c1f6c002304610008c264c00230bbd0008c2874002309cd0008c0044004f00270017c2a9c005f002f003dc278400f7076b003dc08b400f70457003dc018c00f7045b003dc117c00f70463003dc226c00f70465003dc11a400f70a79003dc240400f700a9003dc049c00f70103003dc250400f70475003dc081400f70099003dc208c00f70091003dc02d4086d) (ReplayFast.packedGroup 3 0x670006c009c001b001f0006c0034005301cd0014c2d5c0053002f0014c115c005305e70014c29f40053075d0014c00a400f70939003dc024400f70003003dc13bc00f705dd003dc0c6400f708e1003dc155c00f7045f003dc244400f709ad003dc1a5400f700ab003dc118c00f70317003dc240c00f70437003dc119400f701dd0311400be08e2002f8237800be16ae002f80e6800be08e6002f8302800be09a6002f83ed800be08c2002f85de800be08b6002f8249800be08be002f849c800be08c6002f813d800be05ee002f801b800be0066002f852f81252003f07db000fc1184003f0395000fc0e4c003f0a7d000fc1254003f0493000fc048c003f0939000fc25040575000d800e800360022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1185ca8004607ee001180fa80046088a001185c78004613fe001180a58004602e6001180a28004602b60011850082412001b006b0006c0054001b01f30006c07d4001b00570006c11bc001b04710006c1f6c001b04610006c264c001b0bbd0006c2874001b09cd0006c11cc001b00950006c1114001b013d0006c1734001b00110006c0074001b) (ReplayFast.packedGroup 0 0x1182378004607f6001182198004608e2001184e6800461326))))
def a9 : List (Nat × Nat) := [(6,0x1c507c01c409c049), (8,0xe283f41f20de06a033c19a04e), (15,0x1f00e4067830410807802080e405c02c), (16,0x2000e206e024810407c03801800a4040011), (21,0x2000e206e030812408203e01800a4040011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd803580036011e000d8006800560f72001583ff80056004e001582f48005600520015822f8005608b60015822b800560eba0015800a8018e08da006385828018e16e6006383028018e00c6006780178019e00fa0067805a8019e003a006785ef8019e13c2006783b58019e16f6006780018019e09de08b88017c11bc005f03f70017c11c4005f09930017c2874005f01f50017c07cc005f06dd0017c28ac005f01d30017c075c005f082f0544400760142001d832f829f2002b0435000ac0794002b006b000ac0034002b0027000ac17a4002b04a1000ac023c002b01f5000ac07cc002b0053000ac0154002b046f000ac11c4002b0993000ac2874002b09cd000ac0054003b0605000ec227c003b06d1000ec2f240915001585de8005600520015822f8005608b60015822b800560eba0015800e80056086a001580f28005600d60015800680056004e001582f48005609420015804780056039e00158237800560f720015857c8005608e2001584c980056139a001583ff8005607f60015821980056172a001581fb80056143a001580fa8005603e60015800a800be03ae002f8201800be005e006785e38019e0916006780318019e1456006780738019e016a0067804a8019e03da0067820a8019e0342006782b28019e120a006780f18019e15ee0067850b8019e1402006784f08019e0e0e006782818019e0792006785078056a002b0029000ac117c002b045b000ac0074002b0435000ac0794002b006b000ac0034002b0027000ac17a4002b008f000ac073c002b0bbd000ac11bc002b07b9000ac2be4002b0471000ac264c002b09cd000ac1ffc002b03fb000ac10cc002b0b95000ac0fdc002b00150033c287400cf01f50033c07cc00cf082f0033c13d400cf07910033c150c00cf0b4f0033c13e400cf0a890033c07b400cf01e10033c286c00cf06f50033c071c00cf095b0033c0ff400cf0a7d0033c0f2400cf00910033c019c00f701e3003dc2f8c00f70be1003dc056c00f7041b05074019e0aca0067807481942005f00290017c117c005f045b0017c115c005f06770017c1d64005f04550017c2ef4005f075d0017c0074005f04350017c0794005f006b0017c0034005f00270017c17a4005f008f0017c073c005f046f0017c1ee4005f0af90017c11c4005f09930017c2734005f07ff0017c0fec005f04330017c2e54005f01f30017c07d4005f00570017c0154005f0a1d0017c00bc00cf0067003dc018c00f70215003dc090400f7032f003dc278400f707e5003dc245c00f705dd003dc2bdc00f704e1003dc01ec012f052f004bc0784012f0651004bc02c4012f0619004bc184c14f9007b8201801ee07f6007b80f6801ee082a007b80d0801ee0aca007b8482801ee0a4e007b8070801ee142e007b807b801ee0ac2007b8383801ee03760b9a8017c07d4005f04030017c00a4005f045f0017c116c005f04570017c19dc005f07590017c1154005f01e50017c01ac005f000d0017c009c005f046f0017c11c4005f09930017c2734005f07ff0017c0fec005f04330017c2e54005f03f70017c023c005f01cf0017c01ec005f00950017c07b4005f04150017c0684005f09050017c149c005f0a170017c06f4005f07070017c25cc005f03cd0017c0f44005f03cf0017c2a1c005f0b1d0017c00bc012f039d004bc0e6c012f05e7004bc1784012f011d027f400be003a002f821a800be03ca002f8035800be001a002f8013800be0bd2002f8047800be039e002f85de800be08de002f83dc800be15f2002f8238800be1326002f850e800be139a002f801f800be174a002f82c6800be0082002f8120800be15ee002f83f2800ba012b01e5004ac01ac012b000d004ac009c012b046f004ac11c4012b0993004ac2734012b07ff004ac0fec012b0433004ac2e54012b07b9004ac0fdc012b01f3004ac07d4012b0055004ac10d4012b01cf004ac2874012b08c1004ac14bc012b03fd004ac0784012b03cd004ac0f44012b0651004ac10dc012b009b004ac027c012b01df004ac0244012b07cf004ac1ac4012b0a0b004ac14fc012b042d03c3401ee0052007b822f801ee08b6007b822b801ee0cee007b83ac801ee08aa007b85de801ee0eba007b800e801ee086a007b80f2801ee00d6007b8006801ee004e007b82f4801ee011e007b80e7801ee08de007b83dc801ee15f2007b8238801ee1326007b84e6801ee0ffe007b81fd801ee172a007b80f9801ee03ea007b802b801ee00aa007b850e801ee015a007b8074801ee0156007b8058801ee0e72007b82f9801ee0fca007b848b801ee0c56007b82b2801ee03da007b8460801ee07fa007b81e6801ee07a2007b8017801ee0bba007b8270801ee0ef2007b8309829f2005f0bbd0017c00a4005f045f0017c116c005f04570017c1d74005f001d0017c0794005f006b0017c0034005f00270017c11bc005f07b90017c07cc005f01f50017c015c005f01cf0017c11c4005f09930017c2784005f076b0017c13bc005f079d05bc400a6003a0029821a800a603ca00298035800a6001a00298013800a60bd200298047800a6039e002985de800a608de002983dc800a615f200298238800a61326002984e6800a60ffe002980f9800a603ea0029802a800a6143a0029838f800a609a600298319800a612ca00298302800a600c600298372800a608da002982b2800a60ace002980f6800a603d20029827a800a60f9e002980eb800a60aba0029805a828b2003b01e5000ec01ac003b000d000ec009c003b046f000ec1ee4003b01cf000ec11c4003b0b57000ec11b4003b0605000ec134c003b071f000ec00740053045f0014c116c08ad002782378009e08e2002784c98009e139a002783ff8009e172a002781fb8009e03ea002780f98009e027a002785e380042003b0471000ec2ef4003b075d000ec00e4003b046f000ec0034003b07b9000ec2d5c003b046d000ec1814003b04d3000ec10d4003b01cf000ec1c7c003b0301000ec117c003b0c0d000ec2dd416f5) (ReplayFast.packedGroup 3 0x7d0014c2ef40053045b0014c115c0053075d0014c11bc005304350014c2ac4005301cf0014c11c4005309930014c2734005301f50014c00a400c702c90031c29f400c705b10031c044c00c701890031c18bc00c704210031c062c00c708fb0031c087400c704d10520400a608e2002984e6800a608de002984c9800a6172a0029803e800a60112002985de800a608b60029822b800a60eba0029821a800a61562002980f9800a603ea0029802b800a6039e0029850e800a6072a0029800a800a6181a0029810e800a60e16002980b282a72002b0003000ac13bc0aad000d80f98003603ea000d802b80036086a000d80e78003608de000d8238800361326000d85de80036143a000d84e68003603ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1d0031c07d400c701f30031c16d400c7044b0031c045400c7010f0031c074c00c7076b0031c036c0bcd00298238800a6139a00298237800a61326002985ca800a607ee0029821a800a61562002980e7800a603ea002980f9800a607f6002980148018e12320063809f8018e139e006385818018e0896006383c88018e02ea09308014c10cc0053) (ReplayFast.packedGroup 1 0x31c11c400c709cd0031c11bc00c709930031c2e5400c703f70031c2ef400c704570031c1d7400c7))))
def a10 : List (Nat × Nat) := [(6,0xe281c409c049), (10,0xaa81100280124060029010007c022004), (14,0x76a35797e02e00c104001c40dc0500248114082030), (19,0x38a0f9078033c19a04e), (20,0xc685540e285841fc0fd07c83c41c00cc03f014009c049), (23,0xe046af0e285801fa0f9030814009c01f), (49,0x70235797e0afc1c507c83c41ca0cf030814009c049)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f80d98023e0362008f81f08023e0a96008f84f28023e09ee008f820682412010f04710043c2734010f046f0043c264c010f06050043c0034010f08c50043c00a4010f09a30043c0214010f0b950043c1ee4010f01db0043c07d4010f01f30043c014c010f0bbd0043c1d74010f0a790043c1734010f013d0043c1114010f04a10043c1874010f00570043c0154010f0a1d0043c2784010f09810043c0454010f09c50043c254c010f01e30043c2464010f09fb0043c0c2c010f02ed0043c1a44010f00390043c1384010f00af0043c021c1045008580ed8021603ea008580f98021600a6008585de802160eba0085853c802160b9a0085809e80216088a00858250802160c3a008582698021600ae008582378021608e2008584c980216143a008584e68021600f6008583b580216022a008580428023e1062008f80478024601f60091807b802460272009183cf802460ec6009183ad8024613f2009182e381a42011f006d0047c11bc011f076b0047c0454011f01f50047c07cc011f013d0047c1114011f05cd0047c2604011f09e10047c2ef4011f075d0047c073c011f04710047c264c011f0a1d0047c2734011f008f0048c1d8c01230091004ac2464012b080b004ac1f9c012b0149004ac276402b10091854a8024606160091801c82e92011f01f30047c07d4011f013d0047c1114011f046f0047c11c4011f09930047c2734011f08bf0047c262c011f045f0047c2a54011f0c0d03bb4021608de0085808a8021603ea008580f980216027a00858222802160b9a008584c08021613c2008585de802160eba0085802b80216086a008582388021613260085850e80216139a008580d28021612260085801e802160ba2008584ac802160a220085854a80216091200858569802160072008582708021615be008580a88021602aa008585d28021608c6008581fa8021601f60085801f802160ee60085852480216008e008583318178200f701db003dc29e400f701cf003dc2e8c00f704ef003dc1d8c00f703f5003dc01ac00f7007d003dc1afc00f70557003dc1d6c00f707f9003dc06c400f703e10502401ae0ec6006b81fa801ae03b6006b853c801ae0dba006b8515801ae0bf2006b80e9801ae03ae006b82ea801ae1192006b8039801ae0eb6006b83b9801ae07c2006b80798201a0053089f0014c0d9c0053060b0014c0034005308c50014c1814005304d30014c076c005301f30014c07d4005300570014c014c005304350014c073c0053046f0014c11c4005309930014c2ef400530a1d0014c273400530ab10014c1c7c0053045f0014c116c005304570014c1d74005309a30014c1d6400530a790014c1154005300290035c1f0400d70a290035c018c00d7006b003dc1dac00f70067003dc01f400f70a2b003dc17e400f7084d003dc293c066d006b80e7801ae09a6006b838f801ae08be006b822d801ae08ae006b8031801ae08de006b821a801ae1562006b8514801ae034a006b80c9801ae0f82006b80ed801ae03ea006b80f9801ae00a6006b85de801ae0eba006b853c801ae00ae006b8238801ae1326006b850e801ae139a006b80db801ae13c2006b80b2801ae022a006b8397801ae15f6006b8525801ae181a006b82ee801ae1446006b80f0801ae1222006b80bf801ae0112006b8040801ae010a006b8270801ae16d6006b8442801ae161a006b84e1801ae0bbe006b801f801ae07e2006b853a801ae070a07a28031c11bc00c704350031c2ac400c70a290031c069400c701930031c1f0400c701cf0031c11c400c701f50031c074400c700650031c288c00c7076b0031c045400c7072f0031c2bec00c7050f0031c244400c701810031c2dac00c707e70031c270c00c705010031c111c00c704310031c141400c701590031c113400c703cb0031c03b400c705250031c146400c700f7027e400a603b6002980fa800a603e600298029800a6177a002980e7800a609a60029838f800a608be0029822d800a608ae002983ae800a614f200298250800a600ae0029821a800a608de00298238800a613260029850e800a6139a002980148018e03a20063802e8018e00ca0063802c8018e00b6006386068018e043a006384f08018e0bba006382708018e00c6006b819c801ae17f2006b853e801ae073a006b83ba801ae008e006b8044801ae018e006b82b0801ae0ac6006b825b801ae0a52006b81d6801ae074e05d48031c07cc00c701f50031c015c00c70bbd0031c115c00c7075d0031c138400c7046f0031c045400c704350031c2ac400c700550031c11c400c709930031c287400c709cd0031c2e5400c709330031c16d400c705e70031c120c00c709190031c1e4c00c7039d0031c2a7400c708f90031c111c00c705e50031c121c00c703950031c220c00c703b70373400a6177a002980e7800a609a60029838f800a608be0029822d800a608ae002983ae800a609420029830e800a6086a00298237800a608e2002984c9800a6143a002980f9800a600520063836e8018e1456006380368018e00d2006384188018e149e0063801780cea005301db0014c07d4005301f30014c014c00530bbd0014c073c005304d30014c1c7c0053045f0014c116c005304570014c1d7400530a790014c015c005304350014c11bc005304710014c264c00530a1d0014c2734005300890014c02040053007d0014c019c00530c0d0014c0874005309e10014c1774005300290031c138400c708850031c0ce400c705630031c0e6400c7006d0031c1dd400c708d50031c06e400c7039b0031c07a4150500298237800a6086a00298558800a608e2002984e6800a603e6002980fa800a600ae002980e7800a609a60029838f800a608be0029822d800a6177a0029822b800a60eba0029803e800a600ce0029810e800a602ca00298606800a60112002980ed800a613260029850e800a6172a002980148018e0676006381d08018e00c6006b848c801ae007e006b847c801ae072a05e48033c264c00cf062f0033c005414f9) (ReplayFast.packedGroup 3 0x15f0043c1734010f013d0043c1114010f00570043c11bc010f04710043c1f6c010f04610043c1174010f09930043c2874010f09cd0043c1ee4010f0b950043c2e24010f09f50043c255c010f04930043c1244010f048f0043c00e4010f039d0043c0e54010f003f0043c0104010f00890043c2b34010f08230043c00bc047100858014802160b9a008580f98021603ea0085809e80216001a00858462802160c0a008580ed8021600ae008580298021608de00858238802161326008585de80216143a008584e6802160eba008584d18021614f2008580428021e07ee008780438023e0ed6008f85d18023e09de008f83b18023e00d6008f803e8023e0d7e008f82dd8023e0aae008f83ad8023e0ff2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f80fa8023e03e6008f80298023e14f2008f80af8023e027a008f82228023e0942008f830e8023e1202008f82378023e08e2008f84c98023e143a008f836e8023e1046008f80368023e08ea008f84188023e031e0a268043c076c010f01f50043c07cc010f00530043c29e4010f04d30043c115c010f045b0043c117c010f04630043c1224010f) (ReplayFast.packedGroup 0 0x23e03b6))))
def a11 : List (Nat × Nat) := [(20,0x3b51abc38a0cc03f018409c049), (49,0x5d00e283fc1e20cc030814409c049), (51,0x17e0aa81100608140092041018007c022004), (53,0x3811abcba0160066830410006102a0140092045010007c030011), (61,0x3811abcba055407c035019a0c104202000c2054028012408a030010007c022004), (66,0x76a357974038a07e030814009c049), (67,0x1c08d5e5d12aa07141f20f106682400fc061028013809201f), (71,0xe046af0e285801f00f106783340fc061028013809201f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f0043c1dd4010f03950043c20c4010f09cb02f24021600b60085802c8021603a2008584c98021612a600858418802160732008585fc802160eea008582f280216018e00858491802160e1a0a8e8011c1734004701f30011c07d40047013d0011c11140047000d0011c2314004706050011c134c004700570011c10d4004701cf0011c2ef4004709cd0011c11c40047046f0011c1f04004701a50011c244c004705c90011c2564004700230042c1d74010b09a30042c1dac010b09e10042c0454010b003d0042c298c010b095d0042c2b94010b04890042c2b4c010b05d10042c0634010b05050042c118c010b03f50042c03ec010b00390042c1384010b04270042c117c010b0a490042c26bc010b05e10042c0494110d002380f98008e03ea0023809e8008e088a002382378008e08e2002383ed8008e08c20023822e8008e13260023850e8008e139a0023822b8008e0922002382478008e0f7a0023822d8008e073a002381ca8008e0ada0023822f8008e0092002382318008e007e002382448008e12d60023800b81c42003701f3000dc07d400370029000dc04f400370445000dc11bc00370471000dc1f6c00370461000dc117400370459000dc182c00370757000dc12840037061d000dc181400370609000dc0034003708c5000dc134c003701db000dc014c00370993000dc2ef400370a1d000dc273400370085000dc115c0037045b000dc117c00370463000dc122400370919000dc008c0037001b0043c2244010f07e50043c1154010f07550043c29e4010f00910043c021c011f07c10047c0694011f096b0047c023c012b0495004ac0224012b0037004ac0e4c007d008782378021e08e2008782698021e08ae0087822d8021e08be008782318021e0912008782228021e1232008780488021e02be008782e68021e03e6008780fa8021e027a008784808021e0fb6008782308021e08ba0087850e8021e139a0087804a8021e012e008784ab8021e091e0087804c8021e08a6008780c78021e103e0087833e8021e0072008780078021a01330471004cc0e54013304d3004cc118c01330489004cc057c01330445004cc11bc01330993004cc2874013309cd004cc21fc0133072d004cc022401330831004cc00fc01330b89004cc00e40cf90097822b8025e08b60097822f8025e08c6009782448025e08de009782388025e0fb6009782308025e08ba009784c98025e139a009780968025e172a009785478025e1062009780418025e0e5a0097801c8025e091e0097851e8124a012b015f004ac1f6c012b0461004ac1174012b0993004ac2a14012b0491004ac0e54012b09b9004ac043c012b0191004ac2e54012b0a8f004ac147c012b0831004ac0f14012b01df004ac01b40cdd009183ed8024608c20091822e80246073a009181d080246092200918547826e2010f07db0043c1184010f045d0043c264c010f00830043c20c4010f0b950043c255c010f048f0043c0e54010f079d0043c0104007d0083803681dda004704450011c24640047015f0011c115c004705cd0011c07cc004701f50011c04f40047046f0011c11c4004707db0011c11840047045d0011c264c00470bbd0011c2734004709e10011c04540047003d0011c1f9c00470ae90011c124c004709530011c2714004701d90011c20c4004704910011c01b40047039d0011c1ddc004701cd0011c1c54004708e10011c00d4004703f90011c0f8c00470b510011c2d6c0047040f00ac4006e09a6001b822b8006e08b6001b822f8006e08c6001b82448006e02be001b82e68006e03e6001b80fa8006e027a001b82228006e00ae001b82378006e08e2001b83ed8006e08c2001b822e8006e08b2001b84c98006e177a001b84e68006e0106001b83458006e0036002380d28008e12d6002384888008e13ea002384ab8008e092a002384a88008e0f7a002382478008e07260023831d8008e0926002384348008e004605be800dc12840037061d000dc134c00370457000dc116c0037045f000dc118c00370489000dc11bc00370471000dc1f6c00370461000dc117400370459000dc2ef400370083000dc1a2c00370087000dc111400370919000dc07d4003701f3000dc014c0037013d000dc11f4003705cd000dc015c00370993000dc2874003709cd000dc024400370281000dc184400370acd000dc008c003700bf000dc025400370831000dc2e54003709f5000dc255c00370491000dc1ef40037048f000dc0e7400370a6d000dc0e54003706b9000dc006c0981009580af8025609420095830e8025612020095803680256109a009582b98025603b2009580eb802560752009582ea802560902009581d2802560fee0095834d80256031e04528048c057c01230b890048c2544012308310048c07641099008780af8021e08ae0087822d8021e08be008782e68021e03e6008780fa8021e027a008782228021e001a0087802b8021e08de008782388021e0fb6008782308021e08ba0087850e8021e139a0087803e8021e159a008782498021e1712008784a88021e1222008784188021e1366008780368021e091e0087800182172010704d30041c115c0107045b0041c117c010704630041c12240107015f0041c1734010701f30041c07d40107013d0041c1114010704a10041c1874010701db0041c015c010700530041c11bc010704710041c1f6c010704610041c1174010709930041c2ef4010709cd0041c29e4010700870041c023c010700890041c02040107007d0041c020c012300c90048c0244012b0831004ac0e64012b006d004ac0254012f012d004bc2a3c012f059f004bc1edc012f048f004bc00e4012f0a3d0249402560732009583ed8025608c20095822e802561326009584fa8025612ae0095824880256091e009583de80256073a00958317802560b7e009583ba802560382009580e680256155206548048c134c0123045b0048c117c012304630048c1224012301a50048c25ac012309110048c1254012309510048c22140925) (ReplayFast.packedGroup 3 0x9585e080256007e009581c580256071a066a8047c11bc011f00fb045f4021608de0085808a802160b9a0085822280216143a008584e68021608e2008580fa8021603e60085858680212010f00290043c1114010f0bbd0043c006c010f00650043c1dac010f000d0043c2314010f04710043c2784010f01f30043c07d4010f013d0043c1734010f046f0043c0454010f09c50043c268c010f075d0043c0744010f005d0043c016c010f00230043c1284010f061d0043c1814010f04d30043c015c010f00550043c073c010f09930043c2874010f09cd0043c2a54010f030b0043c1224010f02ed0043c00e4010f04e10043c118c010f045f0043c116c010f00850043c078c010f00af0043c0134010f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x95830e80256088a009582378025603a200958032802560ed60095808a8025612a600958418802560732009584f08025603b6009580fa8025603e60095802980256177a009583ae8025614f2009582698025600ae009583ed8025608c2009584c980256143a009584e680256010a0095822d8025609260095822f8025609c200958047802560ec6) (ReplayFast.packedGroup 0 0x958238802560942))))
def a12 : List (Nat × Nat) := [(13,0x3b51abc38a07e030814009c049), (17,0x1da8d5e1c507f834019a0680270124020008), (65,0xf206102f014009204101f00f0060020), (66,0xe7e5f80e283f81e20ee06682440fc061028813809203e), (67,0x76a357974038a0ce03f018409c049), (71,0x1ac0cba1c5058026412204e), (72,0xe7e5d107883b819e0cd06081f808203d), (74,0x1c08d5e5d02aa07141fc0f107703340fc061028813809203e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57000dc014c00370055000dc10d40037046f000dc11c400370993000dc2ef4003709cd000dc006c004704650011c1c64004707250011c17c4004705e30011c17a4004704630011c17ac0047045f0011c116c004704570011c1d7400470023001ac231c006b09ab001ac009c006b08f7001ac296c006b06d9001ac1d64006b0945001ac1154006b07e5001ac00d400ef0019003bc1dac00ef09e1003bc00f400ef0b0d003bc177400ef0477003bc138400ef0775003bc011c02d90019822b8006600ca001980338006609de0019800c805b2006b000d001ac008c006b08c7001ac23dc006b001b001ac1194006b0463001ac117c006b045b001ac115c006b09ab001ac1d64006b0455001ac1f94006b01f3001ac07d4006b0055001ac1c64006b05eb001ac296c006b0945001ac014c006b0bbd001ac1d74006b06d9001ac178c006b0435001ac17a4006b0027001ac17c4006b0725001ac015c006b01cf001ac2734006b0471001ac11bc006b076f001ac3034006b0b15001ac0194006b0067001ac11dc006b007d04264008e0036002382328008e08c60023822f8008e0bc6002382f88008e0e32002385de8008e08e2002382378008e0046003583b7800d60ee200358085829820047001b0011c008c006b0719001ac178c006b0919001ac2ef4006b0465001ac118c006b045f001ac116c006b0457001ac1d74006b0435001ac17a4006b01f5001ac07cc006b0053001ac11bc006b0471001ac264c006b0a1d001ac2734006b0029001ac1dac006b0037001ac00d400ef0113003bc042c00ef05e5003bc177400ef0395003bc000c00ef000f003bc1f1c00ef0041001f400de1326003781ce800de0742003782f3800de14fa003784dc800de151e0037821d800de0c3a00378036800de01260037836c82f5a006b001b001ac1c64006b0435001ac17a4006b046f001ac178c006b015f001ac2464006b0953001ac1194006b0463001ac117c006b045b001ac115c006b0023001ac00a4006b076b001ac2ef4006b075d001ac17c4006b0725001ac07cc006b01f5001ac015c006b0053001ac073c006b0471001ac264c006b09cd001ac00d4006f0bad001bc1f8c006f05dd001bc00dc00ef0079003bc01dc010f06d90043c1d84010f061d0043c1154010f00850043c20c4010f07750043c0104010f00470043c019c010f09a503f24021602be0085848c8021612a6008580d28021612ba008584f48021612b20085828280216028e07be801bc07d4006f0725001bc178c006f01cf001bc17c4006f0719001bc11bc006f0471001bc2734006f01f3001bc015c006f0465001bc118c006f045f001bc116c006f0bbd001bc115c006f075d001bc008c006f0029001bc1dac006f0435001bc17a4006f015f001bc2464006f0953001bc00d4006f0bad001bc06d4006f0993001bc2874006f0ba5001bc020c006f00d5001bc1d8c006f0ba7001bc1d6c006f00370042c0694010b095d0042c077c15ad0037822b800de10620037815c800de0c3a003783ac800de08aa003783f2800de00ce0037800c805b2006b0457001ac264c006b01d9001ac2444006b0083001ac20c4006b02b9001ac092c006b061d001ac1d64006b0455001ac1f94006b0067001ac13bc006b001900b6400a60e32002982f1800a612320029821a800a60bd2002980af800a608ca00298231800a608be0029822d800a608ae002982f8800a60e4a00298237800a608e2002984c9800a6143a002984e6800a603ea0029808a800a615d200298586800a603b2002985d2800a60ec60029807d8262a004707190011c178c004709190011c10d4004705e90011c057c00470bbd0011c1194004704630011c117c0047045b0011c115c0047075d0011c17c4004707250011c07cc004701f50011c015c004701cf0011c11bc004704710011c264c00470a1d0011c2734004700650011c30340047076b0011c2784004701150011c00f400470ae90011c2c34004705dd0011c0214004701d90011c1874004709a10011c23dc004707590011c1154004707e50011c13840047016d0011c011c00470a7f0011c1d8c004700fb04c54006e0c0a001b82698006e001a001b82378006e08e2001b83ed8006e08c2001b822e8006e08b2001b85de8006e143a001b84e68006e03e6001b82508006e118a001b830e8006e0052001b82228006e0b9a001b800d8008e03a20023802e8008e00ca0023802d8008e004600358043800d608ae0035822d800d608be00358231800d609120035848c800d601220035801a800de0d160037804a800de006e0097832a8025e092a0097808582982012b005b004ac0174012b07db004ac1184012b045d004ac264c012b0095004bc044c012f010f004bc123c012f07bd004bc0e54012f056d004bc0124007d0095802d8025600b2009580e8802560fb6009582308025608ba009584c98025612a600958418802560732009585fc802560eea0095824780256018e00958491802560e1a0a8e801ac1114006b0919001ac115c006b01f3001ac016c006b01d1001ac1734006b01f5001ac04f4006b046f001ac11c4006b07db001ac1184006b045d001ac264c006b0a1d001ac2734006b09e1001ac0454006b07e7001ac2ba4006b0493001ac254c006b0831001ac00d4012b0bf9004ac123c012b0923004ac04e411b9003582e6800d603e6003580fa800d6027a00358222800d608de00358238800d60fb600358230800d6177a003580e6800d6047e00358470800d6006a009585a88025607f2009581f18025602b20095820782d6a010f00290043c006c010f01d10043c07cc010f005d0043c0194010f005b0043c008c010f05cd0043c07d4010f013d0043c1114010f000d0043c2314010f06050043c11bc010f04710043c1f6c010f04610043c2ef4010f075d0043c268c010f076b0043c2784010f0087004ac2464012b07e7004ac2ba4012b0095004bc0734012f0037004bc08fc012f08e1004bc2d44012f03f9004bc0f8c012f0159004bc103c16b5) (ReplayFast.packedGroup 3 0x7783db811aa006b0457001ac11c4006b0399001ac0034006b0435001ac11bc006b0993001ac2874006b09cd001ac07d4006b01f3001ac00d400ef0445003bc050400ef0b0d003bc020c00ef003f003bc016c00ef0043003bc031c00ef0ae7003bc0374058900358238800d60732003583e0800d603b600358006800d6086a003580e7800d608de003584c9800d6143a003584e6800d603ea003580f9800d6006a007781fe801de161a0077801e801de01060077801f801de15a6007780e8801de15ce0077807d801de130a02cc801ac115c006b01cf001ac0f34006b03d1001ac2704006b0763001ac2af4006b03f3001ac04440e99002382f18008e007a05e8800dc0034003701f3000dc07d40037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x471001ac264c006b0a1d001ac2734006b01f5001ac07cc006b0035003cc069400f30115003cc01dc00f30445003cc173400f3016b003cc257400f30913003cc2c3400f30959003cc077c00f30083003cc2fe40bc9007783e0801de08e600778036801de08e2007781cc801de086a00778237801de1326007784e6801de156200778514801de00c6) (ReplayFast.packedGroup 0 0x6b0457001ac1f04006b0473001ac11bc006b))))
def a13 : List (Nat × Nat) := [(12,0x1bb0bf0554072035018206102f012408203e018007c022004), (13,0xed41c503f018409c049), (17,0xd5c1c507f824409c04c), (20,0x6ae0e283c4122061028013809203e), (26,0x1dacbf01c507f835012206102f013809203e), (27,0x5f807883b819e0cd06082000fc06102a014009204101f00f406001f), (59,0x1dacba01c507f83c419806102f013809203e), (66,0xff07883901bc0d406783341900c506082c010804e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45f001ac118c006b0465001ac00d400f30445003cc04f400f30079004ac190c012b078f004ac1224012b090f004ac2444012b0087004ac00fc012b0089004ac031c012b0095004bc0f14012f070d004bc016c012f0083004bc15cc012f058505274025608e20095800d8025608da009583e08025608e6009581cc8025608de009584c980256139a0095850e8025600460095822f80256006a009582228025608c6009580068025600f200958321802560912009584878025603e6009580fa80256027a0095848880256010e0095801f80256011200958023802560082009583ed8025608c20095822e8025608b200958232802560942009583c7802560c0e0095848b8025608f60095830f802560eae0095801e802560c12009582e68025600da009580ed8025600ae0095802980256177a009582358025614a600958081802560b36009584b580256091a009580488025603a20095803280256128e009580fd8025609ce0095844880256036a0095853c822520123078f0048c1f6c012304610048c1174012309930048c1b740123075d0048c07ec0123082d0048c2b3404f9008783ed8021e0742008781cd8021e08d6008782cd8123200f3001b003cc11b400f30023003cc117c00f30035003cc173400f301f3003cc07d400f3013d003cc111400f307c1003cc11cc00f3006d003cc11c400f30399003cc073c00f3046f003cc264c00f30a1d003cc273400f301a5003cc244c00f30037003cc01dc00f3003f003cc2a5400f303a1003cc244400f30085003cc04a416c500778236801de1226007780d2801de0732007784c9801de011200778063801de0ae6007782ba801de03ae007780ec801de008a00778386801de0d36007780ef801de03d20077856c801de0252050a8022c11b4008b09130022c0694008b03990022c11ac008b0b630022c0fec008b018f0022c04a4008b05810022c148c008b01e70022c077c0ad1003782e6800de03e6003780fa800de027a00378222800de00da00378238800de073200378237800de0fb600378230800de08ba003784c9800de143a003784e6800de03a200378032800de00b6003785fc800de12b2003782e4800de0bb600378247800de073a003783b5800de007e0037808a800de018e00378572800de0e1a046a801ac1f04006b0473001ac01b4006b0471001ac0e64006b000d001ac07d4006b01f3001ac014c006b0435001ac073c006b046f001ac264c006b0a1d001ac2734006b0ab1001ac1c7c006b0643001ac28a4006b046b001ac0e84006b03c5001ac00fc006b00c7001ac2abc006b0569001ac016c01050023800d8008e08da002383e08008e08e6002380368008e08e2002381cc8008e03b6002380068008e03e6002380fa8008e00ae002380298008e086a002382378008e1326002385de8008e143a002384e68008e08b60023822b8008e0eba00238011800d60ed600358032800d6006a00378558800de0bd20037801b8011600ee004585148011614f200458235801160cee004581d080116078a004583ac80116007e0045822a80116008200458021801160112004580638011600ce004582b9801160ad2004583f28011603ae0045803a8011600c200458310801160ee6004580d981542006f05e9001bc0194006f0993001bc1db4006f078f001bc019c006f007d036e400d608b60035822b800d6003600358236800d60046003583b5800d608e2003583e0800d608e6003581cc800d608de003584c9800d6143a003584e6800d603ea003580f9800d6088a0035809e800d60b9a0035801a800de006e0045801f801160e0a004581ce801160742004583ad801160bce0045841f811aa006f000d001bc1e3c006f0065001bc2ef4006f0457001bc1d74006f006d001bc11c4006f0399001bc1f04006f01f3001bc07d4006f0057001bc014c006f046f001bc1f6c006f0461001bc1174006f0993001bc2874006f09cd001bc0114006f0041001bc010c006f0047001bc0224006f00c7001bc019c006f0647001bc1b74006f0a7b001bc1b64006f05e3001bc245c006f090f001bc11ec006f061f001bc1d64006f0455001bc1f94006f09a5001bc1884006f07f3001bc1d8c006f0a3f001bc049c006f0add001bc179c006f082b001bc2bbc162d00358222800d608b60035822b800d6003600358236800d60046003583b5800d600ca003585de800d60eba00358238800d60f8200358239800d60732003580ed800d603e6003580fa800d600ae00358029800d608de003584c9800d6143a003584e6800d612260035801a800de007e00378020800de008e00378024800de009a00378033800de010600378237800de034a003782e6800de088a003785de800de08b60037822b800de0eba003780fa800de03e600378029800de139a003780ec800de006e007983f2801e608aa007983ac801e60cee00798479801e611e20079853c801e60bba007982f2801e60bc6007983f1824da006f0445001bc244c006f05cd001bc07cc006f01f5001bc04f4006f0bbd001bc116c006f0457001bc1d74006f01cf001bc11bc006f0471001bc264c006f09a5001bc1cac006f05dd001bc06d4006f0bad0062400d6006e0a948011c2ef4004704570011c1d74004704710011c1f04004704730011c0e64004701db0011c0034004701f50011c07cc004700530011c10d40047046f0011c264c00470a1d0011c2734004709e10011c008c006b0035003cc29e400f3078f003cc069400f30115003cc01e4010f04450043c04f4010f05cd0043c05ac010f09130043c2714010f0b0d0043c2564010f0ae50043c179c010f003f0043c1794010f046b0043c0df410d90079821a801e6039e00798237801e615fa0ab0801ac115c006b0471001ac1f04006b0473001ac0e64006b000d001ac10d4006b046f001ac264c006b0a1d001ac2734006b01f5001ac07cc006b0035003cc2dac00f3013d003cc2c3400f30077003cc020c00f3003f003cc016c00f30043003cc031c00f30ae7003cc03740589) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9183c7802460036009182368024600460091803c802460c0e0091848b8024608f60091825080246121e009182388024608de0091801d80246039a009183e08024608e600918036802460732009180fa8024603e6009180298024600aa009183ed8024608c2009184c980246177a0091850e8024608fa009184888024616c6009181e2802460d3600918386802460b3e009180f480246011a00918030802460a160091829a8024609aa0091809b8024603da0091855a802460afa009184ce8024600e200918527802460c520091824080246017a009181d38024614fa009180cf80246092a0091839f8024617de009185308238200f30bbd003cc11c400f3046f003cc119400f30725003cc17c400f30463003cc117c00f30b1503b7400d6003600358236800d60f8200358239800d600da00358237800d608e2003584c9800d6143a003582ba800d603b2003582b9800d6075200358006800d60f1e00358487800d60046003580e6800d603e6003580fa800d600ae00358029800d6086a003583ed800d608c20035822e800d608b2003585de800d60dba003582ea800d6050a003581d2800d6027a003582e6800d6007a003585b1800d603f60035834d800d600ea00358060800d6017e00358131800d6176e00358048800d615ba06868011c006c0047046d0011c1f04004704730011c01b4004704710011c0e640047000d0011c11bc004709930011c2874004709cd0011c07d4004701f30011c008c006b) (ReplayFast.packedGroup 0 0x91806c8024601920091803f80246001a))))
def a14 : List (Nat × Nat) := [(17,0x38a07e030813809203e), (26,0x1abc38a160078039019e07e030814009c049), (27,0x3b587142000f107703340f2061028813809203e), (34,0x1dac2f00f107203781b80d4066830410007e03e01e40b0041), (59,0xed614107883901a80cd06082000fc07903081600a0041), (60,0xd5c1c507f833c09c03f), (67,0x3b598d41fe0ee06f030408203d), (72,0x38a16107803901a80cf03f018409c049)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b02b44008e0036002380068008e03e6002380fa8008e00ae0023821a8008e08de002382388008e1326002385de8008e143a002384e68008e0e32002382228008e156200238011800ce0c860033819a800ce118a003383b6800ce050a0033801a800ce065a003383bd800ce0f8200338239800ce15e200338512800ce08be003381cc800ce042e00338199800ce08b6003381d0800ce078a0033801f800ce008200338063800ce00ce0033802c800ce00b605688011c11bc004704350011c111400470ab10011c07d40047041f0011c10840047001b0011c073c004704710011c264c00470a1d0011c2734004701f30011c008c00670033001dc1f04007701a5001dc28a400770193001dc1a5c00770331001dc148c007704cd001dc0e6400770113001dc043c007703a1001dc0b0c007702df001dc00fc0077037d0436400ce004600338237800ce086a00338222800ce1562003380fa800ce08420033800d800ce03e60033802b800ce039e00338238800ce1326003385de800ce16e600338145800ce160a003380b1800ce035a003384e8800ce14460033840f800ce0e3a0033810e800ce03c600338180800ce022600338087800ce059200338172800ce072a09f08011c11bc004704350011c111400470ab10011c07d40047041f0011c10840047001b0011c073c00470bbd0011c11c4004700230019c0a2c00670b050019c00e4006701630019c06b40067081f01804008e034a002380c98008e0d2e002382918008e0506002380858008e007202f8800dc10d40037046f000dc11c4003707db000dc118400370bbd000dc07d4003701f3000dc006c0047046d0011c008c006701cd0019c00cc00770445001dc10840077041f001dc04fc00770ab1001dc244400770035001dc069400770193001dc148c0077010b001dc08fc00770ac90470400d608de0035821a800d6088a00358558800d603e6003580fa800d602820035809f800d6001a003585de800d608e200358321800d6050a003583bd800d600720035858a80bea006700230019c07340067001b0019c11b40067000d0019c10d4006701cf0019c2ef4006704710019c11bc006700350019c2ac400670ad30019c00cc00770643001dc0a3c00770489001dc00e400770463001dc0c140077045f001dc248400770ae30606400ce08de0033821a800ce006a00338558800ce0b9a003380f9800ce03ea0033809e800ce003600338236800ce15a600338011800ce039a003383e0800ce08e600338036800ce08e2003381cc800ce039e003383ed800ce08c20033822e800ce08b2003384c9800ce177a0033850e800ce034a00338489800ce0076003385b3800ce03b200338031800ce11c200338085800ce018a003385b0800ce15b20033822b800ce129200338298800ce08b600338235800ce03d2003380cd800ce091a003381e2800ce0b1600338282800ce0066008d803282a8a00c704eb0031c0fd400c703f90031c0f8c00c7071705ad400ee0036003b8236800ee1226003b8237800ee034a003b821a800ee006a003b8569800ee07ea003b80f9800ee03ea003b8558800ee027a003b8011800ee039a003b83e0800ee08e6003b8036800ee08e2003b81cc800ee0fb6003b8230800ee08ba003b84c9800ee177a003b850e800ee139a003b811f800ee16ca003b8085800ee018a003b826e800ee151a003b85ae800ee16b2003b856c800ee16be003b81e2800ee03b2003b80ef800ee030e003b8386800ee0cde003b8247800ee0f7a003b8061800ee00ba065a801ac008c006b01cd001ac006c006b046d001ac11bc006b0471001ac1f6c006b0bbd001ac07d4006b01f3001ac00d4007701a5001dc00ec00c7013d0031c244400c7096b0031c2e6416c9003b8031800ee08de003b80d2800ee121e003b8238800ee0076008d80e6802360f82008d82398023600da008d81cc8023603e6008d80fa8023600aa008d821a80236039e008d83ed8023608c2008d84c980236177a008d850e80236139a008d85148023608d6008d81e280236012a008d811f8023611c2008d82758023607e2008d84b58023607c6008d8535802360806008d8048802360ede008d853b8023608be008d80ec802360e3e008d8426802360cde008d82c58023609a6008d831f8023600fa008d806c802360126008d80468025e0f16009780308025e03d2009783628025e156a009782a88025e0232009785268025e0b820097803a8025e0366009782638025e0c9e02648048c11bc012304710048c2ef4012307db0048c11840123023f0048c25ac01230b6b0048c2384012303e30048c0fc40123090f0048c0734012304eb0048c29ac0123000d0048c073c012301f50048c30340123045f0048c1c7c012304d30048c1d1401230091004bc115c012f0a4303b540256034a009580e6802560216009585b4802560fc60ad08031c11bc00c701a50031c073400c707c10031c11c400c700650031c005c00c70063004ac28a4012b0457004ac0244012b010b004ac2da4012b07e3056840246039e009186068024608be0091800b802460e3e009183a28024609a60091848780246039a009180068024608de00918238802460fb6009182308024608ba0091822c80246177a009180fa80246047e00918470802460926009182758024607e2009184b58024607c60091801c8024614d6009185b5802461486068a800bc11bc002f0471000bc1f6c002f0461000bc2ef4002f01f5000bc07cc002f013d000bc005c0123096b011f400d600460035800d800d608da00358006800d6039e003585de800d608e200358321800d6006a0091803280246181a0091822f802460e3e0091801e80246002e009180fd8024600720210801ac0034006b0643001ac006c006b046d001ac008c006b0079001ac07cc006b01f5001ac015c006b0435001ac073c006b0bbd001ac2734006b0471001ac11bc006b00350048c01f401230091004ac04f4012b06f7004ac1db4012b0285004ac117c012b045b004ac019c1819) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x64b001ac264c006b03a1001ac00fc006b0043001ac031c006b00d7001ac00d400770321001dc08cc0077029d001dc09740077026d001dc0004007703730476400d60742003580d3800d6078a003582de800d603d200358285800d60a6600358095800d603da003584c3800d603ae05d28019c0034006706430019c006c006701f30019c07d4006700570019c10d4006701cf0019c11bc006704710019c264c00670bbd0019c2874006709cd0019c17a4006703350019c1db4006702850019c0cb40067071f0019c2314006707c10019c2bc400670a250019c117c006704730019c085c006703330019c116c006703990019c0e84006703c50019c00fc006700410019c031c006700670019c01640067) (ReplayFast.packedGroup 2 0x3580f9800d603ea0035809e800d612220035801e800d6121e00358013800d6001a00358237800d608e2003584c9800d6177a0035850e800d6139a00358512800d6034e003580ae800d6120e003584b5800d611260035801a800ee06c2003b8137800ee053e003b812f800ee046a003b8191800ee097e003b8000800ee14fe003b802181e5a006b))))
def a15 : List (Nat × Nat) := [(11,0x1c508003fc1c80cf066813807e010), (13,0x1c503f018409c049), (17,0x1c507281f809c049), (25,0xe283c019e0cc03f013809203e), (26,0x38a0ff07803901c20cf066813809203e), (49,0x1c507f837c1a80c105f02ec16e099), (74,0x1fe0fc07c03c41c80cf06082bc08203f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75f0027c0a6c009f09930027c0c4c009f076f0027c1384009f003f0027c011c02d900398236800e60c0a00398245800e6094200398232800e608c60039822f800e608b60039822b800e60ebe0039814d800e61326003985c4800e612a600398189800e60ede00398385800e609c200398023805b2000f05cd0003c07cc000f01f50003c04f4000f00230003c11bc000f00010003c255c000f09f50003c057c000f00350003c2464000f001b0003c015c000f00550003c073c000f04710003c264c000f0bbd0003c2874000f09cd0003c2eb4000f0ae90003c06d4000f07e30003c001c00730011001cc27bc0073029b001cc0c4c00730231001cc1d7c007302f3001cc0b5c0073035f001cc00e4009f039d0027c0e54009f00030027c0df4009f09f10027c00fc009f09f30027c0124009f05570027c016c0ad9000782e68001e03e6000780fa8001e027a000780118001e08de000780008001e12ae000780af8001e1232000780e78001e08e2000780038013e026a004f84948013e0a22004f82828013e028e07be8003c1734000f01f50003c07cc000f013d0003c073c000f00010003c008c000f0bad0003c1f8c000f01b50003c057c000f09190003c2ba4000f046f0003c255c000f09f50003c00d4000f001b0003c015c000f04710003c264c000f09cd0003c013c000f05210003c077c000f05050003c1efc000f03df0003c0514000f07df0003c151c000f01af0003c08c4000f0b930003c1d7c000f02f30003c0b5c000f04c10003c000c000f037d0003c001c0f31004f82368013e0c0a004f82378013e08e2004f84c98013e177a004f850e8013e139a004f80fa8013e02a2004f80c78013e0a8e004f81af8013e0536004f81ae8013e0626004f82458013e1726004f81798013e05ae004f81d08013e0072004f82508013e10f6003e801ac008c006b0001001ac2464006b01cf001ac11c4006b046f001ac07d4006b01f3001ac1f04006b01a5001ac00d4009f013d0027c1734009f015f0027c2444009f00850027c04a4009f08a50027c27ac009f014700ad400d6086a0035800d800d6004600358000800d6006a004f82378013e034a004f83e08013e1232004f80e78013e177a004f82388013e03ea004f85148013e009e009781fe8025e1222009784b58025e078e009781e48025e15f6009780468025e02c6009780488025e012a009784968025e012e009982618026602660996804bc2444012f0515004bc151c012f0ab9004bc2bac012f050b004bc049c0a81009584888025602420b988048c0fd4012300fd0048c206c0123016f02d14023603e6008d80fa8023600ae008d821a80236039e008d85de80236143a008d84e68023608e2008d8237802360c66008d8141802360482008d8155802360662008d826680236042a008d838f8023608be008d822d8023608ae008d801d802360eb2008d822a81f92009f0a290027c10d4009f05e90027c11bc009f01a50027c1f04009f01f30027c07d4009f00570027c014c009f01cf0027c11c4009f09930027c2ef4009f0a1d0027c2734009f05b30027c18cc009f02830027c0904009f02ab0027c0cc4009f04cd0027c1bdc009f03990027c0e84009f045f0027c00fc009f045b0027c031c009f00d70027c115c009f07590027c1154009f07e50027c00ec009f06390027c0454009f01650027c1cbc009f050f0027c0784009f01df0027c20e4009f07270307400d608de003580d2800d60f820035848c800d6177a00358238800d603ea003580f9800d600660035809e800d60b6600358514800d605060035804a800d6007202f88019c0734006707db0019c244400670b590019c25ac16c9000180118000600360001800680006039e000182378000608e2000183ed8000608c2000185de800060c86000183c7800060002003380e6800ce006600358487800d600f200358250800d60916003580be800d6034e0035855d800d60e3e0035837b800d60e26003585ac800d6037e08e08019c0004006700230019c006c0067000d0019c073c00670bbd0019c11c4006701f50019c07cc006702a10019c0d6400670a350019c00e40067013d0019c1734006701bf018a40006001a000183218000600460001800d8000603e6000180fa8000600ae000182378000608e2000184c980006177a0001850e80006139a0001801980006027a0001801380006006a00018124800060d1e0001815080006056e000181ac8000606c6000182348000615e2000180ae800061236000181cc8000611360001811b8000608be0001822d8000608ae000183ac8000608aa000183f2800060076000181b28000607f6000180d58000617a2000182e7800061692000181308000603a600018138800060002004f825f8013e0b3a004f8021800fa00770399001dc264c007703a1001dc0f140077003f001dc0104007700c7001dc019c00770059001dc016c0ad100358019800d6004e00358006800d60f1e00358011800d60036003580f9800d603ea0035802b800d608de00358238800d61326003585de800d6143a003584e6800d6007a0035801a800ee0916003b8414800ee052e003b81aa800ee0456003b8250800ee0732003b8232800ee08c6003b822f800ee08b6003b801d8013e0742004f81e28013e007e004f80208013e018e004f80338013e00b2004f802d815a20077001b001dc00340077078f001dc008c00770033001dc00d40077048b001dc128400770465001dc118c0077045f001dc07cc007701f5001dc0154007705d9001dc11a400770a91001dc015c00770bbd001dc0a5c00770829001dc00f40077022b001dc13bc00770471001dc009c00770355001dc0e640077013d001dc24440077090f001dc173400770053001dc11bc00770993001dc2874007709cd001dc0d5c00770a53001dc2d8c00770103001dc166c0077096b001dc04ac00770129001dc2e4400770327001dc0c740077003f001dc27f400770047001dc013c007707ad001dc1bbc007708e5001dc0ebc0e75) (ReplayFast.packedGroup 4 0x1e006a000782368001e0c0a000780118001e00020007848c8001e0036000780f98001e03ea0007802b8001e08de000782388001e1326000785de8001e143a000784e68001e027a000780af8001e000e003985ca800e60352003980d6800e606ba003981af800e6053600398245800e6056a003983af800e60732003981d0800e6094200398232800e608c60039822f800e608b60039822b800e60eb20039822a800e60072009783b78025e009e0097801d8025e03b200978574818e20073001b001cc00d40073046d001cc18140073046f001cc000400730007001cc06b40073048b001cc128400730465001cc118c0073045f001cc116c0073075f001cc2ef40073029b001cc06a40073035f001cc11c4007309cd001cc264c00730b95001cc0d7400730137001cc04b4007305cd001cc008c007301f3001cc07d400730057001cc2874007309e1001cc24ec00730231001cc277c0075000780008001e02be000782e68001e03e6000780fa8001e027a0007801a8001e00460007848c8001e00360007802b8001e039e000785de8001e143a000784e68001e08e2000782378001e13ea000784ab8001e000e003980ec800e6123600398179800e605ae003981ce800e6072a0039801c8025e009e009780858025e0fc60097840f8025e138e09288027c11b4009f06050027c122c009f04a10027c1194009f04630027c117c009f045b0027c115c009f))
def a16 : List (Nat × Nat) := [(0,0x38a0f006781f809c049), (3,0x38a0cf06681f809c049), (25,0x2000ff07703901a80cf060827808203f), (26,0x38a0ff06781f809c049), (29,0xbf055406082000fa079024811408203e018007c022004), (39,0x7f03901c00d406082b813c08003f01800bc04101e00e0060004), (70,0x38a0fc07c0380198090030013809203e), (72,0x38418a0c105b0278132085), (74,0x4001fe0e406a033c1820bb)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6048003c11c4000f046f0003c0004000f0b570003c264c000f09cd0003c2874000f0a950003c0e64000f003f0003c0394000f0bbd0003c07d4000f01f30003c014c000f017b0003c10d4000f0ab10003c04f4000f00550003c001c0013045b0004c117c001304630004c1224001304d30004c18cc001307d10004c1814001300830004c078c006d000782388001e08de000780008001e16ae000784c98001e139a0007850e8001e152a000781cc8001e007e000780268001e008e000785de8001e03ea000780f98001e00a6000780bd8001e086a000785588001e0b9a0007809e8001e088a000782f18001e00ae0007802a8001e08ae000783ae8001e0ed60007839c8001e13c20007808a8001e138a000782f38001e000e000984d3800261346000983f2800260ba20009822a800260eb20009825480026055e000980f180026006e00828003c2d5c000f09930003c2a54000f03990003c00fc000f00e50003c0134000f004b0003c0124000f00070004c078c001305670004c1634001307d10004c07a4001300bb0004c07b4001304890004c1744001304630004c1384001305590004c00941689000780b58001e022a0007822b8001e14c6000784a58001e03c2000780a88001e02aa000782f28001e157a000783758001e0ee6000781be8001e001200078394813020003000d0000c07cc000301f50000c015c000300550000c10d40003046f0000c11c4000309930000c2ef400030a1d0000c27340003001b0000c008c000300010003c2a54000f05e30003c2ac4000f04a10003c04f4000f05cd0003c001c006b07c1001ac2b4c006b0ad5001ac0fd4006b0035001cc0cf40073028d001cc18cc0073048b001cc209c00730341001cc090c007302af001cc244c00730489001cc121400730917001cc0e6400730463001cc117c0073045b001cc115c00730759001cc031400730455001cc1dbc007307e5001cc00fc00730041001cc035c00730039004bc019c012f0639004bc0454012f00fb004bc2924012f0a63004bc2b94012f0325004bc0784012f018d004bc0d0c012f05c3023c400e608e200398000800e6003600398003800e60f820039801a800e60682003981cc800e608de003984c9800e6139a0039850e800e6152a003985de800e60c6600398244800e608c60039822f800e6004600398006800e6067a00398489800e608b60039822b800e6018a003983b7800e6007e0039856a800e6086a00398558800e60b9a003980f9800e603ea0039809e800e603a200398573800e612b202ca801ac11bc006b0001001ac006c006b000d001ac001c006b0ad5001ac10d4006b0ad3001ac1f04006b01f3001ac07d4006b0ab1001ac04f4006b0023001ac015c006b01cf001ac2ef4006b0a1d001ac2734006b0471001ac2ccc006b0a25001ac249c006b00fd001ac190c006b0245001ac0ac4006b028f001ac0d24006b034b001ac1964006b0489001ac05bc006b0463001ac24d4006b045f001ac151c006b045b001ac05a4006b0457001ac0884006b0759001ac1154006b07e5001ac00ec006b01cd001ac1dbc006b0921055d4001e08de0007821a8001e0002000785588001e0bc60007854a8001e00460007800d8001e001a000780fa8001e03e6000780298001e039e000782388001e1326000785de8001e143a000784e68001e069a000781a28001e08da000783cf8001e035a000783028001e13ee000782698001e06a6000782448001e08c60007822f8001e000e003583b7800d6006a00398114800e60072009781a88025e0732009781e28025e007e009780638025e01ae009785978025e166e009782c28025e0ba6009781d4817520073046f001cc045400730167001cc173400730a95001cc11c4007307db001cc11840073045d001cc264c00730a1d001cc2734007301f5001cc2c8c007309cb001cc253400730b31001cc2e1c007d00358238800d6177a00358000800d608da00358302800d609a600358244800d608c60035822f800d6000e003583b7800d608b6003583f7800d6001a003581a6800d60036003581a2800d608de0035821a800d61562003580d6800d613ee003581a9800d602ce0035814a800d6152a003580f9800d603ea0035802b800d613260035850e800d6139a0035801d800d606a200358591800d6129a0035855f8096a000f00010003c11b4000f06050003c134c000f04890003c118c000f045f0003c116c000f04570003c0034000f034d0003c006c000f03450003c11bc000f04350003c2ac4000f01ad0003c27dc000f03530003c059c000f079f0003c1734000f01f30003c07d4000f013d0003c008c000f0a1d0003c2734000f04710003c2784000f0a9b0003c2e24000f010b0003c2554000f09bd0003c1dac000f02d30003c2b7c000f03510003c074c000f05e70003c0df4000f00930003c000c000f065b0003c030c0e190001800d8000603e6000180fa8000600ae0001821a80006039e000182378000608e2000184c980006177a0001850e80006139a000180008001e006a000782368001e0c0a000782698001e000e003985b9800e6051600398582800e60e3e003980b1800e6035a003984e8800e608be0039810e800e608b60039822b800e60072009784258025e09ae0097807c8025e01fa009780ec8025e04d20097812a8025e097e0097855f8025e16de076e801cc073c00730035001cc11b400730605001cc134c00730007001cc1c7c0073045f001cc116c00730435001cc0004007301f5001cc11bc0073001b001cc2c14007309d1001cc087400730bbd001cc0a2c00730b73001cc008c007301f3001cc015c00730a1d001cc273400730471001cc0ff400730097001cc0cec00730039004cc2db40edd0097848d8025e0bd2009782508025e0c3a009780d68025e02c60097848c8025e1432009785048025e1062009781cc8281a0073091b001cc06b400730163001cc2464007301cf001cc07bc0073003b001cc0ce400730a11001cc06140073092f001cc284c1429) (ReplayFast.packedGroup 3 0x780298001e02f6000784c98001e139a0007854a8001e07320007801f8001e01ca000782f98001e01ae000780638001e008e0007821a8001e1562000782e68001e027a000782228001e0bc6000782508001e03e20007802b8001e00aa000780038006e0272001b809b8006e0352001b80048006e0912001b82318006e08be001b822d8006e08ae001b83ae8006e0ed6001b839c8006e13c2001b80b58006e138a001b82e88006e0bce001b800d8009609160025859c80d0a00370457000dc0e640037003f000dc031c0037004d000dc020c0037006d000dc016c00370ae7000dc1c34003705e5000dc2bcc0037046b000dc1f84003709a3000dc06d4015d00098269800260c66000985598002608d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4710003c11bc000f0b570003c0034000f09930003c2874000f09cd0003c0e64000f003f0003c010c000f00c70003c001c00370643000dc0cf400370221000dc122400370083000dc118c0037005b000dc2b9c0037045f000dc0b340037045b000dc115c01b9000782388001e08de000780008001e16ae0007850e8001e177a000780fa8001e03e6) (ReplayFast.packedGroup 0 0x3c2ef4000f01f50003c07cc000f00530003c0004000f017b0003c2a54000f))))
def a17 : List (Nat × Nat) := [(0,0xe281f809c049), (3,0x7141c00ce03c8138092010), (4,0x1ac42f817807e038010007f03c815008203c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b80eb8026e03da009b825b8026e01ce0564801cc001c00730065001cc11c4007309cd001cc28740073046f001cc264c00730001001cc2d5c00730bbd001cc07d4007301f3001cc014c0073017b001cc2a5400730b9d001cc10d400730ab1001cc178c00730293001cc11ac007302d1001cc181400730395001cc00fc00730097001cc0224007304570035400d6000e003585de800d603ea003580f9800d600a600358000800d602f600358237800d6086a00358558800d60b9a0035854a800d608e2003585ab800d600aa003584c9800d6143a003584e6800d6173e0035822f800d608b60035822b800d60bca003583ae800d6072a0035801f800d6008e00358024800d601ca0035839c800d611e20ba0800dc18cc00370243000dc0abc00370343000dc12240037046305d04001e177a000780fa8001e03e6000780298001e0002000780bd8001e08de0007821a8001e1562000782e68001e027a000782228001e152a000782388001e16ae0007802a8001e039e000784c98001e143a000784e68001e000e001b800d800d6007200358146800d6043e003581a0800d613c20035808a800d602d6003584e2800d6004a003585ca800d61756003584e5800d612a60035801f800d60b1a003584fd800d6009a00358072800d6006a0b28801cc11bc00730435001cc2ac400730445001cc11c400730001001cc2d5c007301f3001cc07d400730057001cc014c00730055001cc1f6c00730461001cc117400730459001cc264c00730bbd001cc2874007309cd001cc00e40137076b004dc07dc0137068b004dc07fc01370223004dc089401370457004dc1d5c01370917004dc2e540137045b004dc22440137045f004dc118c01370489004dc134c01370097004dc0e5401370201004dc2a1401370099004dc078c0137091f004dc27ec0137020f004dc089c013704e1004dc1f4c013700e30309402660226009982d88026602ae0922804bc116c012f045f004bc118c012f0489004bc134c012f0605004bc11bc012f0435004bc2ac4012f0445004bc2a54012f0471004bc0004012f0b57004bc07d4012f01f3004bc014c012f0055004bc1f6c012f0461004bc264c012f0a1d004bc2734012f003f004bc0224012f04b7004bc075c012f0097004cc1bf401330493004cc2e24013301d1004cc05340133088903904025e16ae009784c98025e007e009780728025e09a6009783028025e0b1a009783e98025e03da00978272811aa0073046f001cc10d400730ab1001cc1734007301f3001cc07d40073013d001cc111400730a95001cc11c400730001001cc2d5c00730053001cc0154007301cf001cc1f6c00730461001cc117400730459001cc264c00730bbd001cc2874007309cd001cc278400730115001cc05ac007309c5001cc00940073003f001cc013400730089001cc0394007304b7001cc075c00730097001cc2e54007309cb001cc254c00730039004cc078c013309fb004cc2e940133058d004cc00d401330b2903434025e16ae009784c98025e152a0097801f8025e01ca009782f18025e0942009780f88025e08e6009781838025e113e0097857f8025e0c8a009781a78025e0b1a009780f681392007301f3001cc016c0073005d001cc11c40073046f001cc000400730b57001cc264c007309cd001cc287400730a95001cc00940073003f001cc012400730435001cc2ac400730445001cc2ef400730115001cc2784007301f5001cc04f4007305cd001cc27140073016b001cc00e4012f01e3004bc254c012f02cf004bc0ba4012f037d02b6400e603e60039802d800e600b200398238800e608de00398000800e616ae003984c9800e6139a0039850e800e6152a0039801f800e601ca00398026800e6086a00398558800e6088a003985de800e6022a003984f0800e603ea0039809e800e60b9a003984e2800e602d6003982c6800e603da00398272800e6006a00398594800e604ea0039844580932006b01ed001ac2784006b046f001ac10d4006b0ab1001ac11c4006b0001001ac2d5c006b01f5001ac07cc006b0053001ac0154006b0a1d001ac2734006b00fb001ac1fa4006b01b5001ac00d4007305d1001cc023c00730559001cc15dc0073045f001cc1d04007301c5001cc20d40dbd003582b3800d60fa60035837f80c22004b046f0012c10d4004b0ab10012c05ac004b01150012c1734004b01f30012c07d4004b013d0012c1114004b04710012c0004004b0b570012c015c004b00530012c0154004b07db0012c1184004b045d0012c264c004b0bbd0012c2874004b09cd0012c0e54004b0025001ac2b7c006b023d001ac0a94006b05e5001ac2e1c006b048f001ac09d4006b0b95001ac254c006b045b001ac03ec006b07e9001ac1d64006b01e3001ac27ec006b045f001ac06d4006b0ba7001ac1154006b04cf001ac0b44006b008f001ac1f94006b0675001ac03840fa50025823880096072e002581c98009606fe0025823780096086a0025855880096088a002585de80096022a002584f08009603e6002580fa80096027a002582e680096138a002580b5800960bc60025825080096152a002580008009616ae0025802a80096039e002584e68009613960025818d8009608e6002581838009604b20025830280096113e002583228009601f6002583f4800960b4a0025826980096036a002585d38009601e2002580478009615da002584b881f7a00370007000dc2ef4003701f5000dc07cc00370053000dc00040037017b000dc178c003704a1000dc119c0037046f000dc10d400370ab1000dc2a5400370471000dc2d5c003701f1000dc003400370055000dc264c00370a1d000dc27340037078f000dc0a3c00370349000dc0cf4003708c5000dc088400370b95000dc1ffc003709e1000dc0fec00370433000dc0c14003704df000dc213c003701ed000dc15940037058d000dc039c00370395000dc0e5c003704b7000dc00bc003702cd000dc095c003701d7000dc0744003705a5000dc0554160d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x398157800e605ce00398181800e6003600398594800e6122e003983ab800e6001e00398070800e601be00398071800e6175200398446800e60efe069e801ac11c4006b09cd001ac11bc006b0993001ac2e54006b0bbd001ac07d4006b01f3001ac014c006b0001001ac05ec006b0435001ac2ac4006b05cd001ac2a54006b0b57001ac0154006b0a1d001ac00d4007302cb001cc0e540073003f001cc1634007300e5001cc07b40073001b001cc0fec00730433026f400d608e2003584e6800d608de003584c9800d6172a003585de800d603ea003580f9800d600a600358000800d602f60035821a800d61562003585ab800d6143a0035801a800e60072009b81fd8026e0866009b82c08026e09be) (ReplayFast.packedGroup 2 0x398003800e6177a003980fa800e603e600398029800e60002003980bd800e608de0039821a800e61562003982e6800e60bc600398250800e608e2003985ab800e600aa003983ed800e608c20039822e800e608b2003984c9800e6143a003984e6800e6051a00398245800e6104e))))
def a18 : List (Nat × Nat) := [(3,0x38a0e00670138092010), (13,0x5f81f80e0067030410808003f81b80c806002f015009c041), (18,0x1c5078833812207802f0138092039), (26,0x38a0f9078838019c0a803c01b809c049), (28,0xe283f01e20e006702c015c0ac037018009c049), (75,0x17e438a0f907883380f006102f0138092038), (76,0x8003e41e20ee07203341820a9)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3182be800c61676003180f0800c603b2003183e6800c6026a05468005c11c40017046f0005c000400170b570005c264c001709cd0005c287400170a950005c0e640017003f0005c001c001700030005c10d400170ab10005c178c001701f50005c07cc001700530005c2ef4001704d30005c1224001704630005c117c0017045b0005c115c0017075d0005c1dac0017062d0005c03fc166d000780018001e0bc6000782508001e08ce000782378001e086a000785588001e0b9a0007854a8001e08e2000780008001e16ae000780f88001e001a000780f98001e03ea0007802b8001e00a60007802a8001e1326000785de8001e143a000784e68001e0c86000783c78001e048a000781a38001e0562000781478001e1656000782448001e0c5a0007848b8001e0692000782318001e08f6000781cc8001e08be0007801f8001e08b6000780238001e009a000780728001e08ae000783ac8001e08aa000783f28001e000e000b81108002e13c2000b81828002e109e000b82708002e0aee000b82b38002e0aca000b83748002e0ac6000b80188002e03d2000b80f682d12000f02450003c0ac4000f06430003c1224000f04630003c117c000f045b0003c115c000f07590003c1154000f07e50003c264c000f0a950003c0e64000f003f0003c011c000f00410003c019c000f04ef0003c2afc000f005b0003c2fe4000f05610003c16ec000f02570003c29f4000f01bb05d84000e0bc60003854a8000e08e2000382378000e0002000385ab8000e001a000380f98000e03ea0003802b8000e00a6000380e78000e1326000385de8000e139a000380bd8000e000e000380db8000e0006000b83218002e0f1e000b81228002e0562000b81478002e067a000b83da8002e0912000b80418002e08c6000b81a48002e08be000b83ff8002e08b6000b80178002e08ae000b803e8002e0eb2000b80338002e08aa07e48001c001c00070bbd0001c07d4000701f30001c014c000700010001c05ec0007046f0001c10d400070ab10001c1114000705e30001c2a54000704710001c2d5c000700570001c264c00070a1d0001c2734000700350001c078c000700030005c2e74001700650005c020c0017000b001cc134c00730489001cc118c0073045f001cc116c00730457001cc1d740073006b001cc02240073007d001cc00fc00730067001cc0e54007309a3001cc179400730473001cc2e540131000b82388002e139a000b82378002e1326000b85de8002e03ea000b80f98002e00a6000b80008002e02f6000b80018002e152a000b85ab8002e000e000b80328002e0106000b850e8002e173a000b801a8002e03c6000b821a8002e1562000b82228002e0fb6000b82308002e08ba000b83028002e08e6000b85ca8002e0132000b801c8002e070e000b81ca8002e0726000b82f28002e057a000b82478002e08b6000b822f8002e12fa000b82498002e1712000b82628002e029a000b80a78002e0296000b84b18002e0e42000b83b98002e0f66000b82c48002e001605da801cc11c4007309cd001cc11bc00730993001cc2ef4007301f5001cc07cc00730053001cc00040073017b001cc000c00730a95001cc2d5c00730007001cc019400730083001cc181400730473001cc19dc00730057001cc28740073003f001cc025c00730041001cc011c00730457001cc1d7400730759001cc1ce400730067001cc11540fc90003801a8000e03c6000380038000e177a000380fa8000e03e6000380298000e0002000380bd8000e08de0003821a8000e1562000382228000e0bc6000382508000e152a000382388000e16ae0003802b8000e00aa000384c98000e143a000384e68000e051a000383198000e0916000381218000e055e000385d58000e0912000383028000e0216000382318000e08be0003822d8000e08ae000383ac8000e08aa000383f28000e09de0003855f8000e0072000381a08000e172a000385c48000e0132000380e88000e029e000380a58000e0bca000383b98000e072a000380018220200730993001cc0e640073003b001cc00fc0073046b001cc0104007301a9001cc063c00730067001cc07440a2100358003800d6177a003580fa800d603e600358029800d60002003580bd800d60bc600358250800d6152a00358238800d608de003585ab800d600aa003584c9800d6143a003584e6800d6006a003981cc800e6007e003982c6800e6011200398072800e6078600398426800e60ace00398245800e6016e0039805c800e60f12003980688183a006b0007001ac11bc006b0435001ac2ac4006b05cd001ac07cc006b01f5001ac04f4006b05e3001ac015c006b0053001ac11c4006b0993001ac2ef4006b0a1d001ac2734006b0035001cc0d0400730473001cc0a4400730065001cc1814007304d3001cc122400730463001cc117c0073045b001cc115c007309a3003d400d6000e003580db800d6177a003580fa800d603e600358029800d60002003580bd800d608de0035821a800d61562003582e6800d6088a00358238800d616ae003580e7800d613260035850e800d6139a003581fb800d6172a0035801a800e611ae00398089800e603120039804c800e6123e003984fd800e60072009b80328026e0136009d82b38027603d2009d8324802760a72009d846d802760362009d81f48027607da009d82218027603a6009d82d7802760f56009d8215802760c8e009d83ef802761196009d8498802761206009d803e80276107a009d809d80276085e009d85c28027614ca0512804dc001c01370065004dc11c4013709cd004dc11bc01370993004dc2e54013703f7004dc2ef4013701f5004dc07cc01370053004dc00040137017b004dc10d401370ab1004dc04f4013705e3004dc2a5401370b57004dc2874013700e5004dc037c013700e7004dc00fc01370647004dc17e4013704b7004dc074c0137005f004dc1d4c01370557004dc053c013707b1004dc2e7c01370823004dc23bc0137045f004dc2c740c09) (ReplayFast.packedGroup 3 0x358100800d60ed6003580fc800d6041e00358105800d60f7a00358399800d60d4e07888018c11bc006304350018c2ac4006300030018c001c006301670018c111400630b890018c253400630b230018c2ef400630b250018c06b4006309f70018c0004006309cd0018c2494006301e305944002e000e000b80018002e08de000b821a8002e1562000b80d68002e13ee000b80b38002e0b9a000b82228002e152a000b82388002e0002000b85ab8002e03e6000b80fa8002e00aa000b84c98002e143a000b84e68002e0732000b801f8002e018e000b806b8002e001600318302800c608d6003181e2800c60d26003182de800c607820031805b800c6168e0031848b800c60f1200318362800c6166a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35821a800d61562003580d6800d613ee003580b3800d6088a00358238800d60002003585ab800d603e6003580fa800d600aa003583ed800d608c20035822e800d6143a003584e6800d60c0a00358235800d608e600358591800d6129a003585c4800d6165a00358024800d6009600358072800d60be600358018800d602260035808a800d6021e) (ReplayFast.packedGroup 0 0x358005800d6000e00358001800d608de))))
def a19 : List (Nat × Nat) := [(1,0x1c5070033809c049), (3,0x1c5078033809c049), (5,0x38a0ce03c8138092010), (24,0x38a0f906702c009c049), (26,0xe061c50670138092010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf001ac079c0af5003180af800c6175a00318018800d602a2003580a9800d6028a00358290800d60c06003580ad800d6030a003583ef800d6089a00358500800d607ba003581ff800d607de003582a28127a0063015f0018c0094006309030018c24bc006305210018c0784006301470018c180c006306370018c056c006307df0018c2414006306f50018c0f74006301e70018c14dc006301ed02be4009602be002580a1800960c1a002583018009607b607de8005c1114001700030005c11bc001704710005c264c001709cd0005c002c004b04730012c2e54004b09ef00134002e0006000b82e68002e088a000b80f98002e03ea000b809e8002e037e000b848d8002e02ba000b85788002e0f8a000b82388002e08de000b80008002e16ae000b80068002e00ae000b802a8002e1326000b85de8002e143a000b84e68002e0732000b80038002e001600258235800960742002581e280096007e0025859d80096008e002580638009601ae00258072800960b7a00258384800960d26002582f980096168e0025842180096122e00258227800960afa002582b2800961006002582b08009608f6002580eb8009603c2002580f180096075a0025826a800960fee047e8005c11c4001703990005c000c0017015d0005c07cc001701f50005c04f40017046f0005c000400170b570005c1f6c001704610005c1174001704590005c264c00170a1d0005c2734001703fb0005c2f4400170b490005c002c004b003f0012c0e7c004b0aef0012c1d6c004b06830012c235c004b087702474002e03ea000b82378002e039e000b80018002e088a000b80f98002e027a000b82e68002e03d6000b82388002e1696000b809a8002e0016002580f18009617a2002580d5800961236002582e7800961572002580e9800960266002580958009602ee002581fd800960732002580ae800960002002585ab80096001a0025850e80096018e00258072800960aca002582b38009603da0025805d800960f02002583818009612f60025848180096028e002581f68009607ce002580f3800960f7e00258215800960a0e002583ec800960ad20025804980afa00170bd10005c06ac0017091b0005c173c0017052d0005c102400170ab90005c05dc001703fb0005c057400170bf30005c056c001703df0005c050c001701470005c1f7c001709030005c150c001703d30005c0f64001703ed0005c2bd40a79000782388001e0732000780f58001e0006000780f98001e03ea0007809e8001e1236000780ae8001e0b9a000782228001e08de000780008001e16ae000783ed8001e08c20007822e8001e13260007850e8001e139a0007848c8001e035a000784dd8001e120e000784498001e15de0007801f8001e018e0007806b8001e000e000b82358002e13f2000b809a82d2a000f01ad0003c0e64000f03c50003c1a4c000f05bd0003c2d1c000f044f0003c15f4000f01d70003c0784000f05470003c04d40a21000382388000e08de000380008000e16ae000380f98000e03ea0003802a8000e086a000384c98000e143a000384e68000e152a000385588000e0b9a000380018001e000e000b80d68002e13ee000b80058009607320025801f80096018e0025807280096004a00318598800c60be600318235800c6078a00318349800c6167a003182de800c6167600318384800c6168e003183c4800c6167e0b408012c11c4004b046f0012c0004004b0b570012c264c004b09cd0012c2874004b0a950012c002c004b03990012c00fc004b00d70012c031c004b00070012c000c004b04350012c2ac4004b01ad0012c27dc004b01670012c1734004b04450012c178c004b01f50012c07cc004b00530012c0154004b0bbd0012c0764004b00130012c1814004b046b0012c0f14004b06930012c16f4004b03c10012c02dc004b0b470012c245c004b06c50012c2cd4004b057d0012c151c004b01e10012c04d40f99001383168004e0c7a001383ae8004e08c60013822b8004e08be045a8005c000c0017046f0005c10d400170ab10005c178c001700010005c07d4001701f30005c014c00170bbd0005c002c00270b230009c11cc002702910009c18140c59000b80058004e000e001380018004e08de0013821a8004e1562001380d68004e13ee001380b38004e0b9a001382228004e152a001382388004e0002001385ab8004e03e6001380fa8004e00ae001380298004e00aa001383ed8004e08c2001384c98004e177a0013850e8004e139a001380128004e08d6001382398004e165a001385928004e129a001385c48004e0082001380238004e009a001380728004e002600318593800c60dfa00318249800c604a20031822b800c6134e0abe8009c2d5c002705f30009c264c002707390009c1224002705d10009c118c002708f30009c003c0027045f0009c2e84002705bb0009c158c002705610009c116c002700a50009c029c0027036d0009c115c0027049b0009c004c0ec50025800580096000e002580018009608de0025821a800961562002580d68009613ee002580b3800960b9a002580f98009603ea0025809e80096088a002582f180096152a00258238800960002002585ab8009600ae002580298009600aa002584c980096177a0025850e80096139a00258302800960c16002585988009609a60025830480096007e0025853f800960912002581ca8009608c60025822f8009608b60025822b800960bca0025853e800960eba002584d1800960ec60025808980096136a002584918009609de002584a6800960ba2002580f180096015e002581a78009601c60ba08005c001c001700030005c11bc001704350005c2ac4001705e30005c2a54001704710005c000400170b570005c07d4001701f30005c014c001709930005c2ef400170a1d0005c27340017000b0012c00d4004b04d30012c1224004b04630012c117c004b045b0012c115c004b075d0012c1dac004b062d0012c0454004b00250018c00c40073003f001cc11cc1661) (ReplayFast.packedGroup 3 0x9b83558026e1206009b82f08026e131a009b80ee8026e119a009b822d8026e113a009b822b8026e0ed6009b80348191a012f015f004bc0614012f092f004bc065c012f08a7004bc1834012f0159004bc0f6c09f5003980af800e6081e00398208800e6080e00398409800e611b6003981f7800e6125e003980a1800e60c1a003980ac800e60366003981ed800e6036a003982dd800e609f600398345800e60a92003980dd81582006b0471001ac0e84006b046f001ac0fdc006b07c5001ac0004006b01f1001ac073c006b0993001ac2ef4006b0a1d001ac07d4006b01f3001ac075c006b07d5001ac104c006b04b7001ac2a4c006b051d001ac122c006b07a9001ac1044006b047f001ac204c006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b85c78026e13ea009b80af8026e12a6009b80978026e026a009b808a8026e0082009b80238026e0072009b84828026e082e009b820c8026e03aa009b84048026e01ae009b80448026e0742009b80948026e1712009b80e78026e143a009b81f78026e07ce009b80f38026e131e009b85ad8026e1676009b804b8026e0a42009b80f08026e031a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9b85de8026e08de009b82388026e1326009b83ed8026e08c2009b822e8026e08b2009b80008026e16ae009b80018026e0b9a009b81fb8026e172a009b80138026e088a) (ReplayFast.packedGroup 0 0x9b80f98026e03ea009b809e8026e139a))))))
def a20 : List (Nat × Nat) := [(1,0xe2833809c049), (3,0x3b587141e20e106681e409c049), (5,0x1dac38a0e1066817809c049), (9,0x1c08d5e0ce04f01fc0be054), (18,0x1e20ee07583781b80cf066823c10804e), (24,0x2f810007e03e41e20ee07203801bc0d406783341900c505e02e014008404001f409c03c), (26,0xe041c50be05801f80f907883901c00df06e835014008403e817809c049), (28,0x5d208f04402000f907883b81be0dc06b833c19a0bc05c02b014009e04802100bc04e02480f8060020), (75,0x7d03e41e20ee07483901b80d606783341940c805d02c415c0ac04e024010804e), (77,0x7020e285041f20f5070037c1b80cd03e817809c049)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39850e800e6139a00398036800e600720059801f801660e0a005981c580166071a005981ce8016607360059802a801660176005983c68016610e200598028801660756005982bc8016601a60598802ac01b400ab0471002ac0e6400ab046f002ac000400ab0b57002ac1f6c00ab0461002ac117400ab0993002ac287400ab09cd002ac07cc00ab0055002cc2f5c00b30575002cc024c00b30061002cc01fc00b30a7d002cc2a1400b30553002cc116c00b30495002cc1d8c00b307f9002cc1d6c00b3097702464015608e200558237801560002005585ab801560fb6005582308015608ba005584c980156143a005584e68015603e60055802d8015617f2005583358015614fa005585428015608b60055824a801560ec6005583fc801560eb6005584bb8123200a305bd0028c03ac00a305670028c0ef4087100398036800e608e2003981cc800e603e6003980fa800e6027a00398001800e608de00398000800e616ae00398006800e600aa003984c9800e6143a003984e6800e6008600398025800e600a200398044800e6018e00398072800e6109a0039825b800e60aea0039853d800e600ba0039802d800e617f20039848b800e60ad200398294800e60d320039823d800e6071a003981c7800e6070200398279800e601760039805b800e600720059802c8017e119a005f822f8017e08b6005f822b8017e0bca005f806e81daa00b30471002cc11bc00b30b57002cc1f6c00b30461002cc117400b30a1d002cc273400b30073002cc0eb400b303ab002cc159400b309dd002cc0efc00b30a7d002cc2a1400b3096d002cc116c00b30495002cc1d8c00b307f9002cc1d6c00b309750246400e60b9a0039826a800e611320039839d800e608be00398039800e608b600398420800e608ae003982f2800e6108e076a801bc11c4006f0399001bc11bc006f0001001bc2d5c006f000d001bc07cc006f01f5001bc0154006f0993001bc2874006f09cd001bc0e84006f03c5001bc00fc006f00c7001bc035c006f00e5001bc2cec006f0693001bc16f4006f0709001bc17cc006f00b9001bc2d1c006f0917001bc113c006f047b001bc17b4006f04d5001bc01c40e7500358238800d6001e00358239800d6073200358005800d60b9a003580f9800d603ea0035809e800d6088a00358001800d608de00358000800d616ae0035802a800d613260035850e800d6139a0035848c800d602be0035801a800de08d6003781d0800de078a0037801f800de008200378063800de01ae00378072800de167600378349800de0b7a00378384800de168e00378227800de0afa003780eb800de03c20037801b800e60a220039828f800e6025a0039809c800e603be003982b4800e600b200398036800e600be00398037800e60dda00398252800e616a2003984c5800e60a7600398257800e603660550801bc11c4006f046f001bc0004006f0b57001bc264c006f09cd001bc2874006f0399001bc0e84006f003f001bc031c006f03c5001bc000c006f0919001bc07cc006f01f5001bc0154006f0137001bc044c006f010f001bc1484006f01df001bc15a4006f006d001bc1eec006f0661001bc21ec094d00358001800d602be00358222800d6123200358238800d6001e00358239800d6073200358005800d60b9a003580f9800d603ea0035809e800d608de00358000800d616ae003580e7800d61326003585de800d6143a003584e6800d60352003580c7800d613f2003582c1800d613ea003584ab800d6103e0035809a800d6022a003580ef800d6140600358232800d6094200358245800d6006e0035803682f5a001f01f30007c07d4001f013d0007c1114001f00030007c11bc001f04710007c264c001f09cd0007c0fdc001f0b950007c009c001f0b8f0007c057c001f09530007c04bc001f000f001ac257c0021000f82378003e0006000f80138003e088a000f80af8003e08e2000f84e68003e1326000f85ca8003e171e000f84a98003e022a000f82e68003e03ea000f80f98003e027a000f84ab8003e13ea000f80058003e0002000f85ab8003e0fb6000f82308003e08ba000f85de8003e143a000f82358003e006a000f81ca8003e170e000f84578003e0bca000f82478003e0bb6000f822d8003e0eba000f83b58003e08be000f8007800e608c600398232800e6094200398245800e600ca00398411800e601020039803e800e6111a003983bf81d6a006b0471001ac0e84006b046f001ac000c006b0027001ac1114006b015f001ac2734006b0993001ac2e54006b0b8f001ac254c006b0115001ac04a4006b0135001ac04bc006b0b89001ac27d4006b03f7001ac1734006b01f3001ac07d4006b013d001ac0004006b0b57001ac073c006b07db001ac1184006b045d001ac1164006b0bbd001ac2874006b003f001ac0104006b0047001ac0224006b00d7001ac00c4006b0035001cc00e4012f0905004bc2024012f0419004bc105c012f009b004bc025c013b0a93004ec12f4013b0549004ec03cc013b0961004ec0554013b03e5004ec1434013b0b5b004ec24bc013b059103e14025e08de009780018025e004e009782228025e02be009782388025e139a009784c98025e172a009785c78025e12a60097808a8025e0252009780978025e1712009784fa8025e0b9a009780e78025e013a009784978025e032e0097804b8027e0c1a009f826e8027e0d6e04fa804ec11c4013b046f004ec0004013b0b57004ec264c013b09cd004ec2874013b03a1004ec00fc013b00e5004ec0224013b0003004ec009c013b0445004ec057c013b0b95004ec2e3c013b0953004ec0454013b0b89004ec1734013b01f5004ec07cc013b013d004ec255c013b09f5004ec0fdc013b0055004ec10d4013b07db004ec1184013b045d004ec1164013b0521004ec14e4013b050d004ec0634013b01e9004ec074c013b0903004ec10e4013b01dd004ec1bd4013b0199004ec0334013b0159004ec06d4013b09ed004ec1eec013b0647004ec19940d19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xabf001ac016c006b0bf9001ac16ec006b0561001ac094c006b0a7d001ac06ec1761000f82388003e08de000f80008003e16ae000f80068003e03e6000f80fa8003e00ae000f84c98003e177a000f850e8003e139a000f82228003e027a000f82e68003e0016000f8007800d608e6003581cc800d6006a0037801b800e608d60039801c8016609160059841480166052e005982508016608ca005982318016608be0059822d8016608ae0059802980166007e005980238016602da005982778016609c2005981158016613c2030c8029c0e7400a7039f0029c0bbc00a7083f0135400e608e2003981cc800e603e6003980fa800e6027a00398237800e60002003985ab800e600a60039821a800e61326) (ReplayFast.packedGroup 2 0xde1326003781cc800de007e00378023800de0ac2003780dd800de0082003782dd800de08ae00378033800de157e0037802d800de17f2003783b1800de17620a7c801ac264c006b0399001ac00fc006b0047001ac0104006b0457001ac1db4006b0067001ac13bc006b))))
def a21 : List (Nat × Nat) := [(7,0x1dace041c5066817809c049), (26,0xbf00f006603041000790380178098049022810407c03c018007c022004), (27,0x2fc155018208003c817809204502080f807803000f804401c004), (40,0x10007f03c81d80e806b02f012407c038), (41,0x1fa0f0070033418207c038018008203d), (42,0x1c506a01e40e806102f013809203a01b00b0038014)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4382f48010e0c12004382508010e0006004380008010e16ae004380f88010e177a0043850e8010e03e6004381ca8010e007e004380248010e11e2004383ac8010e08aa004383f28010e0072004383b18010e10b2004382458010e0086004b80e88012e00ba004b80328012e00b6004b83b58012e0ada004b807d8012e06fa004b82f38012e1266004b80868012e097209e28021c07cc00870a1d0021c11c40087046f0021c000400870b570021c264c008709cd0021c07d4008701cf0021c134c0087000f0021c1c7c008700350021c11cc008700050021c0e540087003f0021c0224008704350021c17a4008704a10021c07c400870bbd0021c000c0087045f0021c116c008704570021c1824008700490021c23c4008707590021c1154008707e50021c00e4008707630021c21640087048b0021c12dc0087075d0021c00bc008705750021c11ac008700690527400e608e200398237800e60002003985ab800e61326003984e6800e6143a003981ca800e6007e00398024800e60086003985de800e60eba00398001800e603e6003980fa800e600ae00398439800e6157e003985d2800e60ed6003985788122a000b09930002c2e54000b03f70002c117c000b045b0002c115c000b039d0002c0e7c000b03a10002c0e6c000b0a7d0002c179c000b075b0002c11ac000b05e10002c10cc000b054d0002c175c000b0a890002c1004000b09310002c2414000b07630002c102c000b00050475400d6039e00358269800d6001e0035838f800d608be0035822d800d608ae0035821a800d60bd200358250800d608e200358237800d60002003585ab800d603e2003584c9800d6143a003584e6800d603ea003580f9800d6006a003981ce800e6073e003981d0800e607360039853e800e60eb600398235800e60bc2003980e1800e610ee00398049800e617f2003983b1800e60ff2003984f3800e609160039803682f5a006b0471001ac0e64006b01cf001ac134c006b000f001ac1c7c006b045f001ac116c006b0457001ac10d4006b05e9001ac1824006b04a1001ac000c006b046f001ac0004006b0b57001ac264c006b0a1d001ac2734006b01f5001ac07cc006b003f001ac010c006b0089001ac031c006b0035001cc122c0073006d001cc020c0073084d001cc12dc007301d1001cc01740073005b001cc2fe40073076b001cc075c00730569001cc1c34007305e5001cc13cc0073046b001cc0fcc00730111001cc037400730763001cc0fec007301a9001cc1e44007300fb001cc205c131500358238800d608de00358000800d616ae003584c9800d6139a0035850e800d607320035801f800d6009a00358025800d60092003585de800d608ae003583ae800d6000600358006800d603e6003580fa800d600ae0035821a800d615e2003583b5800d6006a003980d6800e602c60039801c801660eb20059822a801660fca00598277800da007308f3001cc23c4007302a7001cc29f40073081f001cc07840b4d) (ReplayFast.packedGroup 4 0x4382358010e0112004383ad8010e00ea04b6801ac264c006b0b95001ac265400b5000f80018003e08e2000f82378003e0002000f85ab8003e001a000f821a8003e039e000f84c98003e143a000f84e68003e03ea000f82698003e001e0035838f800d608be0035822d800d608ae0035801a8010e08e6004381fb8010e172a004380028010e0086004b82f28012e132a004b802d8012e0212004b81968012e0096005985d28016600b2005d83b180176009a076a802dc044c00b70189002dc24a400b703cd002dc0f440d41005985de80166039e00598269801660e3e0059822f8016608b60059822b801660eba0059821a801660bd2005980068016603e6005980fa8016600ae005982378016608e2005984c980166139a005983ff801660eda005980178016600fa00668026c0444009b00ef0026c03ec009b0a330026c2e5c1029004b80ed8012e139a004b82378012e08e2004b84ca8012e1326004b85ca8012e07ee004b80018012e039e004b80fa8012e03a2004b80328012e0ed6004b84f08012e0222004b80248012e1606004b82688012e0992004b81fe8012e1312004b81e88012e0f2a004b83c28012e01ee004b82618012e0d420bba8024c0444009300ef0024c1694009300fb0024c28cc009303cf040a4010e03ea004382378010e08e2004384e68010e039e004382698010e001e0043838f8010e006a004382398010e000a004384c98010e172a0043822f8010e08b60043822b8010e086a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f81fb800fe0002003f85ab800fe03e6003f802b800fe039e003f850e800fe0086003f83b5800fe00ca003f8020800fe007e004783828011e0e16004780e58011e0716004783ad8011e0b6a0047839b8011e09a2004781fe8011e0ec6004783fc8011e1516004784bb81eba008300410023c011c009700150025c1ce40fc9004382388010e03ea004382378010e139a004380018010e001a004380078010e0f1e0043801a8010e0bca004381ca8010e08ae004384c98010e172a004380008010e16ae004380f88010e039e0043850e8010e03e6004384f08010e022a004384998010e02ca004385808010e0bce004381fe8010e1232004381ce8010e078e004381e68010e153a0043801f8010e1462) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f84e6800fe0006003f8006800fe001e003f83c7800fe006a003f82f2800fe072a003f833b800fe08ae003f83ac800fe08aa003f85de800fe0eba003f84c9800fe172a) (ReplayFast.packedGroup 0 0x3f80fa800fe08de))))))
def a22 : List (Nat × Nat) := [(2,0x76b32e03e418a0c1024810407a030), (7,0xed67020e2817809c049), (26,0x7c83c419e0c506082a4082030), (28,0x1c08dda5d02aa07140bc04e02480f0052019), (31,0x1dacbf01c507c835019806102f0138092041), (32,0x2bf05040bc05002480f8060029010007c022004), (36,0xd0066032018a0c105c02a4132091), (38,0xcf066032018a0c105c02a4132091), (45,0x8003e41e20d406783141820a9)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1546 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1546 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1546 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1546 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1546 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1546 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1546 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1546 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1546 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1546 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1546 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1546 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1546 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1546 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1546 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1546 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1546 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1546 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1546 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1546 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1546 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1546 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1546 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1546 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1546 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1546 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1546 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1546 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1546 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1546 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1546 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1546 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1546 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1546 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1546 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1546 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1546 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1546 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1546 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1546 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1546 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1546 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1546 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1546 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1546 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1546 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1546 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1546 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1546 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1546 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1546 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1546 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1546 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1546 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1546 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1546 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1546 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1546 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1546 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1546 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1546 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1546 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1546 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1546 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1546 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1546 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1546 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1546 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1546 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1546 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1546 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1546 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1546 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1546 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1546 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1546 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1546 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1546 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1546 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1546 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1546 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1546 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1546 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1546 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1546 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1546 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1546 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1546 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1546 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1546 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1546 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1546 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1546 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1546 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1546 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1546 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1546 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1546 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1546 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1546 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1546 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1546 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1546 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1546 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1546 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1546 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1546 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1546 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1546 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1546 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1546 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1546 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1546 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1546 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1546 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1546 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1546 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1546 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1546 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1546 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1546 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1546 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1546 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1546 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1546 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1546 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1546 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1546 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1546 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1546 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1546 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1546 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1546 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1546 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1546 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1546 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1546 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1546 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1546 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1546 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1546 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1546 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1546 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1546 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1546 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1546 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1546 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1546 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1546 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1546 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1546 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1546 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1546 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1546 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1546 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1546 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1546 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1546 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1546 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1546 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1546 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1546 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1546 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 17, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1546 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10449) : outRef i%2≠0 → outRef i/2<1546 ∧ newAt (outRef i/2)=i := by
  by_cases he0_82 : i<5248
  · by_cases he0_41 : i<2624
    · by_cases he0_20 : i<1280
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
          · by_cases he15_17 : i<1088
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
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
      · by_cases he20_30 : i<1920
        · by_cases he20_25 : i<1600
          · by_cases he20_22 : i<1408
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
            · by_cases he22_23 : i<1472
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
              · by_cases he28_29 : i<1856
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
        · by_cases he30_35 : i<2240
          · by_cases he30_32 : i<2048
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
    · by_cases he41_61 : i<3904
      · by_cases he41_51 : i<3264
        · by_cases he41_46 : i<2944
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
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
        · by_cases he51_56 : i<3584
          · by_cases he51_53 : i<3392
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · by_cases he54_55 : i<3520
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
          · by_cases he56_58 : i<3712
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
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
      · by_cases he61_71 : i<4544
        · by_cases he61_66 : i<4224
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
        · by_cases he71_76 : i<4864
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
  · by_cases he82_123 : i<7872
    · by_cases he82_102 : i<6528
      · by_cases he82_92 : i<5888
        · by_cases he82_87 : i<5568
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
            · by_cases he84_85 : i<5440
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
        · by_cases he92_97 : i<6208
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
              · by_cases he95_96 : i<6144
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · by_cases he100_101 : i<6464
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
      · by_cases he102_112 : i<7168
        · by_cases he102_107 : i<6848
          · by_cases he102_104 : i<6656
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
        · by_cases he112_117 : i<7488
          · by_cases he112_114 : i<7296
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
          · by_cases he117_120 : i<7680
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
    · by_cases he123_143 : i<9152
      · by_cases he123_133 : i<8512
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
        · by_cases he133_138 : i<8832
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
      · by_cases he143_153 : i<9792
        · by_cases he143_148 : i<9472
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
          · by_cases he148_150 : i<9600
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
        · by_cases he153_158 : i<10112
          · by_cases he153_155 : i<9920
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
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
          · by_cases he158_161 : i<10304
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
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10449 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10449 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10449 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10449 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10449 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10449 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10449 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10449 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10449 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10449 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10449 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10449 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10449 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10449 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10449 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10449 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10449 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10449 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10449 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10449 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10449 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10449 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10449 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10449 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 10, newAt (1536+i.val)<10449 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1546) : newAt i<10449 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
