import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x6a95aa40cd83356a85a970659aae6aa01926a89aa0afb6be7af76bd3af16bb4ae9eb953e64f9a3e717aa62fd9165e90f333c8cf2a534abdcaecd33233daba5af42bc2aec6ba44d4934e0f103c34d2d1ccae86b8f170ccf20ed0ced33a4328290021617241fa07d038c0e2447a0de432a else (if page < 2 then 0xb0babfb76e2c2dafeabe1af5ebc9aee5c8253c94ee53bd4f15429c4c5415c45541dc47507941d50b1b9150a94296e3d3114c4131f4c6d31a76c2bf9af82b983d1cf4638c0c8931dcc836df5c1b6c65b786ddebf8af7ebb770845a816905e21785c386cfdc22706abf712204876aa4486 else 0x6aedac46b0dac19b35a7e69eda7c69f669c9a968779a6287d9a6a8739aba880a4266a4604a90a5b4a437914642b9172430911e76aa002223a00e0ed83b20eb93ea5e4978e20893fe0d794020d385ca3288c8a29a8a52293877a1dd877218082799f367d1a0167d5a02aff6bfc6169d04)) else (if page < 5 then (if page < 4 then 0x4c851de45dcf623414a652750894123033b08e019ca822b1da826b1fa7769b5ad72992a646994ac0ab45ad62916a47e915a48aaeaace6890998aa9699ba66dabc6ae2a986481921248692024838c6a2b08abea2a8ab6a29a8a222ba9da227a9ce197a89ea258656a1ea8760f383c2a3c else 0x3b18e9739c8e6f39b8e59367cd873618d572cf8b3b2cdcb362ca4b222c84b1c2c14b032bb0aea2ba0ae62b84ade2b70acd2a9493c24c092c24ac90e23599c9a861a9479c9e687945e4d78cddeb7765dd17715d9f75cdd287445d0573c9cdf7301c896e49b466cb995363497b55449362) else (if page < 6 then 0x6c21b066bfdafe6bf5afc6bedaf16ba1ae66b91ae36b81adc5f517ce5f356a45a71695522547851c146f51a9468518944b51213cd4f293c64f153c44f0d3c04efd3be4ef53bc4ecd3b24ec53b04eb13a74e5538e4e3138b4dcd3724dbd267499925f497925d497123a48c521d4320ed7 else 0x340dcff3405cfd2989aaf6ab5aac04958be38a1412607d7a931a52fc5bac9d345d98d1273516f45b966b45a1162430c9bb23343870de03750dc021b07dc18305a014b0502c79b1dac6878dde2077fdd4c74f9d3d74f1bac6ea5ba16db5b6b6da9b686d99b656d8db626d7db5e6d71b5a))) else (if page < 10 then (if page < 8 then 0x3f154b1a96905057395aead5a744a8e2a37a8dab2bac9eafda9de50ca91a4c9a8d2a33a8caae4ab45fd7995a83d98fe9b4995683ca58a6499f4a94fa3d27caa3ce4aa930a742a3661f687921df828a0458089ffb7fbe0a77fc1fe178ad6707889e1e4d7ddcc476d1da76c91716ad1ab3 else (if page < 9 then 0x4c95c406d510d94f95dbb5096c693d294f5003000f86dc8c400789a45b754994f4527b6055d64725dc122d3ddae7631d8b73ddcad6dd1e147725dc86c41e49792a9e16fe9e6d798ec75b1bec67b19ac63b18ac61b182c5fb17ac5db16c04105d0f778c0e0929b46a7e32f6304aa7aa6c else 0xac3251f947a606842e0f888ca0fe9be26fca5069d0a74a2da8b3e2e982527847aa6a0579b206170deafa103ec7362951365d753fe02e699c930d8825e714178999fd94b99e762c29b8c32edd7ab1b0ef736e4b477539e41946607e8c0003a7a2e2317b05eb64ff551f53edb5856d18a3)) else (if page < 12 then (if page < 11 then 0x8f610cba5fc2a5a540aff972dfacabe5f65ab2e50430255ba8b1941f62bc55b4139059445513810d82d60b444405e2c45c63e58fb13bc00014615cd57415d2154c56e0a5028d8b2a0008f82700a4e284999e26fea78a24c946a9e3a79eb17a6b667b852275c9fd25ff9de5d0697729cf else 0x6bbd8ae70fc8dd4432c710a31d786b75c44026c9417892c7463b1c8c724048470b453070a29199be4c879bee93e819dda23cfd4447635c136dd5b764f4d27d70518175b7d49b6c4920974bcbbb723dcc972698a85dd8232818d28144a519274a42a84fa8975619cb5e46d8f2d9bf65ca) else (if page < 13 then 0x82626a20885b536c04c2214453098f0d327277a13f9100b5a7981e092ac4b3c2a3de03523910e54880a615058e7428450d162930713dc2d74501411914d59570bd4f406323de5ea14003ee1c29a4e550193a1e1075e4f530c12c6d442c94261411d4474cc667589c2c7275427a1e5aee else 0x1396adb3e5aa4d7314a097681c24accd5b0258019fa4ad930819695a7079cc37f4c5e40840c8867366ce4d8cb9584785926775d9b0686ad959956c603023ee597a2c944b444860c159d40a902730411e03bd5c9f63c22f390097ae53e5c3e712e47475f8fa23034fd20f8c4332fb8cc4)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x454542392a62e73f1130c9fb223e8fe1e120661d759cdcde0812d338371691baaccfa34f051a516356bfacc59e5101411b5140fb43cf08f5710904141623f93ebe918649db674f38b517550ee336e90b642dce437609de5789843b16609078db8f6f9185ccd71750403d085163201895 else (if page < 16 then 0xebdeb24b44a289bc1cd08dc4dfe5c41a8b7ab0c8b7a55e8c88f5f4a7d1cfce7d1a3e58b10b4152360737bf6902a6edeff2331efe8b15e785c4a10887ad8f5637c0c172829e913e98d7638159ea7451d956b4ff3866c566ab31847a149464705931c45e09c425edd2b8078fa8806c54a else 0x3f56380317e7d814091322e9044e5c396fb8e042c6a41c1b62fbc5005dca462a728b5370f159f383c9794c2a5cca7ca9c32e0d2b50eb950347557874a104497cdcc2b369da0aa99e7f69ca1c2798426718db59ed2e764758fddd437921dfc64bceda630dd42751d2b202900a506adc7d)) else (if page < 19 then (if page < 18 then 0x69dd4340b262ea68f5b950a6553e297d1a4732d2e874b5e11783cf303f31c1174d9cc13028558704019b408d0467af55977919c264109f3b7b48c7e89d62d60a7e3cc566d8cb76c5da97a8ec6a74cab265185da37d165157a4df42153cfa12eb45874ba4f7040e12a33e14f863f04bea else 0x6efa6dca70a90d6ee63e1a1529c13ba1a465b85f916ef5d2e9bb5fc9a1f9fad75dd907aa4a66ca362630ab29f97a94a8939d6e2e87f35f839b0eaa87876aa99b12ab5abb688d9af6ac6ac8ec773be69afa710943a3e133150ada03a5a12e756f9f936490f8256853064fe4d1a68e5a44) else (if page < 20 then 0x3f195936f919294514f6e6fd5f5e56518c96f31c0f3d393dd76f2c5a3232c59443d3194d5d58a0471ea267c558c563a0721471ee28c7e62f158c0ac55adc02038940193ee2f29b520108b0dffd7d7c0a3766a6b9a354d9d9ba2aa786900bba42c50f500dd847e61f587efd1e47b9df94 else 0x6d3464260addea0444bf845a62c2634e235784dccf4dea602994a65178ecf5f47ccbf747d17913d043033e9c5a568d9a315bbc8f703bde277979d552649c1d067a3fe91e68123f0dd9e70b95983d25e0775049e16fe1c154660d044e084346ed66ff3b9d9fa6925a3b6fed9f8a7a9a45))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x4ae9b9f53a53036e9c30c2e417ad6934a2a7ce57747b8ea4f871e0644bedab1409a9046499e5a945e9676449d763f9d6aa30196ae875a99f5f0933079ea6536ac95e62edde255b899176f08d6255d9d307549cc2947044d7499de49119bea6311b4b2fed92a94858916d314d86d39568 else 0x98959f07581d614f1dfa8913557c631522b55b25f755b952e4b6d2df4b792d67654980502dae13ea63d46c5d5666fa5d4a576009a4fde30b3f34b4e1a3017e2371bf03304963255022336d42ce2fd9e3c8050f6c6468fcf40855b254d8fdb9420c2e2fa5a544afdf3f3dccb342a1db99) else (if page < 24 then 0x81c1a117ab5f317a79eaf8671ea4556e3d105bd7404601b737578c6f9ec5ecf6bb419d61015bb87a12b46330008682dd4b13ed5170264fbc4095055a9a261d8df9f2f7af22c197fa81a68e9da538d5e0e782287b6c1de0a029d92c8f8da0d16aa913561d585750053d030aa1f78e4b48 else 0x18cf1b53cc8a225c4cfa5a141a827fd67d2e9e8fe018107b63adeb74aa42d44c552e057093d86881a167cd5f877cd1f1a5f920ab4a9e2307cd9fcc02b5d31556576a54a184481059e788be1aa8dea37b54820a87a220ae1178a2f334955a447dc4f45191313eecfb93ee90041a3a999)) else (if page < 27 then (if page < 26 then 0x61c8a0685cc4b3180c4c3124bd62f01a2c3114bbe68a9a2850c0bd4552cbf404694a41a74ba205b14a73048e8303c0b712dc14ea2da85862dacc382630f8b528da155298c3b30e45063e394a850bc3a82de4af3944850e16f01503d74f4833fc8a8647e42891283a25fe64310ed8f98 else 0x9034fdc698d9382fe4b8e7d40b97a590c41314ce64315460e3151e3a5590c56724cc525fc528945252aa2e28fda2ff156364d593630553f32efdade62f58d8318643447c1fa0142dfc83110a922bd1a2631415492588c4e304c0869a80c4a2e60c4f2f54c513050c4303c95213134b67) else (if page < 28 then 0x5711f4d55ed81a54fd5885574c403fd951d54715843109024804a3e73160bfa2ff64078fa28f655566d255f95896e5d54d401954e74d18d5549ceee564a3ff8ff159171295869461a688ae1f1b32842f953c17084fe1550689d5c390018a48058bc354c437fa441a0009554a24fc9552 else 0xb1e957a55e4106041c0e30421540)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xb10586668eac41b1063933ec9a3b747559bb106c41b106c4152eac415456c41b106c415442c41b1053ef49f5592625d3ce405d8e58d193598e4551434acb96228954c5e052bf6764bf4b10528d8d123433ed0c203ec154e2ef1e0a55293cf561559a8f199fc3e223cc55559eb0001556 else (if page < 2 then 0xb106c41b106c41b105f0fb106c41b106c41b106c41b106c41b106c41b106c4149e2c41b106c41b106c41b106c415400f47b105281b106c419002c417a46c41b106c4105aec41b106c41540ac41b106c41b1054bc3e76c41b10416a0be53c85598f4554855575458fb3550ec41547e340 else 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41)) else (if page < 5 then (if page < 4 then 0xb106c41b106c41b106c41b106c41b106c41b106c413bd2c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c413ed6c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106008b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41151ac41b106c41b106c41b106c41b106c410412c41b106c414f8ec41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b105f0eb106c41) else (if page < 6 then 0xb106c41b106c41b106c41b1053e4b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b104ee7b106c41b106c41b106c41b106c41b106c41b106c41))) else (if page < 10 then (if page < 8 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else (if page < 9 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c4197cec41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41557ac41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41)) else (if page < 12 then (if page < 11 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b104f69b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b10639db106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41551ec41b106c41b106c41) else (if page < 13 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41669ec41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b104eeeb106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b104105b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else (if page < 16 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41)) else (if page < 19 then (if page < 18 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41) else (if page < 20 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41))) else (if page < 25 then (if page < 23 then (if page < 22 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41) else (if page < 24 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41)) else (if page < 27 then (if page < 26 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41) else (if page < 28 then 0xb106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41b106c41 else 0xb106c41b106c41b106c41b106c41)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x1740a204d022ed026812c08ba4092045004d90248114013a40b2049022e9024811c08b8a0550228017140ca055022e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0010004101f00f007003001050018004101f00f007003001050018008002080f0070030010608204082039c1040810407b8208102080ff0408203f01cff02080fc03f0407e03700fc101f80ec03f0407e03b017cec25f3b08fce817407a01f00f00760320157b01d80ac0373708ecbc25b2f094cbc23f2f08eeb01d80bc057ac07602d015f602d015802ef01680ac017d80bc05a02bce037017809e3e11d8f8466f807c02e00fb603b00f806fb00f806c0176c07601d00df601f00e806ec806402e009ae01f00c805fe01900b801e780bc03e00f9e02f007801ef00f803c00f3c05e00f005de01f007802e680b403a00d9a02d006802e480a4032009,0xac10a930a650a370a0909db09ad097e094f092008f108c20893087d08670851083b0825080f07f907e3077f071b06b706880659062a05fb05cd059f05710543052d051704b30485046f04590443042d041703e903bb038e03610334030602f002da02ac027e0251022301f601c8019a016e0140011200e500b7008a005c002e0000) else (if page < 2 then (0x2f2161bc8507f81e40ee067b88586e2141b884bee212db884a6e211fe206d0348147f81bc09e02fde06702780bf781ac09e02fe206f02780bff81c40de02ffe071037813f881bc0ce02fe206f033813f881bc0d602fe206f035813fe81b409a02de206d02680b7e81c40da02dfa0710368137e81b40d602de206d03580b7881b40d604df206902480a7881a4092029f207103480a7c81a40ce029e206903380a7c81c40d2067b08506c212fb08467f817c09e01fc205f027807f0817409a01df206102c806708164092019c205902b8067881840a204de2061028813f8814409e049e205102781370814409e04da785069e12fa7847f881bc0a204fa703380dc05e028013c09400ea703380dc05e028013c08c00ecf037813c01f9e05f027803f3c0de05f027e781bc09e04bcf037814409f9e05f028813e9a141da04d0228036e813408a00dda05d02681168813408a00d,0xa8a0a740a5e0a300a1a0a0409ee09d809c209ac097e0950092208f408c60898086a083c080e07e007b207840756072806fa06cc069e06700642061405e605b8058a055c05460530051a04ec04be049004620434040603d803aa037c034e0320030a02f402de02b0024c01e801b9018a015b012c00fd00ce00b8008a005c002e0000) else (0x72831410a045e506a831408baa0cd0628117541920c5022c001820be05e02e01600a0808304162041c105c82c4083820bd05881070417e0b1020ff82fc15e09fff05f82dc13ffe0bf05b82befc16e0af04fff82fc1760afbf05d82bc13f7e0bb05b82bffc1820bf04fff830417e0afff06082fc16f820bf05b827fe817c0bc05d82c815403aff07b82fc16fec0be05c02dc1640a601b6082c4152091c105882b4123620ad0548247041620af048d882bc152091b105782b41237e0b1057829efc1620af055f582bc15608beb05d82bc157ce0b7053821f9c15e0a7043db82bc14e087bf04f826c12fb609f04e826eec13e09d04dcf827413608bbf05b827c12fae0b704b821f5c16e09f04bdb827c12e087b104882341139e0af048823f3c13e091047e682b412208dcd04e824411b5a09d04882373412208d045d6824411a08b9d0488234117920a9048822724122089043c081c40c20418103c8184083020790388106040fa061020c081f40e2041bf8506fa141fa07b02d80eff81f40f605b,0xc030bd40ba50b760b470af00ac00a910a620a330a0409d509a609770948091908ea08bb088c085d082e07d807a90753072406f506c6069706680639060a05db05ac057d054e051f04f004c1049204630434040503d603a703780349031a02eb02bc028d025e022f020001d101a201730144011500e600b700880072005c002e0000))) else (if page < 5 then (if page < 4 then (0x2a40534e027a5012cf807e6c0372e0179500ac880463401b1200987003c28016020fd0708306020fd07c8386020ff0708306020ff07c8387fc1f60f705ffe83ec1ba0bd8083fc1fa0fbff07d83ac177fa0fb07582effc1fa0fb05dff83f41f60dbff07e83ec1d70107f83e41effe0f706b82dffc1ee0e705bfc83dc1ae0b7ff07c83dc16ffe0f907b835ffc1f20f7073ff83bc19e0affd06e833413bfa0e106e8337f41ba0db04ef083741b609d8083e41c20d9f907083641afc20d906b8327841a20c9048f0834419a091e1068833c123a20cf06482474419e0cd048f703781a00cf065031811dda0cd06282377419a0c5046ee834419a0c5cd065831411bda0cd06583177419a0cb062f5833c19608beb06d833c1979e0cd065822fac19e0cd065ec832418a089e906c832418bd20d106483172418e0c5044f4832418e0c5d9064831c18bae0cf063821f3c1920c7043eb833c1920c7,0xab60aa10a8c0a770a620a4d0a380a230a0e09f909e409cf09ba098a095a092a08fa08cb089c086c083d080e07df07b007810751072206f306c4069506660637060805d905aa057b054c051c04ed04be048f04600431040203d3037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf007002780e006000f6702e813c04e01d007bf015809e03e00b003de00ac04f01c005801ee005602780c002c00f6602a013c04c014007bc01c009c0380180039e00c804e01c009001ce006402700c004800e6402b81380480170073e01e009803c01c0031fc0e004c01f80c0018e004c01cc0c0018f007002600e006000c7c03301300780260063e019009803c0120031e00c804c01c0090018cc064026009804800c7802e813007001d00633817409802700e8031f00ae04c01e005c018f005702600e002e00c6702b813004e01700632015c09802400b8031f80ac04c01f0058018f005602600e002c00c7002b01300600160063c015009803800a00319c09e04c013803c018fe07801f80e0013f006701c009c013f006401c0090013e00640180090013f005601c0058013f804c01e0030013cf062830409e045020f14189c5022404103fa07dfb03dfc81e7dc0efde06fed036f581afa40d3ca065e1030ef817f740bbb605bd902ceb815f540aba2051cd026e5812f240937e03fbd01edc80e6bc05f5602b,0xc380bef0ba60b5d0b140acb0a820a3909f009a7095e091508cc0890084707fe07b5076c072306da0691064805ff05b6056d052404db04920449040003c40388034c031002d40298024f02390223020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 6 then (0x7c03200f00730247f03c019007e0380123f81c00c803f0180091f80e006401f00c0048f807003200f00600247003200e60600247803801900700300123c019c0c80380138091fc0cc06401f8098048fc06603200f804c0247c03301900780260123301900730260123c01980c80380130091c00cc0640180098048f007002e80e006001d7e033017407c02600ebe01980ba03c0130075fc0f005b01f80e0036f007002d80e006001b78033016c07002600dbe01e00ae03c01c005df00ce05701e009c02efe06602b80fc04c0177e033015c07c02600bbf81900ae03f012005df00c805701e009002ecc06402b80980480177802e815c07001d00bb201740ae02400e805dfc0fc05601f80f802cfc07c02b00f80780167f03c015807e03800b3f01e00ac03e01c0059f00f005601e00e002cf005601cc0e002cfe07002b00fc0600167e038015807c03000b3e01c00ac03c0180059c00ac0398180059e00e005601c00c002cfe06602b00fc04c0167e033015807c02600b3e01980ac03c0130059e00cc05601c009802ce006602b00c004c01678032015807002400b3c01740ac03800e8059f80b605601f006c02cf005b02b00e00360167002d815806001b00b2b815807301700b3c015c0ac03800b8059980ae056013005c02ce005401cc0c0028f007002a00e00600147f033015007e02600a3f01980a803e0130051f00cc05401e0098028cc05401cc098028cc05d02a009803a0147002d815006001b00a38015c0a803000b8051e00ac03800b0047f80f804f01f00f001e,0x11cb118f114610fd10b4106b102f0fe60f9d0f540f0b0ec20e860e3d0df40dab0d620d190cd00c870c3e0bf50bac0b630b1a0ad10a880a3f09f609ad0964091b08d208890840080407bb0772072906ed06a4065b061205c90580053704ee04a5045c041303ca038e034502fc02c00277022e01e5019c0160011700ce008500490000) else (0x1ec0b601bf605f02ddd02d806fd81740b7640ae017ea055022dd02a8116c815408b4403201500980480228013e810407b0407a01d8203d016c101e80efc81040730407201982039014c101c80dfa8057a8097a80f7d00af2025cc04bd80dc0679405a025b4052025ac047d00c8056a013d803c01758034017b006802fc01a00b9c02e0079c01e0078a025002c500a80162803400b14012005ed4757e8072dd846affe07e03e00fc07c03c7e03e00f8078039ff03f01e007e03e01c3f81f80e003f01f00c1fc0f007001f80e0060fc07803800f80700307c03c01c00780380183f81e00ce03f01c009de00ce03981c009dc00ce039818009dfc0fc06601f80f804cfc07c03300f80780267f03300fc0730267c03300f00730267f03c019807e0380133f01e00cc03e01c0099f00f006601e00e004cf006601cc0e004cfe07003300fc0600267e038019807c0300133e01c00cc03c0180099e00e006601c00c004c,0xb010ae00abf0a9e0a7d0a5c0a3b0a1a09f909a209810960093f091e08fd08dc08bb089a08860872085e084b08380825080507e407c407b107920780076107410722070406e406c406a30682066106400628061005f805af0573052a04e10498044f040603bd0381034502fc02b30277023b01f201a90160012400db009200490000)))) else (if page < 10 then (if page < 8 then (0x2800c0040010407c0300105c0100071036018409e030017f1419a0c9b002000c205e02e01400417004001c40d806802800c2e008003881b80d804f02680c3f41f20f5e50628297d41ca0c5ed0728317a41ca0c5eb072f38397ec1ba0dbdd06d832f641ae097d906b831f5418a095f506a8317741aa0c5d906a83176c1afb60d5e406a03301900c50427e82f413bfa0bd056de82b413bfa0c105ee082f413b820bd056fe82f41777a0bb04efc82e4153f20c105cfc82e416f720b7054e082e416fe80bc05c02c8148094a504adc8296ec16e0b3ab047822f2c11a08b9b046822e9c112087c505282171412a085c50468217141120858b043c582161c10bf40f2075e6033f6073ea073da06b015fb03681af7819c04fa40ce027ee069033e502280976819408ba40ca045,0x94a08f3088f086c081507be075a0738071606f406d206b0069b068606640642062005fe05dc05ba059805760561054c050304e104bf049d047b04590437041503f303d103af038d036b0349030002eb02d602b402920270024e022c020a01e801c601a4018f017a016501440130011c010800e700c600a500840063004200210000) else (if page < 9 then (0x4b00e206501e00c005a02aeac70303881bc0c804fae01f00c005d02d01500992e03700f806002f011cb00e206501d80bc05bd58e060e403c81c40d4069eac70307201c40da066016eec357eec361817c09e01fe80717037813c05fc80e206a03480a40440120050018009c80e206d03300b40440120050018009b40ba04f026c1155d03901680ac05400951404401200500180094103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403ae046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04c0063961c5c1cc066e5870307201938b1bb41c8064e046d906d016b6c1abc1a8054d606870660133ab1d041e0070eac72d07501aba01c5c1d406ad1065d0640123b483f81f007e03c76b07c01e38a0ce06071418004eed60fe03f76b07e01f39f1c5f811b6f581a27571a1f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa021810800600247008a03c0100074034005a001c40c204101f00f0052020ee05d82c015e0a60477303581900c70437f03f01e00e106f03701a00c00504001f80e106f03681b00d406803327407a01f00f007602a00d7702f81600af053023b8a0e5066f141ca0c9,0xe1f0dc80d7c0d250cdb0c910c380bdf0bc70b880b490acd0a510a1509cb0981092a08f808c608940862083007fe07b20780074e071c06ea06b806860654062205f005be058c055a051b04f604d304b0048b0466044e0436041e040603ee03d603be03a6038e0376035e0346030702b0024c020301c7015700e6008f004600230000) else (0x10007f83e81ec0ee06f7c03641ac0d40640263801b20d606a0320131f80dd06d035019809cd0058028012208e04468028012208e0460223401600a00488238119a00b00500244118088e106f03701b00d00504001c20de06c03401410007c83d01d00d805c4001fe0f6077037817d0007f83e81dc0de05f6f02f814009f04b023b7814009f04d025811dbc0be050027c13408ec6053025811c088043fc03c01d20e406402a33015809c0468228109fa0fa07c8370183dac2000fa07b03b81bc07ee2832410bac41aa06102f813fb51b6c1b51c01d807c03a019006740381df010007d03981700792c02680f006002d01500938a0b701bdc00e206b034014009e030016d54017807c01e0048003f41f40f40668314179c507d02f81760aa04af1417603bbc02000fa07903b01a0071d58e06071036819808a02df506e028013a08cfd07a83301900c504275638185c0100071032013c09a030014e402a01300890430213301900ba04c00e8031c50328136740ba01f00ec07202a00d74037681a80cc064e046b1b002000c2058027812404001fb4c09c00e7141f00cc06402600f0018e283f01c00cc06401f00c1c507e03e01980c803e01e2000f807083701a80d00640280131ac09e04c025c10ddc0be05782a814c08eaa800a0030013401980a004e024411c08a0440213241600a00488238119980ac04e023c11a084d006402c01500a004c0244118084b802000e206e027813406002da0030010004101f00ec070030eac70303881bc0c802fe006601a80cc0640300132e008003881b80d004d0185f010007d03a01b00b803c,0x1271122711de1195114c110310ba107110280fdf0f950f4b0f010eb70e6e0e250ddc0d930d4a0d010cc50c6c0c490c0a0be50b9b0b830b390ae20abf0a5b0a1c09c5097b0958090108a8086c082307a3075a071106ee06970658064005dc05b70560050904b20441040503bc038a031a02d10288021801b40150010400ae00570000))) else (if page < 12 then (if page < 11 then (0xec05782b414809d048cb00d803c01800b40470007e83e81f20cd05dc600b004100e80640110007e83e81d80b9e505b026006c018fd06a828013a09ae405602a014a084fe07e03ec1d40dad404e026012a084fc07c03d41c80d4c8063829c12f6004001840bc04f02480800337006782000e206c02f813c061a00c906082a41400910475f00fa07a03a01c40c202dbe02000fa07a03a01b00792e03700f806002f013003ac008003081780b005001058010006102f01700b00209401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032f008003c81d00d005801c5300d805c028013409400cbf02000fe076037017807d7e04001fc0f406e02f00fa3c05e010007c0340160074780bc03e010007c02c00e8f017807c02000f806801d7003881b80d806802800c2e008003881b80d00500185c010007103701b00a00309700f806002f015009801d2e03700f806002f015003a3005801c008003201400446007002000c8058028008ed06683141600a0048823b4018a0a0048823810b00070837819a09d048c001f60e106d83601410007c83d81e80c905c4001fa0f406e033415b800bf05d02d815c09e8003841bc0dc0680282020fc07c03c01c00c0dc05e028013a0940467c03001720b60540262020fe07c03c01c00c08083f81f80f80780302020fe07e03e01e00e08003f41e80ec06e02f3f81800bf05d02b813dd00b805802a4148088f607703a01ce0c60537d03b81d80eb06502abf01800bd05d02b0139e00c005882b81580a8be02000fa07a0360173e81bc0dc06d8328135fe0fa07b03b81bc0be,0x1388133f12f512ab1261122411e811ac1170113410f810bc108d10290fc50f6f0f180ec10e6a0e130dbc0d650d0e0cb70c600c090bb20b5b0b040aad0a5609ff09a8095108fa08a3084c07f5079e074706f0069a0651060705bd0573052904e00496044c040303ba0370032602dc02920249020001b7016e012500dc009200490000) else (0x1ab838a04c0245f010007d03981b0079da8d5e071037819009f1802c00e0040019009f40376808f9f1bb6300380100064026008ed46af03501980c9980c803501980c804c02474037681fc0de064027f56381955025c06e03200f806002f0168038009c08d5e013e046af039f6a381df810007f039813c07dda80e406a03301900b405602a6b102d01580a97c04001f40e804d02280f001bc08d5e07f02f815009f1e02d813c07c03b010007c01dc08d5e06102f815009ffe0fd07c836016ffe0e106e03601a00a0e046af03c81680b2019fd07083781b00d00507e83e41ec0e106c02e357071410bab838a065d5e0e006a017c0a804f00fe3605b02b806c02ee280e4032689067013b448330099ab819804cbf00ac0165f805400a357033809d97017403ac680b601b63405700bb4303200917e81580a801600a38b03901c00640304600b005501b808003e019e046af02d01580a9c08d860d502d015b811abc1ae05a02a5f010007d03d01e40b803cbc02000f207602a81140713605b01d807c03801b80c800fc506682165804d01e00bc05a02a014ca00e206701b80c005202497013c07c03001780a804df00e003c01a80cc0640304600b0037010007c032008b802000e204f02680bc05b1c02680f004001d00d0052f808003e81d00e206b01dc7809e04101b807c034019a081d80dc068033811804d7e03f81f40e204f01d807fe41c20de06e0340141aa0c505e028013a09a,0x10a91077102d0fe10f970f720f5a0f100ed10e7b0e2f0d950d700d4b0d330ce90c830c510bed0ba10b3d0af10ab50a6c0a2009d7098e0969094408eb08ac08870862083d081807f307ce07a90784075f073a071506d606970640060105c20583052c04d50471044e03f703a0034902f3029c024501ee0197014000e9009200490000)) else (if page < 13 then (0x33c1920b70578258110087ff07083041780b8058027e5003701800a4048019003f803300e005a02b0150099e00c803801a80cc0640244a00ce04901800a40480198f017808203700f806401d7003c81c40d804f02080a7f419a0a004e82681232c03e819406002d0154600b004100e806402df20c90548298148088fd066830415a0aa048c700b804100e8068033cfc1fc0fc03f01f39f83f81e007e0385d204f026003c018aaa0e004c018003174813809800e00639f83f01e007c03874107802b80e002ee06023c004001c40dc06c028010407c03c01c00c2aa04b80dc06701f00ec06002f00700130010006e02080f806002f013008001d7e04001fc0fa06b02f013c07df80f007703781a80c80560114780ae04f01f008003e0190074b80e206b01f00ec06002f0075c01000710370140092041014c780bc03b010007c02c00e9401e409203001480900112c03881ac0760300168092f808003e81e40d603b016c001c20c105f02e015a091b802000e206e036012408a030dd807f02f815009fcf8e2a06f02780be5806c02280f006002d002c001820be05c02c013a091f005b02600e004101cdc010007d03881a009e030016e002000e206e036013c09a04101f00c0041ac40c205f02a013ffc1fa0f907b0324171d00dda07f037819005ff20de06b833c1920b704b6b107801c35881a80cc064d6207f02f815003f5500520190050027ab9ac758808f58804ef808003e81c40b604d01de3405702a006e027c6c5d105702a006e027bc01fc0fa07903080dc033ac41c0060d5e0e003f817c0a804fe046af03f81840be054e806ed03e81b40cc02df9073833c1920b7057eb032e8714098048,0x134212ec1296123f11e91193113c10e5108e10450ffb0fb10f680f1f0ed50e960e570e180dd90d9a0d5b0d1c0d040c7a0bfa0b7d0b190ab70a5309ef098b093408dd0886082f07d80774073506f6069f064805ff059b051104d20489043d03e703c203900351031202fa02e202ca0273023401e80191016c012000d40088003f0000) else (0x23c03e010007c02600ed5c1c506ad0018004101f00f006e0300106b032e87141980c8d5c1c502acd816c07601f00dc04c016d6065d0e2819758197438a071028813f5707141cbd58e0617007202000f2071037013c09a0308c01600920290100064029ac0cba1c5002fc83d81ca0e106282e35416c0ae02080ff58197438a085fe07d83bc1b40bad6065d0e281840a204fd6065d0e28156000fd07603901980c806282f0109c5060014401f1802c00e004001900a001f5881e40b405900ce4030413e0910478130083fe0fd06082f81700b005065c05d02b815802bf204902080c005202400e8067a01820a90520244111ac425c07b03b81b80c803e01800bc01d8d82e00c1057023010007103701a00a0041d601c5042819757071400bac0cba1c506ace817406f03580f807803b0197f83e417c0b805b82c812c036aa804f017803c0090006082f81700ad04f82466c0b6037819c07c03801b80cb641920c5058028012208e9401bc0ce03801800a40492c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03bb802000e206e03281140616004001840bc0550228082c008003081540a0045010702357858010007d030814009e02000ce3405b02b8150027e046af0b002000c2058028011404001fdd807f030817c0a9d00d5e17e04001fc0fa06e03201780a803ed906b82f814009f0474001820be05c02b4140091d505b0260082039d5e0fe03881bc0c802fd5e0fe03881bc0c804fe2a0fe07e01f00e206f027c001c20de06c0324182091eac70307303900cc064c003e81840bc0500268104070030010702357858010006102f014009a02000cd0410007103701840bc04d02280c0041b807c03b01800bc05a02400700320008203b01c00bc05a0240100032000f207102480c005202000cce80fe06b01f00ec05a01a,0x150e14c4149f143b13fc13d71380134e130212dd125011f911c7117e1142111010d4108810560fe50fb50f5e0f1f0ec90e730e340dd20d890d090c7c0c4a0c250bf30b8f0b2c0aed0a960a3209dc0985092e0894083d07e6078f070f06d0065006110584053b04e404a8045c041003b703600314029702170199012a00ba00570000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0xcb863409602e815c0ac0360104078024ed46af03901c40da066016fe83e41760b80590290129bc0b7050027c13408ec004001fc0ec06e02f010407c0300106b103881a80d2045014f283141780b005682ab0415a0aa052024411900070836019e09f048f0307801c38a04d002f0303901a80cc064e406282b01500a5cb813a05d01cc07c03c00f80770416c0b005702a410b9702740ba03980f807802a8e015408a03b010007c03b0007f83e81dc0de05bff83e81f20f6077038419f4006001f40e204101c00c0041c00bf05882b00c002ced613a09b04001dc0de05b028013e08e03f010407c03c01d80dc04dd58e066b032e87142fc17003f81c40bc04f02080f806002f0077b02f816e0a604b00db58197438a0e5c005f81840aa0418e017008202000e8050019da8d5e55409701c80c804f01f00ec06002f00265c05f827c07402ec004001840aa050022810407c0300105f810007f03d01b809e04100fe0013c08203e01e00e006002000f804fab1abc1e007f037819009fac0cba1c50b002000c205e02c013c04197438a16007002000bc0550107141c20d504f824680079030810407c03c0180082000ff07c83d01b00b7c680b604f010407f5541e00cc0380132aa83f015807c0165d004c0062aa83f81c007e0305d004f007ae80270039740b4e022ba45a90115d22d3827804401efe06702b80e206f0327141fc0d505701c40dfac40e700071037014009a03c01800b404800ccb812e05d02b815806e01f00c001d3a05d00f807803b015004ff419a0a004e82501236009602000c205e026811407803001680a4041fe0de068033c1940c605782477607140b40568003841aa0cf062828009f6004001840b80580278083811abc0be054027807e3c06102780f804001f00d003ac008003081780b805000cdf010007d032817008a03c,0x150c148c143313dd1394131712cb1282123911ef11ca11a71168112c10c6107d10240fcd0f830f2d0ec90e800da50cd70c8e0c5c0c200bc90b2f0af00a730a0f0992093908b90853081607b20768072906ea06ab06860647062205fd05d805b30574052b04e104c9044c03d90382033902a1023e020c01b5015e011200ae00570000) else (if page < 16 then (0x9d02e807c03b01900b403400be806c034019e0c905482281097809402000f206701b80c005397026c0ba05b02b815003e01c005bfc1fa0e106f034019a0a0db41c506b03500ca056e4068833c18a095048eb10b003e010006102f014004001dbf01fc0f207102f013c07c037cbe1c5020ef035c14009f04e0238114084d620fd06a034019e0a003c81640339e0c9056828013a09104402133c19a0a00488230110084d006783141600a00488233b81a00be05802bc1400910426783341600ad0500244109f80f907803040820300106783241600ad0500244109a00ad054828013e091d005682a41400910475d22aa83c013007000c6362aa83c015c07001756824411a0869f048823c1090007f83901a80cf05f02dffc1f20ee07203781a80c105f67824411e084afc55500957824411e084d006682c01520a0048823a2810c084d6217e04001fc0dc06402f015007c037f0068030015c0a8050024411c088de06d82dc14009f047022f5887142fc10106081e00c806102a00fb5885f81a808003f81f40dc06402a013c07dac4ba009e042013c01e004d621c507c81840be054fd07c83441920c5060c780c205e02080f803e0160076b10bf03901a807f03c81900a804f02080fb5885f81c80d404001fc0f206402a013c07dd58e0617004001f40e20640278124061fe0fa07c83b81bc0bebc02000f206702c009ee008003881ac09e04d0186ae05b027813809802f013c08203b0105e02e81600ae056829011808a97019c09e03e01800bc05200ed841c506a5d008e027813809802e0104077fe0fd07c83b01b80add601c505702700c205d02400bb8a0ff07c813ba01bb40e206a03480a6fd17441580a8012dd204f027013001e00ac7009a03b010007c03a014d5e0e003501980c8060c505e02e814009e04e825010b8d01740b605702b010007a02080ec060020c506082e815c0ad04882165c03e01800bc04600e,0x15f0158c152914c5145213fc13b0136712f41290126b12081195113210dc108610230fcd0f770f210ed80e8f0e430df70dc80d990d420cdf0cb00c8b0c5c0c060be40b640af40a9e0a1e0991093808ec08a3083f07b2072506a5065c061205bb053b04d80474044f03e903a0033a030a02be027f023301dc0190012d00a0004a0000) else (0x3c81c40dc06102f01400920300107141c20cd05802b41500a004c02478a14105b01e40ae04101d80dc0330007f83f41f20ee06f035c18a0a9b0057027810407c01f00e806401d4104001f40f204902280c0052024fa079024811408203e01800740333a09602e80f404101d80bc05a00cbf02000fe07102b813c07c037bf02000fe07902d813c076037e2837419a0b00540280130091c004001a008202d01480800110007f83f41dc0e406f02f816f55025806c01d80c005a00c0035402000f204901800a4040019bc05c01f00ec03e01d00c803b5885040fa07902e0160082038ff075838419e0cd06302bc1230007f83e41dc0e406f035017d3c09a04101b807c03a01a00cf141fc0f007001bc0c004fb802000e206702781240612c036013406002d01480763807d030808003a01a00a5c00f207103701400820298003f41d80dc05002741350007e83e41de0e40648306000ff07e83901a80cf05f4700c204d016808003a019b801f40f207102780b40531e02f00ec05e01f00c802f9f83f81e00ce037819005f7803e81e40e206701c009ef007d03c81c40ce05701c4b00fa07101e00b40540299601f409a03001680a40199e0cd06082a413a0910424a00e204901800b4052019f004e01c00d40660320073f419a0c105682740f8041ff07e83e41ce0d8064ff83f41d60cf06682abb01760b005782b4149abc1fc06102f815009faa0c505d828013e09d8003fc1fa0f406d82777015a0a004e82501237c03e81e40d805c020c600c20490148074033fa0e106f0324182091e106e036019e09f048f4107803800e0060e7e0fe07c01f80f1cfc1f00f003c01c2e816c0ae02080ffa083e013c07800f7e02b013804101ed5507803800e0060d5e0e00398183ab1c0caa812c09401c40d406601e00e005a029eac7032aa04b80dc06401f00ec06002f0070013ab1c0caa812e038819007c03b01800bc01c004ba002d0128048014006d6065d0e281c40c2051,0x166e15ff158e151d14ac143d13cc135d12ec1288122411c0115d10f9109310300fce0f680f050ea10e3f0de80d910d3a0ce30c8c0c350bde0b870b300ad90a820a2909d2097b092408cd0877082007ca0774072b06e20699064d060405ba0571052704dd0494044b040c03cd038e0352031302d70298026601cc01320098004c0000))) else (if page < 19 then (if page < 18 then (0xc105682a40839781740b605700cc05d74013c09c04c020008203e01c00dc0600200047f83501820a004f826811dda8dda0f00700204083a1c1e00e006703300a204eba011805e028013409804600e004001900b0022e80278138098040017008203e01e00ec06174013c09801b805f2f04d81740b604f02600ec03e01c00dc04dc08cba1c502d015b5785c01f008003881b80da04d01800a79f03800cc06403076a37683c00e1da8d5e0f003865c05d02d815c0ac054026010004101f00f003fdac1f20f0072835018a0c104e8104060020d601c5072833809dc507803941c00ae03781832e87141ca055b001840bc05c0280124040019b603b01b807c03801b80c806002f013003b2e87141ca0ce02765d0e2833809c005d5e16007f02000c2058028013c08a020b003e01e00c804c02000e006102e013c041dc0e706f033c19a0c5048823811a084b802000e20650278114061dac2000ee07203781a80be03f01e3f81e0070030817c0a804fb0033c10006f030816009e020ff072033c15e0ad04f8244109dc0e406f035019e0cd06403141600a0048823810997438a0d606a01840b204c00cf602c015a0aa0465f02e81560a004f827012c08eba011804e026007002000b00233413e09d048dc01fc0ce05702000e206f02801140619781740ac02080f7e01900a803881a40cfcf838a06a0336402a014e0980448213b51d04d5f97438a0e003501980c1c58d6065d0e283938a0ae042813009002ecba1c507801c00d4066e406a034019e0c505802b41400910427142000f807083501a00cd0608274131bc0d6068033016c0a004f82701300910440213e41c80d806a033c1920c606282a41400910426ae0e282d815c06e02600f806002f014809001d8007903401840bc05002481040700300106b032e87140fa07903081780a003c00e80671a02d81580a8024811407c03b01800bc01dd58e066b032e87142e0080038813c06002980030817809a04502080f805a0290106b10b002000f207103081780a004d0106ae0e2850410007d03c80e006002d014c001c40dc050026810407c038016808300100071037013c09a04101c00b40418007f03881ac0bc05002080f8060020a803f81e409204101800a4040019,0x198c195d19111877182117d5177c16e2165516161589154a14ca148b14591427138d130012c1126a123811d4114a110b10cc104c0fc10f440eed0e7a0e240dc00d5d0cb90c530c170bb40b4e0b1f0aa10a620a1909e7099e0979092d08ee08a4085807db075d06c6062f0595050b047e03f1036402e7026701e7016a00ed00700000) else (0xff072035019e0c9048821009d0007e83841a80cf0648314141fe0fd07c83901a80cf05f7141fe0f907203781a80c105bd5407703901bc0d4068033c18a08e042013be41c20d606a033c13a091ed610007f83f41f40f9077037815bfe0fa07b03901a80cf05f5d007f837c1a801ee7e0fe07e03c0102041ff07c83901bc0d406082dc06da80cf05f02dc14009f0427703901bc0d4067832412208402770033815c07103781900c10007c838419e0cd05072033c17c0bb05802bc1090007f83e41a80cf05d82bf9019e0be05782a814c084e065d02aa81a80cc064eae6870bf033810007f01f7083741ac0cde106e835813b740b6059c001c20de06a03401920a004eff83841be0d4fc06e835019e0cc05f028013e084ff07c03bc1d20e40647f83bc1c80afeac72d07b03b81d40e8072031814da80cf05f028013e09a0477203781a00cf065031815e084d406782f814009f04e8213841be0d404ff0837c1a80cfeae072ff06f835019ffe0df06a027ffc1de0e4067fc83841b40d9ef072033c15fbe0d4067827f681ac0d4ea0730393b41cff5885800f207103081600a8050010007ff41f40f407603841790007f83e81dc0d406782fb76004ffc1d60e406b833c17c0bb05bdfa2e884b01580a802680f006002ad0e0fc07803300e006d016fe03e01c00810388107fc1fa0f6070837817c0bbd5e17007c02000e206e0278134060029d6265d0b8033019008003c81c40dc06402780c3fc1a80cf05b828013e084cbc63605d02b813c04101feb00b8033019007903881b809e04101f00c005e02d0105c010007903881b809e0490185c0100071037013c092041014f5638185c01c808003881b809e04901800b6e8035019e0be050021003c01cdda0f80780380102041e7e0fc07c03c0102041,0x1468140513a1134b12e7125a12041191113b10fc10b0104d0ff70f870f310ee70e910e3a0de40d980d3f0d100ce10cbf0c5b0c2c0bbc0b730b440ad10a7b0a1809c209930964094c091d08ee08bf089008610832081007ee07d60756070d06b6069e063b05c8056f052604d0045003b603600307025301ef018b00fe0098004c0000)) else (if page < 20 then (0x6b10bf05c02c00fe07803801a808003c81b80bc05002280f8060020f907803b01d00c90608104061c5057824409d97017409e02080fe5806f03580f006002d0126b00660320100071037018408a04101f00e006002d01480838a0f907803941c00b805b013b901a80d10678314122084f907803a01b00c102080c32e17e015e0ab02080f7b819e0c906282c0140091047013b2e87141aa0ce0276b1030817c0a801feac7030b802000e2066032014006002f016eb103c81c40d4069d625d02aaeaf2e815541c007902c8067b51abcba0555e7c023d5e0f803881a80d2066014dc010007103581a006002bff07c83c01820be0580280082030eac7032aa04b815c084032013c07c03b01800bc009900a804c025c112084d5060827c130060020fc83c01aa0c10540104061f20d506082a4082030c504e824411a086cb80ba05702b00dc04d01f00f006002f00d003b781a80be050027c13a08e0426803241820ad050027412208f8003841a80d0067832414009dd6212e037019007c03001780b405200eeac7032fd155025c0ac05401b80c803e01800bc01c004d6065d2e885c018207903881b80c20500278104061ac038a0ce066032009d74025c072037019009e03e01b80c005e02d00900135805c01980c804001e40e206e02780c005b0007f83b81bc0d405f026c12fbc0dd06c835017c0a004f823bfc1c20dc06a03401820a0ce06282c015c0a004f024410bc80d406803141600a004e824411d8a0b0050024411c085e407083501a20c50488213a01bb4aa812e037019007c03b01800bc01c004cba1c50428197841be0c104ffa03901a80cc06403141780b80597141980c804e01540390007c83841a80cf0648282000ff07e83e41dc0eb06b835019f820ba05b828013e09c04b023811555009e01f0078012000ff072035019e0c105beec2aa071423c05e01f008003e0190076b10b802000f207103701900a0030016eb107f01c40de064ee06a034019e0be050027c109c80de06a033c1940c8063031415e09104272033c17c0b005782b41098d8ba20e406782f811c08401700b0051bc0d405f02ec14009f04702135019e0be05d828013e084,0x18c317e817851755171616bf15fe159a154414ee14a2143213f313b4132712e812c3126a1238122011c711701100105910100fc70f710f280eec0e520def0d8c0d280ca80bf40b4d0b010a5a09cd0969090608b0084d07dd0794073e06a40672064305d30589053204c10451041203bb033b02bb027c0219018f013900b900560000) else (0x1c20d0067033018204e0266360e2827809c02e00f0042fc08003f81ac0bc04f01f00ef58197438a0fe07803380df5f827412e05d01b809e03e01e00ec05e02a01480131a02d815c0a804202000dc04f02080f006002000cdf807403041220880168097241820ad050027412208ece01ee082f01740a004f027412808f04676a39f83c00e1da8cba1c503f81ec0cc06402b63407603041760ad05200b8059c508003f41ca0e006a02f01390007f83f41c20d406603141820bc04ec001fa0e106f03501980c506082f013bdac1b80d706883141820bc05601f00f1ac0cba1c507f03380be01fbf45d10608104058028a0020008203e01e00c0040019bf00c102080b00517804001e40e605801c6af07f017c0a804f00fd54022805c014009c6810007f83901bc0d405f02e81600af040010407c03b0180083b51abc29c0ce03701900bc054028013c09200ee7e0fc0780304102041dda0ff07e83901c00de06a02f81780b804081078185f810007f03901b80c805e01f00ec06fc50a0047808203e01e00e004001f009f02357955010007903081780a8050026808003a0190026ec039f6b08083040fc07ce820fe07001f80c174023809e04e013407602000a780330190061028813f5807141980c8002c001820be05e02a4140091e283fc1c20d50608246000fd07a03c01c80dc06602f01590007d03c81b00b804101f00c004197438a0cc06401975881fc0be054027eb132e85c01980c804001e40e206e0278114061c08d860e002f813c03fc507f03c01980c803f01c38a0f007003301900700304600aa04501c0080032016e283fc1fa0e506a033c1980ba0277141fe0fd070813b2f17e425c0ba05701b807c030016809ae8027813805b00de5e05d02b013c09c04c02000b804101f00c0059740138098040017008203e0180080019c5040813bf41f20e106f03401417402000ff07e83b81c80d4060807bf01f00f00720380102064020f6b07e03e0102041dda0fe07803801020418003f81fa0f9072035019e0cc064831418204ee7e0f807802040c20418003f41f20ef072033418a0c1e7e0fe07c03c0102041,0x184d17f7179e173a16e1163a1593153a14e414cf145f142d13c7136112fd127f12011181112810dc107810390fef0fa30f640e960dfc0db00d160c890c0b0b570b3f0b000ac10a5b0a1209d3097c093208c10851081207d3073906ed0696063f05e80577053a04ba047b03e10361033e02f50282021f01e0019400fc00b0004c0000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x1d58e0665c2aa030410808003f81b80c805e022810407c03c01b00c005e029e2838019c065030013b8a0f006701fc0de04e017f141fc0f007003380fc06e030817809c03e014e5d0e283380ca04eba00c1047014401a009b0033019008003081780a805001000740337e815009802080e7201820ad050026012e0910470230108041cb813605d02d815c0a801c005bfc1c80d4067831417c0a004f82441097804001e40d005502280e3fc1a80c104f827411c084d5c1c506603238a0f9075039017c0b805b82c815e08ae2835410b7804001f40f207603880e00539741980c8062815408bac42c00fc07c03801980c804c02000a004f0228082000ff07703901bc0d405f02df2f02e816c09e02080ffb583fc1dc0e406f03501820be03f01f3fc1f00ee07083501a00c806082f813e0988003fc1dc0e406f035017c0bbc103f810407fabcba057e2aa81a80cc064e283000fa06102f013408203e01c0083fc1c80de06a034019e0cd06302ec16e08e04200daf011804001e40ec0490228080033c80d406783341960be05b821006d9e0ca05d82bc13408c045c001fa0f4073037018a0bce283e81ca07c030013009003acf06002000e206e036013c08203e01e00e005e02afd07083781a00cf0628280130091047023010c084fd07083501a00c105e02775881f40c205d02b01178a0f9078038419c0cd0187020e2850418207f03d81b80bc04f01f00c005e02000f8067ab1abc0e7fe0f907083781820b701b6f035019e0ae050027c11c08402080ff58071419c0850275d006a831418209f04c024408202f00e76b07803b01b80c103c0104061c507003301900650307141fc0e006603200fc060d601c50728156000f907283801a80c806283041312c03600ec06002f01680335787141fc0e0066032013c05fd5e1c507f03301900ae03881bf501980c806283041740ae05682478a0e1067824409d7e815809c02080f7fc19c0c104c01380997e015008003c812406002000ce5c08003fc1dc0e406f02f813c04101ffc03dc1b20d40640262f808003e81e40d605c02080f3381980c102701335885f81a808003f81e40c805e02a00f805fc20ce066030409c04ceac6b10a083f01e00e404001f40f20710280114082030,0x199518a0185617ff1767172816dc165116121588152214a5144e13f813c61348132512c1127511ce116a111e109e10140fb00f810f280eaa0e060d950d250ccf0c780c140b700acc0a760a2a09d3091208ed0897081a07db075b06f506ab0654062205b1055a04f4048e041e03e103a2035902f30273022a01c6018a00fd00b40000) else (0x8003f41c20de068027c13bac0cba0e1060827c122060020eaf2e815541c0060ed45d02aa83800c1c507803541580700164001f20e4070835019e0c50500213b01d40da066032c1600ad048df90a003001740b60400104061c5066032017409c02080f78a17007c03301900a804001c409e04101800a38a17007c03301900a804001c40d804f02080c3741ac0c504df142e00f8066032015008003c01c409e0410185041fc0f807803801980c005b02bc1500a004f82740e204101f00e00614107f03e01e00e0067833016c0ac04e02000e206e035013c09004101f00c005397438a17007c03c01c0071030013c082030014eaf0b803e01980c804001c40dc0500278104060029ed60fc07c0300100071027813408203e01c00c0053c50780330190070032cb023804d022810406002d015008003a014dda5fa07803901a80cf064830017c0bb05b82c415e0aa047021009a04101d00d805bc507803540e004c02479030817809e04902080f807803001072035019e0c5058028013a091e28138093da8d5e5f80b80304100071037014009204502080c38a0ff067833412204eba055507c03800f0060d621c5078033819a07803000c3b51abcaa812e037019007c03001780b401c004ed46af0b802000e206e028012408a030016f141820b705782a411d0007c83c01be0d406082e008203001076a3579748aaa09800c6b032e955438a14102700ec05e02d00840011408203b01c00bc05a020002c600920380100064027c504f813a740ba01f00f007603701780b40354104001c40dc0500248114070030010006402955028203e01d80e006002f016808003a01900a71426c04101d80dc05e019003dd006f03501820be04f823810801cba011806f035017c0a004f826011c08401c00800110006102f014009204101f00f006002000cf6b06f83501820b803e01e33c18a0b0050024410b978ba01c507c03c01980c805d02b8150098045021810003c01d00e006002d01480832f07141fc0ba057021408203f8083e418204101800835785801fc0f807802000e006102a014009a0450106af2fd05c01f00ac05402000e206e02801340617809403f01e00a804001e40e006702380e0061f00f0070032015009804001c00c003001073032018e097d6065d2fc071419e0c1050024410808003881b808203e01e00e006002900cdc025011804001c40dc04902281040600290100067901c20de06a031418209f04882100838d026c12e09402d815c0a8037011407c03801800bc053bc0d406082dc13e0910426b10bf05c02c00fe078038010005002280f80600290105d22aa833813004e00c5d206f03501820be04f823810801c00c6860e283380aa04e,0x1ec41e6d1e071dc81d891d3f1cce1c6b1c051bae1b161a7e1a4f19b718d117d11737169015e9159f1514140513bb133f12dc12b9121211c8117c1116107c0fef0fa50f270edb0e5b0deb0da10d7e0d0d0c750bdb0b770b040a5d09d3097a0931082207bc077206cb06310599050f04e003eb034602c9021501bf010b00bf003f0000)) else (if page < 24 then (0x3841b00d406783301920a004f8270130091047022c10dcfc1f80f007203841a80cf0628280108081020f141c20cf064028013e09c04c025812208a0427141a00cf06402e816e0ad050027813a0910427141e00e506402e815c0ad054028013a09104482138a0e4056828013e09d0488228109ca0c505e02e815c0ad046022b901a80cf06603141400910470230114084cba1c507f03f01e00e0030013c07c030cf06282c015a0a004e82463004501b808003e019002dd008c027813809802c00def012804001e40e205801c00c0052026aaa0cc05782a412204cd5e5550e283801980c80306af32e030017e0af04f82000c2054027812408203e00cf2831416e0b005782a74019e0b0054828013a0910470212aa833019004c02465d0e28330190005d5e17e07f03f01e0070032015009e04101df142e00fc068833c15809104001900c004f0186f02dc14009f04e8238117abc2500fc06602d80e206d02080b4053c507e03301900ac02080f67008803c012008003c0140060027f03e01e00e004081f8083d041f00e003c0183811974aa81c50a701b80a004f00f806c02e00ee8071706002d810007f02f013c08203e01d80dc061d00aa812e07001b80c806001f00c005e02d00700135783c018008003f81b40c806102f014009e04101f00c0041abc2c00fe04001840b805002781140416007e83e418a0c105c02000c205e0280083841b40d9064f141f20e1060027c13bc507c838419e0c005f82b814009f04c02478a0f907083781ae0d0060028013e09c0488213b81d40e607083781b20d4068033c1980c8050027012208e0468213fc1c80de06c83501a00cf066031414009c048823b841ba0d706a034019e0cc0648280139f80f00768330159bb41f80f0070020408397438a0cc06401a80cdc08d606870e284001fe0fd07c83901a806102e815003b55438a0f006a81c2aa87141fc0f007201f80e10007f83b81c80de06a02dc15f740aaa0f006401c009155438a0f004281c39f155038a12e03700f807603001780380099702000ff07703901bc09e02080ff5707142000e106f02741230207f020f40357155038a14e07003380dc06002f014009e00e8003f41f20d806b82df8a10007f03e41e00e106883041220410184001f20f0070834418a0c10540244082030e283c01a20cf04881c00c174023c09e04c015c09e03e011008001d8d8aa80ae04f013c01e0048003e41e80e7070033c18e0c5e284001f80e106a034019e0cc05002740f8078ba457f07c02600f0018,0x1cba1c091b6f1ad71a3f199a192918c6183c17bc1766170f16b6163815ec159314df1496142613e713a8131b1283122d11ad115610e7109110520fb80f110e6a0da90d290c9e0c6f0c250b9a0b020a2a0986090908cd088108350781074206e90685063905fa056d04fa04a1047f03d8038e03030278022101a1014800e4004c0000) else (0xaa811801c00a404001f00c8050014004fe07a037013c08203e01e00e006001fcba1c507801bc09e02fbf05d00e285041e00ac054027013003c01c00c004001f00d004a300c0040012408a04101680a4032014ba01c507803841a00c00578278138098048810407e03000de5c06783141600af05680e806d970ba01c50a083c01580a802d015807803a01c00d806001d00a00480140069b02d807c03801b808c02d97019e0c505802bc15208401d00db58974038a0c0057027808203e01800740330007f83901a80cf05d82df2e974038a05a00f806402e01200500120808758997438a17e066032010007f03e81b809e03ef0070833c1800ae056028012208c0426b10b802000e206e028011406002d014eb10a081c408a03b01c00c005a02901200238019007103501a40c8060014f5638199742e00cc06402000e206e032013c082030014eb132e87142e008504001e40e206e02780c35887142820e106f03401800a004001e40e203e01800bc05bcfc1f00f007083781a00a004e8204083dac1c20d4067828013a0910408107f41e00e4070835019e0cc064831415e0ac0500274122084ff07203841ac0d4068033c1920c505f02dc15e0a004e82134019e0af054828013a0910427141e00e4070835019e0c8057828013a09804882131417c0bb057828013a0910430210075d40e7067832c1920b60578278130091047021fb59ac0cba1c50a083f01f008001e00c005a029f0068030015c0ac050024411c08c8003901c20d4067831414009d0488213901bc0dd067833418c0c50578213ab1c0cc6855409702d815c06e03200f806000e0027141e00e003801a80cc060e284b81c00d5057028013e09d042018009e03e01870332f18d8bf21c50a083fc1f00bf04f82000fa07103200f0071dacd6265e31b17e438a14107c038419e0bc050027c13a08404001f40e204f01e00e00617e04001fc0e205b0278104077b80c505e028013a085d6214103e81e40b8058020e802a414009104702338a0e1068033c1980a004f82701300910457083501a00cf066031416c0a9050027c138098048ea034019e0cc064831c18a0a004f8270130091d5e0fe06002000e206c032014009e04101f00f0070030de068033c1940c505f82bc140091047023010fac0d406803281800ba05702b014009f04e82601220870426b832418c0a604f824411c087cbc6362e884b01740ae05602a00198d8ba21c509b02e816c0ae054010402d978c6c5d109d02e816c0ae05600f807801ae284b81c00d506602e815c084030013c07c030aa80c004001b00d004101f00c005a0290127560e283c01980c803f81bc09f2c03d81ac078030016809300100077033810407c03c01800a4049abc1e00e006001fc0e407103681900a8050027810407c0300106af07003000fe07203881900c0054028013c08203e01800835783f01e00c003f81f00d406402a014009e04101f00c0041ac42fc16006a02000fe079032018409e04501f00838a17e07f03e01a80ce05701b80c805402700f805c0108003f41f20dc06b832418a0bc,0x22f8227821fc21b020e220641fa31f3d1e481df11d7e1cf11c9a1c1a1c061b6c1aef1a6f19e2197f18cb183e177d16fd168a15cc150e14ab1406138912f2125811e8116a10fa10530ffc0f570e890d6d0d090cc00c670c1e0b930aef0a5809a4090d084f07ec077906f9066c05d4054704e1048a040d033f027e01bd011600640000))) else (if page < 27 then (if page < 26 then (0x4b02500c004001c408a04101d00e006c03001700b4052005d5e6340a0838016c09e04c013c08a04101f0064025ac0cba1c5078038019e0af04e8244102041cb81c507803801800ba057827813a09804882300e206002080f8060019d5e5d02aa04782300e004f026009e04502080dc033c507803801800ba057827813a098048823010006002080f8060019e283801800ba057827813a0980488230100071030010407c03000cd540a082100bc04f022810406e01f00ceec2aa071423c04f01f008003e019dda0f0070033c18a0bb0578204083abccb81c507003001760af04f027413009104602000e206002080f807803000ce342aa07142300e0067833015e08e030015407002000f80677683f41f20f007203801bc0d4067832415a081020eed07803a81ce0e00548204083c507803801800ba057027c138098030010407c03001765d2e807141e00c005b82000c205e02080f807603000f80672e87142820f006002dc10007803881b80c205e02b012008203e0185d00e284781c00ae04f018009e03e01d80b8040019e806ed2aa04b80dc06402780f807603001780132e07141e00e006002e813e09c04c02040c204101f00c005fc507803801800ba057027c138098040818008203e01800bc021ab8afc1c506001b809e04101f00f00760300178074033c506001e00e406002080f807803b0180074032005e283c01c00c005d02b813e09c04c024411c08002080f806002fe046b032e87142c0080030814009e02000ce5d0e283c01c00c005d027013009104001c40c204f02080f806002f00f55406002000dc04f02080f806002f00e8064009ac0c681c508f03c01c00c1040810407c03b017807c03a019cb81c508e03c01c00c105d02c015c08103e018009804101f00c005e01f00e80678a0f007001bc0c004f017eb108e018408a03e01d80e004001f00e806758974438a1700970304100071037010407c03b01800bc01d1c02680ec04001f00e80678a0e006082e813c09c04c02000e2061027810407c03001780663806d030813408a03c01000740299702820ba04f02700dc04f02280f807803001780838a0f007003001740ae04f0274130091046018008203e01800bf58197438a0f007003001740ae04f0274122081020f141e00e006002e815c09e04e826012208c040010407c030017f0235807141800ba04f02000c204101f00c005e019e283c01c00c005d02b813c09d0488230100071030810407c03001780678a14107803b01c00cf057027813a09104602000dc04f02080f8076030017807803200ee285041e00e005d02b813c09d04c0244118080030013c07c03001780832e87142e012e0700278100071030013c07c030017f141800ae04e0260100071030813c08203e01800ba3803c015808003a019005e5d0e285041a808003081780a804802080f007001f00e80678a0d506082a413007802080c0031c507282f01700b204e02632e974038a11e04e017807c02000f806401d974ba01c50a083c01c00ac04e026010005e02400f007002f010007c032012007dd00a0827013004501e00e004001f00780172e87141e00e0038017c03f97438a0e002f813c03fac42c00e003881580a804f020806f57974038a13608f04601c00b6057027813004f02080f805c01f0097141a00cf05782b015209e04e024408203fcf06282dc1600af05682a4123c80d0067831417c0af05682465811c01e00c005a024010007402800bcf06282f81760af05682440759e0c505d82dc15e0a9048cb0078030016809003600bfe07a037017808203e01e00e0060020,0x28bf2800275926cc25e4253d2464238b230b22982225212320621fbb1f551ea31de21d071c601bc61b051a39198518e018141787169f16051544144213eb135e129d1246117a110910620f960eef0e230d7c0c960b7c0a9609ef094a08f3083207c1076a06dd05db054e04f504a90436035b02d0026d020a018c012900d3007c0000) else (0xff07083701b00cf050024758974023c11804f026010804f02280f80700370107141e00a104c02440839701740b602080ff2e97e038a1700b004b02500e407002b015009e04001c40c204f01e00c0040019e046af0b002000c2054028013c04001d00cf7039019e0be05782a4122084d5e55409604a01c0071032018007603001680a403a0198003fc1c80d406782f817797438a0ff07803801800be05e02ec158080038013c08203801800671a07142c012c07f03c019e0bb0578278122080038018408203f0180066e8155025812808e0460138098030810407e03001700b405201ecba1c507f03c01800bb0578278122080038818408203f0180066f012804001e40e2064030816409804501c00c005202400c00432e87141fe0f007003001760af04f0274122080038818408203f0180067b587141fe0f0072033c17c0bc05601f00f197438a0e006002ec15e09e04c0244118080038818008203f0186340e283001760af04f0244100071030810407e03000ceda357871419e0c905b82bc12208a02b01531a07142500fe070033c1760af04f02440e2060026010407e03000cdf02ec1640af04e822c0758008003901c40c804f026810407403801800b805a029e284b01e00e407003301800be05d82dc1620af04701cc0c004802080c005a024eac7030b80390100071032014009e03001680a7588580100061028013c08a03b0100074033ac0cba1c50a083f8100071037018409e0300106b032e871428208003881b80c205e02780c0040019e283fc1c80e006f03001740b7057027013009104702000e204f02080fc061978bf20ba057010407f9701740ae02080ff2e87142c00f007002000e004f0100067ab1c0cd6065d0e2830010007102080e006002de284781e00e0038018009e03e010007c033c507802140e004c0247802e813807002080f7579974ba01c50780278130080038018409e04101f6af2e815502820e004f026009e04502080dc033fe0ee06782dc15e0a9048eaf32e07141c00c005802bc13c098048820008203e01600a39019e0b705802bc13e084d5e14107002000fe06e030015009e03e010007c03200eff072033c16e0b005782135783f81e00c104001c40c204f022810407c03c01800678a0f0070030015e09f04c02440e204101f00c003a018bf41c50b803fc19e0af04f826012208003881840be05401800637687141e00e006782bc13e081020f141e00e006002bc13e09c04c024410006102080f8060019e046af06002000c205f027811408203e01850419e080038818409e04902280e006002000c80535787141e00e006002bc13e09c04882000e206102080f8060019e0465d0e28580100061028013c040019c6855406002e816c04a02080f807603000e806401c0048003fc1f20ee07203781a80af04fe5c0e283c01c00c005802bc13e09c04c0244100071030010407c03000cd5406002000e2051022810407c03001680a403a019e283c01c00c0057827813a098048823010006102080f8060019d6065d0e285c02c00f006c0274100078030817409e04802080c003e019cba1c507803801800bb0578278122080030810407c03000ce5d0e285801e0080038018409e02000ceaf31a07141e00e00600278130080038018409e04101f00ec060019aa811e042018409e03e01d808003e0190026af2fc03c019e0c506002dc15e0a904882000e2064030817809e04101f00f0070030d5e6340e285041e00e006782ec15e09e04c0244100070030810407c03000ce340e283801800bb057827813009104001c40c204101f00c0038019,0x28c0286a27c32779273a263825ab25482494243d2362227a21ac20de20121f2a1e9d1dcf1d1b1c8e1bb31b5d1aac19ac1912188517eb17441651160515c6154614ac142113d7138e12e7124d11f7113610e0102c0fd60f220e700da20d2f0c700be30b3e0a7009f0093c08cb07e3073c0670058804c70447036c02df01d000db0000)) else (if page < 28 then (0x358197438a17007e03e0100071037013c061fe0fd07203841a80cf0628280122084e283c01c20d406803001740b6057028013c0980400104061ac42fc17c06a02000fe07d037019009e04501f00f0077ac0cba1c507f03f01c80c004001c40b804101f00ec06197038a13608f04601800ba05b02b813c09802080c3819ac0cba1c50bf05c01fc0f804001c409e03e01870235783fc1c80d4067830017c07d03d81e408203e01d80e0060019c6c11e06782d815c09e04c01c40de04f01d8083819ac0cba6360e285041f80f807802d815c08002780f00760380187033581974c6c1c50a083e016c0ae04001f40e204f01e00ec070030e283c01760ae04c0244082030cba1c507f03c01c20de060826012208003f010407003000ceb10b002000c2058028013c08a020e283c01c00ce057028013c091042f141c20cf05f02ec14009f048e002000f2071037013c09204101800675899741980c804001e40e206e030817809e045018008003397438a0f806a82000e206102780c0040019cbc6350e283fc1fa0e406a033c1920be05d82dc140091ee06a034019e0c505f028013e091ff07383901a80cf06382f81760b7e283f81e00e407083041780ae04c024410204101f00c2000fe070835418a0c105073f0e283f81e00e106a03041400910408104061f20e507003501900c50608260082030e283f81c00ce066017c0a804ee285041fc0f006c03381900c10570260100071030817809e04c02080f8061c508f03f81c009e04c01f80c004f01f00838a0fe07803901c00d406703301900c10570260122080038813c08203e0187400e283c01c00cc05701fc0e006f0307f03c01c00cc05602a010007e038017808a04101f7142580fe07203801a80cc06082b815809e04001c40de06002f010407803801870232e87142820e004001c40dc048018008003fc507f03e41e00e406a033c1920c102080c3901a80cf06283041520a0048f2035019e0c505802a4140091f907803941c20c50608104061c507f03c019c0ae03801bc09ff20f007083501920c10488104061fa0f807083501a00cd0640304140098e2838419e0c10488107b81d40e106f035019e0cc06403181520a004c024411de00ee07503841a80cf06603201800ae05402801300910424780bc04f01f00bc04001f00d5d0060027013005802080f8060008e283f81e0070037813c05fc507f03e01e00e006001c00c005402080f006fac02e00f80660320100071037014009e04c02280c005bc507f03c01c00cc064030010007002080f8061c507f03e01e00e4070835019e0cc050020408397438a17007c0354100071037013c061c507803841ba0cd06002b81580a0048f3f0be03f01f00f004001e80e005c01e7141e00e006702c0140091042d801f00f0070033810007002a013809a045010007c0338d02820b605702a010807102780f8070030e046af08f015009e03e010007c03200e005c001fe0f9072831416fc507803841bc0d4067828013a09104081c0083974ba01c508e046013c09c04c00f007002000600232e974038a1410700278130080038815009e04101f00c005fac0cba1c50b803f018008003881b808203801800b72e87141fe0d50678300140091038810407c030,0x24ca243d23c02301224d219920f2204b1f701ed61dfb1d201cbc1bfb1b881b171ab31a36197518e8183417c4175416a2164b15b1153414d013dd1352125f11df113b103b0fa10f160eb30e500ded0d890d190c9c0c520ba10ae30a7f0a0c09b5091d086907d1073906b9063b05bb055704a50418038b034102a902020141009a0000) else (0x8f03e41d00e106c035019e0be05b827412205e01f00d804001f00765c0e283e41e00e106a030015c09e04c02441000410186b00e283e01e00e106a030015c09e04c024410004101865d31b071423c0f0057027813007002780f807602e010001357974825c11e078027813007003701900a804f01f00ec06002f0100013a01bb4c6812e05701b80c804f01f00ec0600120026af32f04781e00ba057027813007002a013c07c03a010001358197438a0f807083501800a004882000e206e02080f8076030,0x6200547049303df031e0236018f00ce0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1800 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11386 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x400000000200010201108000408000002002000000000000400000004040000180004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11387 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11387 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11387 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11387 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11387 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11387 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11387 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11387 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11387 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11387 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11387 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11387 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11387 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11387 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11387 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11387 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11387 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11387 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11387 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11387 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11387 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11387 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11387 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11387 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11387 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11387 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11387 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11387 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 8, refAt (1792+i.val)<11387 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1800) : refAt i<11387 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11387, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1800) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11387, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1800
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5390038c089c00e3074f0038c08dc00e306e30038c269c00e30dff0038c0f2400e3081d0038c36bc0db5000b80db8002e1b5a000b85378002e1bd2000b83f68002e0846000b84878002e1af6000b86328002e0842000b82da8002e083a000b82d88002e0832000b83968002e0e52000b852c8002e00b6000b80308002e00c6000b80338002e00e2000b83ad8002e0c42000b83b28002a0eb70c6503adc36b40eb70a6f03adc10840eb7041d03adc10640eb7072d03adc29640eb7005b03adc16c40eb70de903adc16d40eb70d7b03adc1d6c0f3b00e303cec037c0f3b00db03cec1d940f3b04a703cec187c0f3b05e503cec12b40f3b0a91021841d960b6e0765823881d960bea076585a781d96046e0765822881d9611ba0765855581d960b5e076584d381d9607f60765854181d96095a0765865f81d9610820765827981c9a0eb70c6503adc36b40eb70a6f03adc29640eb700f703adc019c0eb7006303adc01840eb7005f03adc016c0eb7036303adc10840eb7041d03adc10640eb705b103adc16d40eb7021f03adc08d40eb706ad03adc002c0eb704a703adc18640eb709e103adc1d440eb7076b03adc0ce40eb7033303adc2ce40eb70a8303adc295c0eb70b4703adc03140aa107518261820120c3b061d05424193e094e064f82f28193e129e064f80f18193e143a064f84d78193e09da064f82178193e0436064f810b830b200170b4f0005c10840017041d0005c1064001705b10005c16d400170a6f0005c08dc001704510005c237400170aab0005c16bc001709a70005c0fec00170a7f0005c32fc001707270005c1444001707170005c1b3c001705bb0005c002c0c9f00070327c1c540c9f080302644144613860a708279c253c09e701e304a8401c600ce00718031801c600ba00718210801c6083a0071820c801c60e52007182d8801c61bd2007182da801c61b5a00718537801c60fda00718211801c6121e007186bd801c6046e0071811a801c618ca00718007801c60bb2007183c0801c6171200718386801c6039200718072801c601ce00718074801c60eda007186d9801c60856007184a7801c603c600718279801c60b9200718038814460b4607f48279c1db409e704a90279c110409e7093b0279c179c09e707650279c2e5c106501c9821080726083a01c9820c807260e5201c982d880726001e01c98031807261b5a01c98537807260fda01c9821180726121e01c9811b80726046a01c9863280726197201c9838b807260a6a01c981e38072611fe01c980a780726023a01c983c180726040201c9843e807260ee601c984d38072607a201c984e1813ca036f0de900dbc1fb4036f042300dbc243c036f0d7b00dbc08dc036f023500dbc3194036f043300dbc10d4036f03ff00dbc06b4036f093d00dbc0174036f006300dbc03dc036f010500dbc041c036f0dfb00dbc06dc039304a700e4c18640393062100e4c1794039308c900e4c11f403930a5300e4c162c0393043700e4c160c03930a1100e4c10bc0393036d00e4c07240a2304570288c37e40a2304310288c07840a2301c70288c13b40a230d8b0288c24cc0a2309350288c0f940eb501c98253807260bca01c9821a80726035a01c9849e80726142201c98217807260c2e01c982638072618ca01c983f680726084601c984878072607fe01c980838072600c601c9802c80726086601c9811a80726083a01c982d880726083201c98396807260e5201c983928072606c601c9863580726001e01c98251807260aba01c984ba8072603fa01c980e481446036a051182768144603c2051182888193e0862064f83a88193e0f6e064f80fa828820b17043302c5c18840b17061902c5c129c0b170c6502c5c1fb40b17042302c5c243c0b1703ff02c5c03dc0b17023502c5c23240b17047d02c5c315c0b17058b0327c100c0c9f040105144162e0fda058b82118162e121e058b86328162e07fe058b821a8162e127a058b83108162e0f92058b83ce8162e08ae058b81b28162e0866058b830c8162e094e058b807b8162e046a058b84648162e08fa058b82f28162e020e058b807e8162e00c6058b811b8162e0b16064f81b88193e06e6064f85748193e10be064f84f18193e018a064f82178193e1bfa064f82888193e0862064f853d8193e0126064f80458193e016e064f83238193e131e064f84c281ca20b17036502c5c10cc0b17062102c5c18640b1704a702c5c31940b1703ff02c5c03dc0b17023502c5c23240b17047d02c5c17940b17010702c5c04140b1700fd02c5c01740b17043502c5c1fb40b17042302c5c08dc0b1707ad02c5c10c40b170dfd02c5c10bc0b17039702c5c2a040b17058b0327c1b640c9f061f0327c20f40c9f083f0327c177c0c9f064f04ebc176413af045d04ebc10640e51079d821981e760c32079d825381e7601ee079d811a81e761192079d823e81e7600c6079d821a81e76035a079d820e81e760b62079d820c81e7618aa079d839481e760b76079d800781e760fae079d829a81e760b72079d83ce8275e018a09d784eb8187a14a706190529c185c14a704a70529c08dc14a702350529c108414a705b50529c107414a705b10529c106414a707290529c278414a7000f0529c2e2414a705d90529c201414a7007302ef406de1af601b786f4806de086a01b780d6806de1bf601b78632806de0fda01b78211806de121e01b781ff806de020e01b7802e806de127a01b78219806de046e01b78705806de0b0601b78508806de043601b78706806de084a01b783a7806de0dc601b78374806de0dba01b78379806de084e01b785ba806de03c201b780db8294e14a60bd785eb8380a14a705110529c109414a704270529c1bcc14a706dd0529c1d3c14a704c70529c319414a707ed0529c108c14a7090f0529c0ffc14a700f70529c017414a704350529c10cc14a706f10529c1a5414a70df70529c14ec14a704570529c088c14a7041d0529c16c414a704190529c1cb414a707290529c003c14a70a53064ec383c1939) (ReplayFast.packedGroup 3 0x55d839481576001e055d852e815760dfe055d82ec815761086055d86338190a071f000b01c7c1bcc071f06dd01c7c1ba4071f042501c7c109c071f01b701c7c36b4071f0a6f01c7c37a4071f07ed01c7c108c071f090f01c7c3194071f045701c7c1074071f05b101c7c1064071f0c7b01c7c1cb4071f072901c7c0d8c071f0a5901c7c003c071f005d01c7c018c071f00f701c7c041c071f053501c7c1574071f0e0301c7c1bc4071f053b01c7c14e4071f038901c7c0e3c0ea705f103a9c1d6c0ea70a5d03a9c10c40ea70c8103a9c25640ea70753055941d6e0e9e075b811b81d6e0dc6075b84d381d6e1af6075b863281d6e129e075b803881d6e142207dc8038c078c00e3094f0038c1bc400e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9981b1802660de20099807b802660a7600998083802660dd20099821280266084e00998632802661bfe009986f98026607920099855c802660bd200998251802660f1a009983e380266165e009985c3802660ca20099852d802660c8e09d8803ec08d400fb000f003ec297400fb0099003ec025c00fb007d03a9c01d40c01055d8374815760e5a) (ReplayFast.packedGroup 1 0x2660fda0099821180266083e0099820d8026600c60099823c802660e420099820b802660cbe))))
def a0 : List (Nat × Nat) := [(5,0x32e07141e00e106a02b813c0980488200082030), (56,0x6b032e87142e00ff07c03841a80c1050026012208003881b809e030), (62,0x6b032e871429c0fe06701b80da069028013c05e01f), (76,0x3581974ba21c50a083f81f00e106a03401820ae04f0260100071037013c08203e01d80c005e01e), (219,0xe283c01c20d406002b813c0980488200082030), (228,0x32e07142820e106a03041740ae0500278130091037013c082030), (455,0xd601c507803841a80ae04f02601220800278104074030), (633,0x7f83841a80d0064830414009d), (648,0x3401920c1056828013a091), (686,0xd6065d2e8071423c0fe067027813004f01f00ec05e020), (709,0x358997438a0f007083501800ba057028013c09104001e4082030), (782,0x1ac42fc0d404001fc0f206402a00f805e01f), (807,0x35887142820ff07083501a00c105001e409c041), (936,0x3ab1c0caa812e038819007c03b01800bc03e004), (941,0x6b032e87142e00ff07803841a80c104c0244100071037013c082030), (1321,0x1ac4cb81c509704781740ae04f02600e206402780f8060020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f10049c14e4012702270049c1094012704270049c018c012704350049c107c0127041b0049c32a401270d850049c06dc0127009300f3c171c03cf053500f3c197c03cf0ccd00f3c009c03cf0cad00f3c047408b501b7807b806de0a7601b7805e806de046a01b782ad806de0d1201b7803b8180201330c65004cc0ffc01330433004cc1074013305b1004cc10641b09007d8632801f61bd2007d83f6801f60846007d8487801f607fe007d8031801f60866007d811a801f60842007d82da801f6083a007d82d8801f606ce007d820c801f61972007d8394801f61966007d8007801f6023a07168005c37a4001707ed0005c108c0017090f0005c35ec0017041f0005c08dc001702350005c07c400170c650005c06dc00170dad0005c29bc0017000b003ec109400fb007d004cc2d3c01330af7004cc234c013305c1004cc11440133043b004cc129c01330619004cc1884013301e7004cc0fec013301b1004cc36c4013305e5004cc015c01330a83004cc10dc01330061004cc03dc01330107004cc01bc0133064f004cc263401330c03004cc10c401330483004cc1874013300c5004cc02fc0133027d004cc1ca401330a5b004cc279401330473004cc02041539007d80db801f61b5a007d8537801f61bd2007d83f6801f60846007d8487801f6046a007d8632801f600fa00998253802660c32009983108026603ce0099802b8026601ee0099804c808ee1192047c80f3c129c03cf05e500f3c36b403cf021f00f3c35ec03cf07ed00f3c108c03cf041f00f3c08dc03cf036500f3c2bc403cf043700f3c2d1c03cf015100f3c36c403cf0db500f3c26b407a1009986f4802660fda009986bd8026608460099848780266036e009980058026600fa0099831080266013201e7822b8079e094e01e782f28079e0e3601e7811a8079e01ee01e780838079e119201e780508079e08ba01e7820c8079e0e5201e7811d8079e086201e782c28079e016e01e782a38079e14f601e782178079e148e01e7830f8079e03ce037182e280dc601f6037181db80dc6086e0371859280dc6171e0a10811dc1fb404770423011dc117404770419011dc1cb404770363011dc278404770729011dc03dc0477005d011dc0164047704a7011dc179404770dad011dc29bc04770235011dc31940477094f011dc078c0477023b01b8c095c06e3099501b8c0ccc06e3033701b8c2fac06e30c9901b8c14cc06e305c501b8c2abc06e3052b01b8c085c06e3043701b8c1a441451025783948095e0c2e025785c48095e0bb205de811dc078c0477094f011dc1fb404770423011dc117404770419011dc1ca40477072d011dc129c047705e5011dc36b404770a6f011dc08dc04770235011dc319404770371011dc01a4047708d9011dc0dcc0477006f011dc16a4047708f1011dc228c047705c5011dc2abc0477052b011dc269c04770437011dc13cc145100a1831080286046a00a1807b80286119200a180318028600be00a1802e8028600b200a18253802860bca00a1830b802860c2a00a183f680286084600a1820f80286083600a18632802860142023b8660808ee001e023b832f808ee0e42023b81b1808ee082e023b83e3808ee170e023b819c808ee0666023b819b808ee1672023b8299808ee14b6023b810b808ee0aa2023b8111808ee018a023b84f7810da014306190050c185c014304a70050c08dc014302350050c1ca4014309e10050c003c014308070050c2e24014305d90050c01cc0bbd00998253802660bca009986d68026614de0099811a8026618ca0099820e802660b620099820c802660e5a009983948026606c60099852c80266001e0099802d8026600b2009980318026601ee0099808380266119200998050802660132023b8218808ee016e023b83a1808ee0d920546804cc078c013100a1820e80286083200a184f0802860c3200a18253802860b6600a185f5830ea01330419004cc278401330619004cc129c01330235004cc0edc0133015b004cc1a6c013305bb004cc17ac013309bf004cc0cd401330333004cc16e401330d87004cc0f1c1469007d8005801f6084a007d8213801f608e2007d82fa801f6036e007d86d6801f614de007d86f4801f60fda007d8211801f6121e007d86bd801f6083e007d820d801f6046e007d8632801f60e9e007d8371801f6114a007d8374801f60dba007d8379801f6134e007d81c7801f60946007d803e80266102a009983b68026606ca009982f38026600ae0099849d8026600ba00998031802660882009987048026608da0e06803ec0e3c00fb000b003ec1d3c00fb0237003ec1b8c00fb09a7003ec06dc00fb0dad003ec29bc00fb0de9003ec1fb400fb0423003ec243c00fb0d7b003ec01f4013300e5004cc29e40133045d004cc253c013301e3004cc26bc01330419004cc086c013308f1004cc14ac013304f3037c401f60016007d8378801f61af6007d80db801f60e9e007d811b801f60dc6007d84d3801f60946007d81c7801f60de6007d836e801f60dd2007d8212801f6084e007d86d6801f614de007d86f4801f60fda007d8211801f6121e007d820f801f60836007d8632801f600fa0099802b8026614b2009981b28026606c200998396802660cbe0099811d8026617020099821b8026604ae0099852d80266001e009983e3802660bca009985a280266004e009983838026600660099802080266013e0099825580266178e0642803ec002c00fb06f1003ec35ec00fb01b7003ec1d3c00fb0237003ec1b8c00fb09a7003ec128c00fb038f003ec36b400fb0de9003ec1fb400fb0423003ec243c00fb0235003ec319400fb005b003ec03dc00fb075b003ec14e400fb0dff003ec0f2400fb0ab9003ec01f40133045d004cc10640133072d004cc1e6401330727004cc0d8c01330083004cc0d2401330b310300401f60de2007d807b801f60a72007d829d801f60142007d802e801f618ca007d82ae801f600fa00988251c319409470b1d0251c1f74094703bd0251c2cfc1421) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9384878024e083a009382d88024e0832009386628024e01ca009383968024e0eda0cb0803ec319400fb0de9003ec1fb400fb0423003ec243c00fb03ff003ec018c00fb005d003ec10cc00fb000b003ec107c00fb041b003ec01f4012704250049c1ba4012706dd0049c109c0127009300f3c1bcc03cf0e0300f3c381c1c11009380058024e00fa0093836e8024e18ca009386f48024e0fda009382118024e121e009381ff8024e00ba009382198024e01320093822b8024e012601e7822e8079e083201e783968079e0e5201e7866e8079e192a0d4a8049c37a4012707ed0049c108c0127090f0049c002c0127007d0049c1b74012700990049c115c01270c650049c0ffc012700f70049c10cc0127) (ReplayFast.packedGroup 2 0x3ec319400fb0de9003ec1fb400fb0423003ec243c00fb03ff003ec017400fb0435003ec10cc00fb000b003ec01f4012700910049c024c03cf042100f3c115c03cf06e900f3c31ec03cf045d00f3c382403cf041900f3c37bc03cf072d00f3c1ca403cf0ce1066e4024e0866009383f68024e0846))))
def a1 : List (Nat × Nat) := [(5,0x7141e00e106a02b813c0980488200082030), (62,0x35807141e00d406002b813c0980488200082030), (76,0xcba6340e283801800ae04f026010007102a010407c030), (80,0x35887142820f006082b813c09804001b809e04101f00ec06002f), (219,0x358197438a14104001c40dc06102f0140060020), (299,0x1ac4ba011e04f02600a804f01f00ec04000e), (593,0xf907803841a80d00608280082030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1818c8028616f600a1822a8028612760750804bc1084012f041d004bc1064012f05b1004bc1fb4012f0423004bc243c012f0c65004bc16d4012f0367004bc1cb4012f0a59004bc018c012f0479004bc1c94012f0417004bc019c012f0363004bc1ca4012f0237004bc08d4012f00970050c0284047701e7011dc0814047706cf011dc16ec04770715011dc2ce4047707c7026140816029e020583ef808160fb60a968050c08dc014302350050c31940143059b0050c135401430b230050c1e0c014301510050c16ec014309f502dc4025e08420097820e8025e0832009782d88025e0fda009782118025e121e009786328025e0b6a009781b38025e0e5a0097852c8025e00c60097823c8025e0e4a0097820b8025e00ce0097802d8025e06c6009783948025e046e0097811a8025e012e00a180508081603ce020582618081616720205864c808160b76020580a782fb203cf042100f3c16c403cf053500f3c1c5c03cf020100f3c053c03cf03c500f3c1dcc01eb09f1044f40286084200a1820e80286083200a182da80286046e00a185bd802860f8e00a18377802860bfe00a181a3802860e2a00a1811f8028613e200a1851d802860a2206ce804cc0ccc0133033702984025e0842009782d88025e046e009780f48025e0b360097826a8025e0b96009783c18025e17c60097826181c5a00eb007d003ac002c00eb0de9003ac1fb400eb0423003ac243c00eb0d7b003ac08dc00eb0235003ac319400eb0239003ac29bc00eb0de3003ac026400eb0425003ac109c00eb0075004bc129c012f0621004bc182c012f05e5004bc02a4012f00970050c1174014305b10050c1064014304570050c1cb4014307290050c2784014303630050c296401430d2b0050c34dc0143005b0050c017c014300610050c02f4014300f70050c041c014305c50050c330c01430de50050c1aa4014308c90050c0edc0143015b0050c1c9c014300b10050c1ee40143069b0050c0f1c014304370050c362c01430a3506bb4025e0c42009783058025e0152009782538025e0bca0097811a8025e046e0097811c8025e14de009783f68025e0846009784878025e083e0097820d8025e18ca0097863d8025e012e00a1802b8028614b200a1839b80286040a00a18396802860cbe00a1821b80286083200a1864a80286001e00a183ee80286083a00a185de8028608ae00a1807c8028601760cc0804bc31ec012f0621004bc182c012f00a9004bc1fb4012f0423004bc243c012f0235004bc3194012f00bd004bc0284012f06a9004bc115c012f0d85004bc1074083100758212801d6084e00758238801d6046a0075811b801d6047200758537801d60fda00758211801d6121e0075820f801d6083600758632801d60e9e00758452801d60dd20075836e801d60de600758216801d600ea009783b68025e08aa009782eb8025e0bce0097869c8025e0dbe0097849d8025e0832009782208025e083a0097822e8025e08ae0097863d8025e012e00f5802b803d614b200f5839b803d6040a00f583ea803d6102a00f5866d803d60fba00f5805d82ef2012f005d004bc018c1c0d00758374801d6084a00758213801d6046a0075811b801d6047200758537801d60fda00758211801d6121e00758632801d60de20075803a8025e08ba009782d88025e08320097822b8025e0e5a009783948025e14b20097864a8025e00ba0097805e8025e01ee0097866e8025e1a0e0097839e8025e07f2009785938025e042e009784ef8025e1a1e0794803ac1bc400eb0235003ac08dc00eb0239003ac29bc00eb07ed003ac108c00eb090f003ac107c00eb041b003ac319400eb0c7b003ac079c00eb0057003ac296400eb0355003ac0d8400eb072d003ac197c00eb0a5b003ac106400eb0c95003ac003c00eb041d003ac115c00eb0027003ac1a1c00eb0535003ac07bc00eb00f5003ac027c00eb06c7003ac163c00eb0097003ac01d40c0101e7863d8079e0de201e7836e8079e0e9e01e782128079e084e01e783f68079e084601e7820f8079e083601e7811b8079e18ca01e780318079e01ee01e786c28079e195201e7829c8079e0a7601e784dd8079e036e01e781138079e044601e782e38079e0bae01e7832f8079e099a01e782f28079e197a01e784088079e154e01e783ee8079e13fa01e780df80f4201330d7b004cc002c0133007d004cc08d401330237004cc08e401330de3004cc29bc0133079b004cc37a4013307ed004cc108c0133090f004cc319401330421004cc16d40133041d004cc16c401330419004cc1cb401330729004cc29640133000f004cc017401330063004cc02f401330649004cc1e04013306ff004cc176401330725004cc105c013307c7004cc026403cf076d00f3c34fc03cf0a2700f3c341c03cf06ab00f3c169c0d850099807b8026600c600998210802660b620099820e8026608320099839480266001e0099811a8026601ca0099838b8026619720099829a80266029e0099808e802661956009981008026611760099811380ff200fb000b003ec37a400fb07ed003ec108c00fb090f003ec08d400fb0c65003ec10cc00fb03ff003ec016400fb005d003ec018c00fb0065003ec03dc00fb007d004cc185401330621004cc182c013308c9004cc02a401330745004cc294c0133009900f3c18a403cf042500f3c115c03cf042700f3c024c03cf045d00f3c106403cf072d00f3c1ca403cf0ce106484024e1bd2009383f68024e0846009384878024e18ca009382198024e07fe0093802e8024e00c6009383108024e01ee0093811a8024e1192009385298024e0c16009380548024e0e8a0093804c8024e08ae009381b38024e017a009386f28024e0c32009382538024e08fa0093829d8024e00ee009383148024e00ce0093820f8024e0836009386c28024e012601e7832f8079e199a01e786578079e015a01e780588079e023a01e786498079e19be0c168049c182c012706290049c31940127000f0049c1c14012706430049c0ddc1925) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa18210802860b6200a1806d8028601be00a185a78028611b600a18050808ee0476027d857e8259204770421011dc16c4047700db011dc037c0477041d011dc08dc04770db9011dc16e404770205011dc1b3c047705bb011dc11fc04770599011dc1e240bfd00a182e5802860d8a0788804bc3194012f07ed004bc108c012f090f004bc16d4012f0367004bc1084012f041d004bc1064012f072d004bc2964012f00f7004bc018c012f0363004bc1ca4012f05b1004bc2d3c012f0235004bc1ab4012f00970050c16dc014304510050c2c04014305af0050c0fec01430a870050c1dac014300a1011dc02ac04770689011dc14e404770887011dc372c04770a57011dc1e4c11d100a182db8028608e2) (ReplayFast.packedGroup 2 0x9f601b6027d806f809f6169e027d811a809f60be2027d834b809f61696027d83c9809f6086e027d8058809f60d46027d8055809f60bde027d8200825fa047705b5011dc0d9c04770237011dc08d40477059b011dc1354047705cb011dc2c8c0477017f011dc1e0c04770a99011dc054404770175011dc264c11c1))))
def a2 : List (Nat × Nat) := [(58,0x7141e00d40570278130091040013c082030), (62,0x7141e00d406002b813c0980488200082030), (73,0x6b10e283c01c00c00570278130091040010406002f), (75,0xd6065c0e283801a80c105d02b814009e04c02441000710370138082030), (76,0x46008a038010006402c005), (80,0xd6065c0e284b01e00e006a03041740ae05002440e206f0300138078030), (122,0xe406a033c18a0b00568280122084), (243,0x197025c0d406783141820ba057028012208403700f806000e), (258,0x1a80cf06283041740ae0568280122084), (285,0x65c0e2835019e0c105d02b81400980488214100071037810407c01f), (318,0xe046af0e285801a80cf048821010007103781900c204e017808003e019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x270003c2d3c000f02350003c3194000f03630003c2964000f0b390003c0164000f00610003c018c000f00670003c02f4000f04770003c11e4000f0a1b0003c14d4000f07150003c0cec000f0007000fc130c003f0463000fc2cec003f060b000fc0bc4003f036f000fc1cec003f001f051040bc618ca02f180558221a04fb03a303c3402861bd200a183f680286046e00a186bd8028600fa00a180b880286116200a1805081cb202e3078301024028606c600a1804b8028600ea00a185a78028600fa00a18005802861bd200a183f680286084600a18487802861af600a1820f80286046e00a1811a8028618ca00a1852c8028600b200a180318028601ee00a18083802861b7a00a18356802860bca00a18050805c6040a017180b8809f604fa02f182dd80bc6083a02f1822b80bc605e20319830c80c6613c2031983a880c660ed60319819980c66066e0319803980c6617d60319829980c6608be0319810b80c6601620319845e80c66086e031983dc80c66172207dc8178c109405e304270178c2d3c05e307ed0178c108c05e3041f0178c08dc05e304290178c180405e3074f0178c200405e3043b0178c36e405e30b190178c25fc1b75027d8632809f6169e027d852c809f61b7a027d82f2809f6046a027d807b809f60d5a027d8083809f600c6027d8030809f600b2027d802d809f606c6027d811b809f60476027d830c809f613c2027d8121809f60ed6027d819a809f60666027d819b809f600e6027d8319809f61b0e027d8299809f6044e027d8069809f6078e027d810b809f60162027d845e809f6154e027d8217809f6086e027d83dc809f61722027d80df809f60f26027d81de809f613e6027d850381b6a048704c302f5408ee18ca023b8300808ee1002088680b8c109402e3042700b8c08dc02e3060b00b8c202c02e30b7b00b8c1d3c02e306e900b8c24ec02e304c300b8c36e4137900a18632802861bd200a183f680286084600a184878028614b200a180318028606c600a1804b8028600ea00a185a78028600fa00a18005802861af600a1820f80286046e00a1811a8028603d200a182cd8028609aa00a181d180286164600a183c1802860dc600a1856e8028602a200a180b8802860c2a00a1830c802860c1600a184f08028613ce00a184de802860f0e0c9a804bc01d4012f007d004bc002c012f0de9004bc1fb4012f0423004bc243c012f0d7b004bc08d4012f0c65004bc1084012f05b5004bc1074012f05b1004bc0d9c012f0419004bc1cb4012f0729004bc0d8c012f0a59004bc018c012f0067004bc02f4012f00970050c1884014300a1011dc08ec048704510121c2bec04870b010121c0c74048707930121c36441521023b81b1808ee18ca023b82da808ee06ce023b852c808ee00c6023b8033808ee0142023b8082808ee01fa023b805e808ee00c2023b8210808ee083a023b820c808ee0b62023b85a7808ee046e023b811a808ee047602438121809f6040a027d8367809f60b76027d838a809f60ec2027d859c809f61276027d8220809f605e2027d813e80c660706031981c281dfa05e302370178c1bbc05e305ff0178c36e405e3059902dc409f60f92027d8114809f60eda027d811b809f6046a027d8238809f60bea027d82fb809f60c4a027d8392809f60cc2027d820b809f61696027d849c809f60f26027d83e3809f6102a027d8261809f60162027d829b809f60d46027d83d2809f60422027d8254809f612ee027d831e809f6143e06588121c1084048705b10121c1074048702370121c135404870b230121c1e0c04870d3d0121c0a94048701510121c1b3c0487059902dc408ee169e023b846d808ee05e6023b840c808ee09aa023b81fd808ee12fe023b86e180c8a014304210050c1074014304190050c16c4014305b50050c2d3c014304790050c1c94014304170050c0284047701e7011dc16dc04770243011dc0c6c047702f1011dc11c4047707c7011dc24ec047703fb011dc110404770a87011dc1dac047704ad011dc130c134901e782108079e083a01e7820c8079e0b6201e7823c8079e0e4a01e7820b8079e0b6a01e781b38079e046e01e7811a8079e18ca01e780f3808ee040a023b8367808ee0b76023b838a808ee1672023b83e38130a014304210050c16c4014302370050c07a4014307830050c2e74014304c3038b4025e08420097820e8025e0832009783948025e0e5a009782d88025e00ea0097803e8025e0016009786f48025e0fda009782118025e121e009786bd8025e012e00a18253802860c3200a18305802860bca00a18050808ee01c6023b8243808ee0476027d8218809f6095a0a908050c10840143041d0050c106401430c650050c08d4014303630050c16d40143060b0050c0d9c01430a590050c016c01430cc30050c1c9c014309e10050c1864014304a70050c041c014300f70050c018c014300590050c16c4014302370050c1ab4014307510050c07a4014303330050c0cdc014300730050c2ce401430beb0050c14cc014309e70050c16ec01430a570050c16cc014300b10050c2bfc0143014f0050c081401430af90050c0edc0143015b0050c1ee40c61009786328025e1bd2009783f68025e0846009784878025e0b6a009781b38025e08420097820e8025e0832009783968025e14b20097807e8025e017a009780308025e06c6009783948025e0b620097803a8025e169e0097803e8025e0016009786bd8025e046a0097804b8028601be00a1806d802860142027d811d809f60b6e027d8228809f60b5e027d81fd809f6150e027d8256809f60156027d838f809f60be2027d83c9809f6086e027d8058809f60d46027d852a81da204770421011dc16c4047700db011dc037c04770c65011dc16d404770367011dc107404770419011dc1cb404770a59011dc02f404770067011dc018404770b4f011dc08dc0477023b013ec081404fb06cf013ec16ec04fb047f013ec1d8404fb0769013ec09f4063306ef018cc17fc06330db9018cc16640b71) (ReplayFast.packedGroup 3 0x2350003c07c4000f0c650003c0284000f04190003c116c000f041d0003c115c000f0007000fc007c06370267018dc129c06370615018dc185c06370619018dc179406370723018dc113c063707c7018dc0c6406370057018dc1cdc06370af1018dc10dc06370db9018dc2c7406370401054f40c66004e0319803080c6600c60319823b80c660ea20319819a80c66067205528133c1fb404cf04230133c107c04cf02370133c1d3c04cf023b0133c36e415e1001f822d8007e004e001f82128007e084e001f82388007e046e001f83058007e04ce001f832e8007e08aa001f83008007e0e9e001f83748007e0de6001f849d8007e1b72001f83a88007e006e091c8003c1fb4000f041d0003c115c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f820e8007e00c6001f80338007e08ae001f823c8007e1436001f80138007e1672001f829a8007e0e2a001f819d8007e179a001f819f8007e068a001f83428007e06a607fe8003c37a4000f07ed0003c08dc000f0d7b0003c01f4000f01710003c22c4000f00970003c01d4000f0b4f0003c002c000f04230003c243c000f041f0003c106c000f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x784588001e00ea000782118001e121e0007820f8001e08360007811a8001e03e2000786328001e000e001f83948007e0cbe001f820c8007e08b6001f81b18007e14b2) (ReplayFast.packedGroup 0 0x786f48001e0fda0007811b8001e1af60007803e8001e02e2))))))
def a3 : List (Nat × Nat) := [(3,0x38a0f006a033c15c09e04c0244100071037010406002f), (75,0x197038a0f006a02b813c0980488200082030), (184,0xd406783141820ba05702b4140091), (243,0x197038a13a097035019e0c105d02b814009104202000dc04101f00e006001f), (285,0x358197438a08003881b80c204802080f807002d), (289,0x3ab1c0caa812e037019007c03001780b403e004), (307,0x6b032e87141a80cf060828013009104001c40dc061024010407c02d), (318,0x3141780ba050027813a085), (376,0x8003881b80c204d02080f807002d), (396,0x756381955028207102280f807803b01800bc05a01f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x237003ec001c00fb03d9003ec0f5c00fb0235003ec05ec00fb0179003ec37a400fb07ed003ec108c00fb090f003ec35ec00fb007d0040c1c7401030d7f0040c01fc010306c10040c28b401030d810040c129c010306190040c182c010302390040c01d4010304870040c2d3c01030b6f0040c1174010302c70040c0b2c0103026d0040c1064010300b30478401fe046a007f811b801fe02f6007f80bc801fe0fda007f8211801fe121e007f8632801fe0842007f82da801fe083a007f82d8801fe06ce007f820c801fe01ca007f8396801fe0e52007f8219801fe169e007f81b1801fe14b2007f803a801fe0b5e007f802d801fe0e4e007f865f801fe0886007f866180b9200fb0235003ec08dc00fb0007003ec05f400fb017b003ec05e400fb0de9003ec1fb400fb0423003ec243c00fb0d7b003ec107c00fb0c65003ec01f400ff06c1003fc01fc01030dad0040c08e4010300750040c182c01030b4f0040c2dbc0103043b0040c16fc010300ab0040c007c010300570040c2964010307370040c328415e1007f8003801fe1af6007f86f4801fe00fa007f8360801fe094e007f82f2801fe0c32007f811a801fe046e007f80bd801fe02f2007f8516801fe0426007f83f6801fe0846007f8487801fe18ca007f8219801fe07fe007f86c0801fe00ba007f807b801fe020e007f8218801fe1b32007f862c801fe1456007f8631801fe0eee007f83df801fe085e007f8115801fe0102007f803f81cb2010302370040c001c010303d70040c1fb4010304230040c107c010304190040c11640103045d0040c117c010303b90040c17340125007f8219801fe046a007f811b801fe02f6007f80bc801fe17b2007f8360801fe15c2007f8632801fe0e52007f8635801fe0f6a007f8393801fe0a7e007f80fb815ca00fb0237003ec0f6400fb03dd003ec08d400fb017b003ec05e400fb07ed003ec108c00fb090f003ec319400fb0421003ec16d400fb041d003ec0d9c00fb0419003ec1cb400fb0729003ec0d8c00fb0a59003ec016c00fb000b003ec10cc00fb0a95003ec2d3c00fb05af003ec01d400fb0727003ec32fc00fb0443003ec330c05c9007581ec801d607ba007581e9801d6078e0075828e801d60b020075808b8119a001700630005c10840017041d0005c1064001707290005c16c40017000f0005c32e400170823038b4001e1bd2000783f68001e0846000784878001e1af60007820f8001e046e0007811a8001e18ca000780058001e00fa0007803a8001e169e0007804b8001e084a000782138001e08e2000782fa8001e000e007f83b6801fe0c42007f822a801fe0852007f8300801fe0e9e007f8371801fe0dba007f8228801fe0876007f86dc801fe040a007f84bf801fe15e2007f8458801fe1b76007f8330801fe00ae007f840a801fe0c0e007f8030801fe017a007f858d801fe0102007f803f8032e183600cb82ac8032e0162072c8003c025c000f04250003c01d4000f0b4f0003c01f4000f000b0003c37a4000f07ed0003c108c000f090f0003c08dc000f02350003c07c4000f0c650003c001c019700cb006fc29bc01bf05c1006fc114401bf0af7006fc10ec01bf04a7006fc186401bf060b006fc1c7c01bf03fb006fc121c01bf0793006fc2a4401bf08f5006fc29f401bf0253006fc0b5401bf006f006fc296401bf00b1006fc02f4124d00cb80038032e012e00cb803a8032e00fa00cb80058032e1bd200cb86bd8032e0fda00cb82118032e014200cb822e8032e083200cb83968032e0fda00cb80508032e0b6200cb822b8032e046e00cb80b88032e084600cb822e8032e0b7600cb820c8032e03e200cb853e8032e116200cb81148032e169e00cb84878032e046a00cb86328032e06c600cb852c8032e00b600cb802f8032e00c200cb805e8032e019600df82538037e0c3200df83058037e13c200df86618037e0bca00df83938037e078e00df813e8037e0f9200df806d8037e0b7200df80a88037e1b7200df841b8037e13d600df85ee8037e11b200df846f8037e059600df81668037e042200df84f38222a01b7034d006dc27dc01b706b304044032e0fda00cb82118032e014200cb822e8032e0b7600cb81148032e169e00cb811b8032e046a00cb86328032e085200cb83008032e0e9e00cb83718032e087600cb81078032e1b7200cb84bf8032e12ce00cb82dc8032e043a00cb8388836fa014300e30050c037c014300db0050c0284019704a70065c187c019705e50065c0884019709a30065c10c401970b4b0065c25fc145900a1821280286084e00a185a780286085200a183a7802860dc600a1837980286087600a184bf81a5a000f00970003c1094000f00750003c2d3c000f007d0003c002c000f0de90003c1fb4000f04230003c243c000f041f0003c106c000f0c650003c001c01430a6f0050c1704014304510050c2bdc014308d30050c23440143043b0050c129c014306190050c182c014303fb0050c2a1c014308f50050c007c014300570050c2964014304110050c0d540143072d0050c091c014302590050c2c1401430a5b0050c094c014300270050c1d440143003702644007e046e001f811a8007e00de001f82538007e0bca001f830c8007e01ee001f83448007e0906001f829c8007e0f66001f80658007e08ea04368003c025c000f00750003c2d3c000f007d0003c002c000f0de90003c1fb4000f04230003c243c000f0d7b0003c08dc000f02350003c07c4000f0c650003c05c4000f08b10003c001c003f045d000fc16c4003f0a7d000fc1064003f05bb000fc115c003f072d000fc0d8c003f0a59000fc016c003f001f0050c099c014302f10050c330c014308a30050c1c9c014307c90050c0284050b05b90142c36e4050b08370142c1004059500a184f08028601ee00a180308028618be00a181a68028618ba00a1830d8028615ea00a180158154a003f0363000fc1fb4003f0423000fc1174003f0237000fc182c003f074f000fc1b8c003f0b11000fc36e40509) (ReplayFast.packedGroup 3 0x7f86d6801fe00ea007f85aa801fe1446007f8138801fe016608f0803ec08d400fb0237003ec001c00fb017b003ec05e400fb0de9003ec35ec00fb007d003fc10d400ff0093003fc020400ff071d003fc28cc00ff007f004bc1b04012f0a2d004bc27a4012f04a7004bc186408f90081811b80206086a0081803a8020614de008181ec8020607ba0081811a8020602f6008183f6802060846008184878020618ca008180408025e0d82009784f48025e094e009782f28025e1b320097821b8025e01ee009781b28015a012709cb04e64020614de00818632802060842008182da80206083a0081820c802060e5a00818394802060e4e0081852c8020606920081802d802060016008183c582a1a00fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d837e801f602f2007d80bd801f602fa007d8238801f600fa007f83b6801fe0c42007f85d2801fe16b6007f82f3801fe0d82007f851b801fe0892007f849d801fe0842007f82da801fe0882007f820e801fe0b62007f81b3801fe0832007f8396801fe0e52007f852c801fe0986007f8031801fe134a007f8236801fe0866007f85a7801fe1372) (ReplayFast.packedGroup 1 0x1e1bd2000786bd8001e0fda000782118001e046e0007811a8001e18ca000784878001e000e))))
def a4 : List (Nat × Nat) := [(3,0x1c507802b813c0980488200082030), (5,0x32e05041b80ba057028013c09404881b809e04501f00f0060020), (15,0x35887142820e404001c40dc0610280134060020), (58,0x6a83141820ba050027813a091), (73,0x1f20f006a8304082030), (80,0x65d0e2835019e09103881bc09c02f), (109,0x3ab1c0caa812c09401c40de03c01c00c005a029)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x970039c115c00e703670039c038c00e70c610039c07bc00e709c90039c07ac00e700730076c0a5c01db098f0076c219401db00ed0097c034c025f0ae90097c0b44025f07ab0097c37f405a500738253801ce0bca0073821b801ce0c320073807b801ce166a0073811a801ce119200738083801ce00c60073802c801ce086a00738497801ce08460073811b801ce18aa007384e9801ce0b7600738199801ce066e00738039804be0a66012f83d5804be0fd2012f8218804be186a042e8071c1cb401c704010071c048c01c70bf50071c1f9c01c703cb0071c047401c701310071c07b401c704e30071c07d411e5009785dc8025e094e009782f28025e086e0097821a8025e035a009780918025e083a009782d88025e012e00e3862a816ea00ff0435003fc06b400ff092f003fc1fb400ff0601003fc380400ff0457003f400be046e002f821a800be0246002f80d6800be0a5a002f8497800be005e00e3845a8038e01be00e383ec8038e185600e386cb8038e023600e3840d8038e0b0600e383f5813f201bf0237006fc10d401bf0123006fc06b401bf052d006fc1ef401bf04b1006fc274401bf039d05fd402ce00b200b3802d802ce013200b38209802ce03ea00b380fb8138a005f02370017c10d4005f01230017c06b4005f052d0017c2cd4005f02350017c2324005f092f0017c1be4005f04a70017c244c005f05e50017c10dc005f0bb70017c160c005f0a1104a640066000e0019821a80066125e0019809180066166a001986f4800661af60019811a8006618ca00198210800660b6a001986a280066083a001982d88006606ce001981ff800660832001980318006600ce001983968006606c6001980178006601960019800c802ce19a200b3845a802ce00fa00b38200802ce035600b2800cc1db40033041d000cc10640033072d000cc3194003303ff000cc018c00330367000cc16c400330007000cc10d400330123000cc2cd400330d7b000cc087c003301ad000cc006401bf08b5006fc02cc01bf0401003e4032e084200cb820e8032e083200cb82d88032e1a8a00cb823c8032e0e4a00cb820b8032e0b6a00cb81b38032e18ca00cb838b8032e0d9e00cb82dd8032e001a00cb80048032e0e2a00cb859c8032e0f8e04948059c08dc0167052d0059c2cd401670c650059c1f6401670bf50059c2f4c14e9001986328006607fe001980318006608f20019839280066082e001983968006600b6001981b380066046a001983938006619aa001982f4800660bce001983e3800661996001981998006619a600198209800661b4a0019800c8174200fb0621003ec1db400fb0a37003ec2d6c00fb0ae5003ec11c400fb05e9003ec179c00fb0e05003ec24ec0881002f8210800be083a002f820c800be0e5a002f81b1800be18ca002f86f4800be1a8a002f81ff800be020e002f807b800be00c6002f82d8800be0b6a002f8003800be086a002f8091800be166a002f86bd800be046e002f811a800be1192002f8055800be005e007d80d6801f600fa00b38296802ce0fb200b38253802ce0c3200b384f0802ce1b1e00b384b4802ce122200b382f2802ce13a600b385db802ce086e00b38218802ce00e600b3851582a12005f0de90017c001c005f0b350017c1084005f041d0017c1064005f072d0017c0d8c005f00ab0017c3194005f0d450017c0ffc005f00f70017c08d4005f08c90017c16c4005f00630017c11e4005f07250017c105c005f00bd0017c019c005f00650017c017c005f05b50017c0d9c005f04350017c24bc005f01230017c35ec005f02370017c3344005f03cb0017c2fb4005f011d0017c0534005f05b90017c2c2c005f07790017c2f4c005f01350017c2fcc005f092d0017c2fd4005f00970017c04ac005f01e90017c1354005f05cb0017c30bc005f02110017c1394005f0a770017c086c005f053b0017c05ac005f002f0059c2efc18b5007d86f4801f6000e007d859a801f60842007d820e801f60832007d8396801f606c6007d8055801f618ca007d86a2801f607fe007d821a801f60246007d86bd801f6046e007d80d6801f60a5a007d83ec801f61b1e007d83de801f612d2007d8097801f600fa00b381fd802ce116a00b38258802ce073a0bfa803ec10d400fb01ad003ec37a400fb0007003ec2cd400fb0421003ec107400fb0419003ec1cb400fb0363003ec02ac00fb0c65003ec351400fb03ff003ec24bc00fb0123003ec35ec00fb007d0059c1004016700970040402ae084200ab82d8802ae1a8a00ab8632802ae07fe00ab8031802ae08f200ab807b802ae00ce00ab82da802ae06ce00ab820e802ae086a00ab811a802ae0e2e00ab8367802ae0b7600ab836c802ae001a00ab8004802ae157a00ab82ca802ae0e2a00ab83b0802ae167200ab829d802ae07120468804bc08dc012f052d004bc2cd4012f07d9004bc2fd4012f0bd306c740206046e0081809180206035a0081829680206125e0081861480206073a008185ff802060366008180c8802061776008183dd8226a00ff0237003fc10d400ff0123003fc14b400ff041d003fc106400ff072d003fc0d8c00ff0c65003fc0ffc00ff0b35003fc08d400ff062b003fc221400ff0087003fc020c00ff05bb003fc285400ff07d9003fc2fd400ff0bd306c7401f6046e007d86bd801f6000e007d821a801f60246007d8296801f60842007d820e801f60832007d82d8801f61bd2007d86a2801f618ca007d81ff801f600c6007d823c801f60e4a007d820b801f60e5a007d81b1801f601ee007d802f801f600b2007d859a801f6046a007d81e8801f6146e007d803e801fe0886007f82d7801fe161e007f859b801fe0b72007f83e3801fe0fb2007f835d81c5a00fb0237003ec35ec00fb0007003ec10d400fb0123003ec14b400fb0421003ec107400fb0419003ec1cb400fb0363003ec37a400fb0d45003ec2cd400fb0235003ec319400fb062b003ec221400fb0087003ec020c00fb05bb003ec285400fb07d9003ec2fdc0f79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f8296800be005e00738105801ce0802007381fd801ce0102007385dc801ce00fe00738253801ce0bca0073821b801ce00e6009781b28025e08320097804b803b608ba00ed822b803b618aa00ed81b3803b608b600ed85fa803b6079600ed808e803b6073a00ed8619803b61576042e8039c319400e703ff0039c03dc00e70d7b0039c001c00e700190039c00bc00e704010039c2cd400e70de90039c082c00e704350039c0fec00e700810039c2ee400e7007f0039c186400e704a70039c179400e704370039c1bb400e702370039c048c00e701ad0039c14b400e709410039c08d400e708c90039c041c00e700fd0039c018400e700590039c24bc00e707ed0039c1cb400e703630039c278400e7) (ReplayFast.packedGroup 2 0xe700f70039c02f400e702370039c08d400e706f90039c2b7400e7060b0039c02a400e706290039c379400e7053b0039c1a2400e700770039c16fc0875002f8632800be07fe002f807b800be0032002f8003800be086a002f8497800be0246002f859a800be1bd2002f86bd800be0fda002f8211800be083e002f811b800be035a))))
def a5 : List (Nat × Nat) := [(12,0x32e07141e00d406002b813009104001b8082030), (23,0x38a0f007083501800ae04c0244100071037010407c030), (57,0x32e87142820e00660320100071037013c060020), (62,0x6340e284b81e00cc06402b80e006e02780f8076030), (64,0x7141c20d406783301920a004f8270130091), (85,0x65c0e283001740ae05602000e206e0278104070030), (89,0xa0837814009f04701140780380100074032005), (101,0x65c09d04b81740ae05602000dc04f0228104070030), (111,0xe283c01c20c806002b81500a004f8270130091), (113,0x174038a11806f033c1920ad050027c13a0980488210070020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4310046c0194011b00670046c2444011b05c50046c23f4011b06b70046c1afc1141002f8014800be086a002f8003800be166a002f800c800be011a002f8048800be125e002f8091800be1bd2002f86bd800be046e002f8632800be0842002f82da800be1a8a002f820e800be0b62002f81b3800be07fe002f820c800be01ce002f8074800be017a002f8396800be115a002f80178023e1872008f86688023e1186008f85938023e116a008f810b8023e0162008f840a8023e00fe008f82008023e09aa008f80d58023e01c6008f85a88023e1882008f82838023e1392008f80c18226200ff0b5b033b400be000e002f859a800be0032002f8210800be0b62002f8073800be01d2002f8456800be083a002f820c800be0e5a002f8632800be1bd2002f86a2800be07fe002f8033800be00c2002f8014800be1b46002f82da800be06ce002f821a800be011e002f804a800be0452002f8497800be0246002f86bd800be046e002f80d6800be0a5a002f86eb800be1222002f85db800be0b66002f840a800be10f6002f8017801fe0802007f81fd801fe0102007f8071801fe1bfa007f8367801fe0b76007f83c2801fe0cb2007f83b0801fe0cda007f8081801fe1276007f8386801fe088204a88017c10d4005f0d7b0017c08dc005f01230017c06b4005f052d0017c2444005f041d0017c1064005f072d0017c16cc005f08ad0017c375c005f0bb70017c2054005f087b0017c0194005f05b10017c2cb4005f00630017c1e04005f07250017c105c005f03630017c0d9c005f092f0017c37a4005f02350017c3194005f002f003fc22d400ff07f7003fc1c9c00ff0659003fc02cc00ff0d19003fc21cc173d002f811b800be086a002f80d6800be0a5a002f83b6800be0856002f8310800be07a2002f851b800be16b6002f8572800be07d2002f8550800be159a002f86d4800be1b56002f8229800be030a04148014c10d4005300070014c2cd4005300190014c0234005300910014c24bc005301230014c37a400530d7b0014c1fb4005304230014c08d400530c650014c0394005300d90014c0374005300e10014c1174005305b10014c1064005304210014c115c0053072d0014c1094005303670014c0d8c005304270014c014c005300610014c0194005300bd0014c03dc005308c90014c1a540053061f0014c1b8c00530aad0014c2444005305c50014c23f4005300290017c01fc005f08a70017c22d4005f08c30017c346c005f07030017c1be4005f04430017c02c4005f00ad0017c1954005f07690017c256c005f00830017c0214005f00e30017c192c005f029b0017c167410c90029800c800a6000e0029859a800a601ca002983f6800a608460029821a800a60b6200298210800a6084a00298213800a6046a00298632800a608ba0029820c800a60e5a002981b1800a61bd20029822b800a606ce00298029800a601ee00298464800a60d2a002986bd800a601ba0029806c800a60c3e00298371800a61222002982e2800a604520029811b800a60e9e002984f8800a613160029836e800a60bf600298082800a6012e002986fe800a6176e00298105800a6085e0029821b800a61bda00298300800a60c260029843d8169a00330007000cc10d40033092f000cc048c00330b35000cc37a400330d7b000cc1fb400330237000cc08d4003300190014c00a4005f02090017c204c005f0aad0017c2514005f04e50017c05fc005f0b1f0017c1b8c005f052d0017c04ac005f06210017c06b4005f092d0017c04d41a910029800c800a6084a00298213800a608e200298003800a6166a002986f4800a60fda00298211800a6083e0029820d800a618ca002981ff800a600c60029805e800a6005e002983b6800a60c42002982f3800a60dd200298379800a6127600298220800a6005200ed86a1803b604b600ed812a803b60faa0cda8014c0064005304250014c109c005304710014c00bc0053076d0014c179c0053093b0014c1104005305f70014c08dc005306210014c1d3c005304350014c1b8c005309f10014c1bcc005306dd0014c1ba4005308a50014c17a400530c650014c0ffc005301070014c019c005300630014c0184005300070014c24bc005301230014c2cd400530de90014c35ec005307ed0014c108c0053041f0014c025c005303fb0014c0204005300e30014c3184005301ef0014c2724005301eb0014c060c005300290076c1f4c01db07c70076c105c01db07250076c106401db045b0076c107401db0a1b0076c115c01db01fd0076c21c401db0a9d0076c307401db038d0076c24b401db0c1f0076c065c087900298213800a60eda002982f3800a6127600298220800a608e2002982fa800a6092a00298014803b6059200ed814c803b610ca00ed848d803b61bfa00ed8330803b60bb606ae8014c1aec00530cdb0014c14d40053002901514025e046e009783a78025e086a009783718025e13e2009784978025e02460097837c8025e116a0097806f8025e0fb2009786158025e1b2e0097808d8025e1036009782c18025e0fd604fc8017c3194005f03ff0017c03dc005f00bd0017c0064005f04250017c001c005f04350017c24bc005f01230017c2cd4005f0de90017c35ec005f02370017c08d4005f002f004bc01fc012f08b5004bc01cc012f0401004bc1354012f01ab004bc2d44012f0941004bc038c012f0c41004bc141c012f0117004bc025c01db04430076c182c01db00a90076c379401db053b0076c085c01db022303fe4025e18ca009781ff8025e01ee0097805e8025e0c56009782458025e0906009780418025e044600968071c06ac01c704d50071c100401c700650071c016401c701230071c1fb401c704230071c107c01c70c650071c1f6401c70bf50071c2bc401c701310071c2f4c01c700e30076c138c01db01f5060c4025e0356009786208025e0a0e009783ab8025e022e009783848025e042e07fc803fc001c00ff0435003fc048c00ff0b35003fc37a400ff0cd1003fc329c19c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4190017c0394005f072d0017c0d8c005f0a590017c018c005f00670017c032c005f08ff0017c053c005f07830017c363c005f0b090017c1f3c005f03b70017c0564005f09a10017c24dc005f06b90017c2c74005f05150017c00a4005f04910017c29c4005f07d10017c0464005f012904cb400a60f06002983e7800a6152e0029845a800a6024200298333800a615de08b8800cc001c00330b35000cc37a400330d7b000cc1fb400330423000cc319400330435000cc048c0033092f000cc0064005300290017c1884005f002f0046c1094011b0c7b0046c1b8c011b06f30046c109c011b02c90046c195c011b02550046c2ab4011b04710046c238c011b03670046c17b4011b03630046c0ffc011b) (ReplayFast.packedGroup 2 0x236046e008d863280236163a008d83ee80236077a008d8251802360792008d85c780236171a008d80a8819f2005f00070017c2cd4005f02350017c08dc005f00190017c08e4005f0a6f0017c37a4005f0d7b0017c3194005f04210017c3514005f041d0017c16c4005f))))
def a6 : List (Nat × Nat) := [(12,0x38a0f006a030015c0980488200082030), (20,0x1fa0d406403141820be05d02b815a0a004f8260122041), (23,0x197038a0f006a02b813009104001c4082030), (63,0xe283c01980c803801a80cc048), (70,0x7141f20f007083501820a004f8244082030), (113,0x38a14106f033c1920ba05702b414009f04e8260122041)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb350038c037400e300d90038c039400e304250038c109c00e302370038c08d400e30ba90038c166c00e30b090038c24dc00e306950038c01ac059d004b83f68012e1bd2004b803d8012e1a8e004b820c8012e0e5a004b800c8012e159e004b84098012e005e004b82128012e084e004b82388012e000e004b859a8012e18ca004b8025801c609aa007181fd801c61612007184d0801c6126e00718218801c60bca00718454801c6094e0071822a801c60de200718221801c61a360071807c801c609160071829d801c60f46007183c88295a009707ed0025c37a40097007b0025c351c009704190025c1cb4009700190025c2b3c009708130025c00bc009704250025c109c009704710025c001c00970b350025c08d400970c650025c012c00e300710043c2c24010f09370043c10c4010f05e50043c129c010f04550043c10a4010f06f10043c346c010f043b0043c03e4169900718409801c6098e0071859a801c60fda0071811b801c6046a00718632801c60b36007180bf801c6163e00718371801c615ba0071849b801c612d600718253801c60c16007182f2801c60c52007186ee810da009707ed0025c37a40097007b0025c351c009704190025c1cb4009700190025c204c009703b70025c012c00e30acf0038c082400e3002f0038c001c00e30b350038c08d400e302370038c08e400e30a6f0038c35ec00e30c650038c087c00e3093f0038c023400e30de70038c078c00e3063b0038c01c4010f0b7d0043c2c24010f05bb0043c03c4010f00f30043c129c010f09e10043c0e64010f039b0043c166c010f03a50043c0e7c010f017f0043c1794010f0ad90043c10dc010f094b0043c29cc010f06cb0043c2a3c010f05b90043c10ec010f0b210043c0314010f05bf0043c1544010f04c90043c00ac0c350071820c801c60e5a007181db801c6166a007186bd801c6046e0071811a801c6127e00718046801c61bce007180388021e03c60087831d8021e1612008782538021e0c32008782dd8021e0b36008780bf8021e18ae008784838021e091602ea803dc00bc00f70425003dc109c00f70007003dc2cd400f70235003dc08dc00f70019003dc08e400f70a6f003dc37a400f707ed003dc108c00f70c65003dc01ec010f02290043c0394010f009b0043c0364010f00dd0043c0384010f045d0043c16c4010f04190043c115c010f072d0043c0d8c010f0a590043c02f4010f00f70043c2324010f08b30043c17ec010f061f0043c24dc010f015f0043c1d3c010f06e30043c2c24010f0ad50043c1f2c010f0b0d0043c37ac010f0ccf04b2401ee005e007b8003801ee166a007b811a801ee046e007b800c801ee0472007b8537801ee1af6007b83f6801ee0846007b820f801ee18ca007b803d8021e09aa008781fd8021e0f9e00878043803b600ae00ed852c803b606aa00ed81b2803b606c200ed8578803b60e5a00ed80a8803b60ac600ed852d803b60d6a00ed8248803b6042200ed80c6803b603de00ed84f7803b60e3202628043c1354010f07cf0043c35ec010f008f0043c2cd4010f02350043c3194010f00bd0043c03dc010f01070043c021c01db0ae70076c03b4020701750081c05bc020701730081c27140207021d0081c2cfc0207009f0081c129c0207060b0081c1794020700a90081c27fc086d00ed8083803b601ee00ed805e803b6080200ed811b803b6046a00ed8632803b60d6a00ed84d5803b6042200ed80c6803b613de00ed804f803b6094e00ed8305803b60bca00ed8354803b60c5200ed84ff810da013f0107004fc03dc013f0425004fc109c013f0471004fc3534013f0df3022a4021e01ee0087805e8021e0fda008782118021e083e0087820d8021e046a008786328021e0106008782538021e0c16008782f28021e0152008783548021e1bca008783148021e0a720087829d8021e07f2008781138021e04460087810d8021e13fa008785538021e0fe2008780588196a0107020b0041c1094010704270041c1fb4010704230041c107c010702350041c3194010706f10041c1804010705390041c14ec0107048b0041c089c010700870041c020c013f0223004fc27f4013f0a15004fc245414b5007b86bd801ee000e007b800c801ee005e007b8047801ee084a007b8213801ee166a007b811a801ee046e007b811c801ee14de007b86f4801ee0fda007b8211801ee083e007b820d801ee18ca007b803d8027e00ae009f852c8027e06be009f81b28027e15e2009f83968027e02a2009f820c8027e1b26009f820e8027e08ba009f822f8027e0f9e009f822b8027e1612009f810e8027e126e009f80768027e041e009f83e18027e0a5e009f81088027e0342009f85538027e0662009f82f28027e167a009f85588027e094e009f83748027e0dba009f83798027e0c02009f835d8027e0e92009f804f8293201db00070076c2cd401db02350076c08dc01db00190076c08e401db0dc50076c37340941007b86bd801ee000e007b800c801ee005e007b8047801ee166a007b811a801ee046e007b811c801ee0fda007b8211801ee083e007b820d801ee18ca007b802c801ee017a007b807b801ee00e6007b8107801ee0b36007b845a801ee0da6007b803d803b6094e00ed8305803b60bca00ed8054803b60d5200ed86f2803b60a7600ed8314803b6042e00ed8111803b613de00ed86e4803b6086e00ed83f8803b602be00ed8058803b6126e0b02803dc083c00f70425003dc109c00f70d7b003dc1fb400f70423003dc107c00f70237003dc08d400f706f1003dc180400f70539003dc14ec00f7090b003dc242400f70227003dc01dc00f7007b0076c025c01db0a5b0076c116401db0b430076c054401db0aa70076c06840f85009783968025e0af207268047c2cd4011f02350047c08dc011f02390047c29bc011f0c650047c087c011f093f0047c2df4011f04a70047c1794011f008d0047c10dc011f03650047c015c011f00f70047c2324011f0c570047c2c34011f04030047c10041225) (ReplayFast.packedGroup 3 0x7180d7801c6045600718563801fa00970c650025c37a400970d450025c001c00970b350025c08d4009702370025c0064009702390025c29bc009704210025c1074009704190025c1cb400970a590025c019c009700630025c0d8c00970d7b0025c032c009708ff0025c053c009703c50025c1e0c00970a750025c1f3c00970b090025c0edc009701590025c2684009709370025c05dc00970b1d0025c1454009700290025c124400970a710025c1f44009701190025c04a4132d002f800c800be000e002f859a800be1bd2002f80178012e084a004b82138012e00f6004b84098012e159e004b8025801c601ca007180388021e09aa008781fd8021e16120087849b8021e0d2a0087825680b4a00e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7186bd801c618ca00718038801ee198a007b803d8021e0f9e008782728021e09c2008785958021e03ee008784d98021e069200878428828fa00f70237003dc08d400f7059b003dc172c00f7017f003dc28e400f706a7056a401c6115a007180af801c6126e007186bd801c6046a00718632801c6011a007180f1801c615a60071840a801c609d2) (ReplayFast.packedGroup 1 0x1c6166a00718073801c601d200718456801c614d6007180af801c6126e00718075801c6045200718396801c60eda))))
def a7 : List (Nat × Nat) := [(23,0x38a0f006a02b813009104001c4082030), (37,0x197038a0f006a02b813009104001b8082030), (56,0x2e807142f016008e04601fe0f006a032018209f04c0244100070037810406002f), (65,0x358197438a170078032418209c04c02000e206e027810407c030), (71,0x197438a0f007083501820a004f8244100071037010407c030), (75,0x174023009c04c0160082008), (79,0xd6065d0e285041fc0f807002000e206e02780f8060020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc650006c16d4001b03670006c1084001b041d0006c1064001b072d0006c0d8c001b00550006c0194001b00630006c0174001b00590006c016c001b05b10006c1e6c001b04350006c001c001b0a130006c2e54001b0d7b0006c08d4001b07290006c37d4001b000f0006c1bfc001b06490006c1764001b07810006c1c34001b07250006c17d4001b08e50006c105c001b06610006c1f1c001b09390006c003400330455000cc289c00330903000cc2eac003307af000cc210c003305d5000cc004400330a51000cc125400330217000cc0cdc0a65000d811980036035a000d82908003618a2000d810d81e6200130de90004c351400130c650004c16d4001303670004c10840013041d0004c10640013072d0004c0d8c001300550004c019c001300630004c0184001305b10004c10d4001300070004c284c001302330004c35ec001301f10004c0444001300e50004c0064001301230004c24bc0013002f0004c06ac001300430004c335c001300e30004c1b3c001305bb0004c1c5c00130c410004c1c540013000d0004c002400af01ef002bc200c0aa5004380d58010e07f6004384978010e12a200808017c0064005f00070017c0434005f01090017c0444005f0de90017c3514005f0c650017c16d4005f03670017c1084005f041d0017c1064005f072d0017c0d8c005f00550017c018c005f005b0017c16c4005f0a130017c08cc005f0d7b0017c07c4005f002f0021c335c0087060b0021c22d400870ae50021c2f8c00870a370021c2a94008704710021c202c008706bb0021c11540087093b0402400be086a002f8497800be0246002f8396800be035a002f83b7800be0a42002f810d800be1362002f85db800be09fa002f81f0800be09c6002f80fb800be0cca002f8393800be116a002f85bf82e0a00330421000cc16c400330007000cc284c003300e5000cc044400330de9000cc351400330c65000cc16d400330367000cc107400330419000cc1cb400330363000cc015400330065000cc018c0033005d000cc016400330435000cc08cc00330d7b000cc08dc00330235000cc1ca400330cb9000cc37d40033000f000cc1c5c003303cb000cc04740033027d000cc32dc003301ad000cc24f40033095105fc4001e1bd2000786bd8001e046e0007811a8001e18ca0007800380066166a0019800c800be02f2002f80bd800be0e72002f8025800be005e004380498010e139e0043851c8010e00ae004383608010e145a004382538010e0c32004383108010e09a6004382f28010e08fa004386ed8010e086e004380398010e095e0043843f8010e0e6e004380218094200af0235002bc08dc00af0019002bc05ec00af0007002bc2cd400af0179002bc00bc00af09cf002bc28e400af0093002bc35ec00af0de9002bc012c00af06fd002bc084c00af0c65002bc108400af05b5002bc351400af041d002bc16c400af0419002bc2aa400af072d002bc296400af00bd002bc03dc00af0d75002bc353c00af05e5002bc1db400af0437002bc039400af0b5f002bc243414ad002f86bd800be1bd2002f800c800be0096002f8003800be0e72002f811a800be046e002f80bd800be02f2002f859a800be0fda002f8632800be005e005783608015e145a005782538015e0c32005783108015e08fa005780398015e07fe005780298015e1a8e005781b18015e0832072c8025c08dc009703d90025c0f74009702350025c05ec009701790025c1fb4009708b10025c208c16dd002f821a800be000e002f800c800be15c2002f83e7800be0e72002f811b800be07b2002f81ee800be046a002f80bd800be02f2002f859a800be1bd2002f86bd800be18ca002f8210800be1a8a002f820e800be0b62002f81ff800be19a2002f820c800be00c6002f8033800be017a002f8411800be0e5a002f861b800be0d9e002f81b1800be0b2a002f8065800be0716002f8048800be01ca002f8073800be0ace007e800cc001c00330b35000cc1fb400330423000cc08dc00330235000cc0064005f02390017c29bc005f002f0025c1db4009706210025c012c00af0425002bc1d3c00af06e3002bc1b7400af06f3002bc109c00af07cf002bc11c400af08e3002bc179c00af093b002bc01c400af0455002bc1b7c00af05d7002bc015c00f70229003dc31ec00f70db3003dc1cfc00f7045d003dc095400f70937003dc057c00f707cb003dc2b5400f70419003dc2cac00f70893016b4015e1bd2005780038015e0032005780178015e0c42005780258015e0dc6005783a78015e114a005782168015e010e0057859a8015e084a005782138015e0dba005783b68015e08e2005780388015e08aa005782eb8015e0dbe005782f38015e1276005782208015e0f9e005783798015e0dd2005782148015e046a0057811b8015e0472005785378015e1af6005783f68015e08460057820f8015e0836005786328015e00f60057821d8015e01360057802b802ee0e6e00bb8578802ee102a00bb82b1802ee0f6207dc804dc1db401370425004dc109c013705e7004dc24ec01370441004dc11c401370621004dc1bcc013706e9004dc018c013700bd004dc342c0137025b004dc0954013707d5066d4021e1026008785678021e16120087849b8198200f70235003dc08dc00f70239003dc29bc00f707ed003dc108c00f7041f003dc106c00f70c65003dc2d4c00f70b27003dc205400f7025b003dc095400f707d5003dc1f7400f703bd003dc336c00f700bb05de401c6043e0b7c8025c00bc009700070025c2cd4009702350025c08dc009700190025c08e400970a6f0025c37a400970d7b0025c3194009704210025c35140097041d0025c16c4009704190025c1cb400970a590025c016c009700590025c02f4009700fd0025c012c00e302290038c36cc00e300eb0038c039c00e300e90038c24dc00e3015f0038c22b400e30a6b0038c01c400f70401003dc135400f70ad5003dc1f3c00f70b0d003dc138400f70b2b003dc331400f701f7003dc0d2410a1) (ReplayFast.packedGroup 3 0x1ab003dc1b3c00f705bb003dc310400f70b51003dc271400f70595003dc07bc00f70127003dc272400f70507003dc07f400f70553003dc2a7400f70183003dc307400f704df003dc07ec00f7034f003dc089c00f7092d003dc307c00f70137003dc19a400f703e3003dc21341419005783b68015e0b62005785728015e16b60057803e8015e08e2005782f38015e01ce005780748015e127600578220812a2005f04210017c16c4005f0d450017c336419ad0019821a80066125e00198091800660e5a00198119800661af60019863280066035a00198290800660086001986c48006604360019806f800660e4e00198615800660692001980f781d2a001b00090006c1db4001b0de90006c3514001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70004c284c001302330004c37a400130d7b0004c08dc001301f10004c3194001304210004c16d400130d450004c1074001305b10004c0d9c001304190004c1cb4001303630004c01540013005b0004c0184001300630004c0024001b000d000cc048c0033092f000cc0064005f002f003dc22d400f70057003dc038c00f70401003dc135400f7) (ReplayFast.packedGroup 0 0x4c10d40013))))
def a8 : List (Nat × Nat) := [(3,0xe283c015c0980488200082030), (4,0xcb81c507803501800ae04c0244082030), (33,0x38a100070835019e0c9050027c130091), (37,0x7141aa0ba050024408203d), (43,0x31a071425c0f0066032015c07002780f8076030), (56,0x1ac0cba0e1060827c122041)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b8007801ee006a007b8107801ee00c6007b8393801ee078e007b803d801f60fba007d81f9801f61062007d8337801f60982007d8367801f60e2e007d80fb801f6045e007d80208101a00f7010d003dc044400f70a13003dc319400f70903003dc2f2400f70b49003dc0bdc00f70471003dc11bc00f70cef003dc029c00f7009d05c94018e1426006382108018e0b62006380078018e0c16006382da8018e009a006386648018e0046006380198018e198e006380a781c5a006b0237001ac2b94006b03d1001ac11c4006b0dcd048140096000e002580868009602120025821080096083a0025820c800960e5a002582d880096001200258509800961af60025811b80096004a00358200800d609aa003586d8800d6036200358031800d6129e00358279800d6103a00358393800d6161a00358140800d6001e00348031c001c00c7010d0031c042400c700090031c013400c70b950031c374c00c703c90195400d6009a00358509800d6046600358348800d6103a0035810b800d6177600358525800d610ee0035810c800d60bea070c8012c1084004b041d0012c1064004b072d0012c0024004b00070012c37a4004b0d7b0012c08dc004b0025001ac24fc006b00350031c100c00c7059b0586400d6021a00358046800d6086e003582f2800d6094e0035849f800d60842003582d8800d6142600358072800d602120035820e800d6083200358026800d604660035811b800d6046a00358632800d6152e00358572800d6093a0035851b800d60d9e003582dd800d608e2003584ee800d6079200358530800d60bea0035835d800d60e4e003586e7800d60e2e003581a4800d602be00358018800d6006a0063801b8018e146a006385ac8018e051a0063841a80baa004b04210012c1074004b04190012c1cb4004b05b10012c37a4004b05b50012c1e6c004b00070012c284c004b02350012c08dc004b00090012c08e4004b004d0012c08cc004b0d7b0012c1ca4004b000f0012c009400c70ab50031c06bc00c7089d0031c126c00c70daf0031c1c9c00c7021b0031c292c00c708610031c17d408dd0025800380096142600258210800960b620025820e8009608320025839480096001e002586bd800961bd200258072800960012002580e480096021200258088800960e5a002582da8009600a20025802780096009a0025811980096046e0025811a8009618ca0025854b8009615ca00258367800960e2e0025823880096006200258019800960082002582fa80096148a00258324800960bb2002583b0800961496002586e780096079200258531800960e4e002583cc800960ebe0025865f8009608ca047a8004c001c00130a130004c08cc00130de90004c35ec001302370004c08d400130c650004c10d4001300090012c1bf4004b0ae10012c05e4004b017b0012c0f5c004b03db0012c012c004b070b0012c11c4004b0a090012c240c004b07350012c1b94004b06990012c0154004b00630012c3054004b01110012c1884004b06c10012c1084004b005702da40026086a0009800380026172a00098119800261bd2000986bd80026046e0009800480096084a002582138009608e2002582fa8009600f600258310800960cc2002583a7800960dc60025849c80096126a002583e48009613e20025803e800961206002585d58009607e60025804380096004a00d981fd8036619ce00d9862080366017600d985a880366104a00d982838036610f2092c805dc1f2401770c25005dc136c017703ab00d34009600f60025821a80096000e002585ca8009600120025821280096084e00258238800960bea00258330800960c4200258371800961af6002586f480096010e00258488800960c5e002583a780096046e0025803e800961756002584818009612f6002581048009614260025836e800960eda0025822a800960bae0025836f800960bce0025849d800960882002581978009613e2002583e480096126a0025849c80096114a002582148009611c600258119800960fda002582118009618ca0025837c8009608760025845a800961a760025802a8009600ca0025803380096017a0025804d8009608320025820e8009608ba0025822f8009608ae002583aa800960c1e00258012802ee185600bb8465811320137072d004dc1c9c01370ba7046b4021e086a008783a78021e084a008782138021e08e20087811b8021e1af6008782fa8021e0dc60087803e8021e1756008784818021e12f6008781f98021e13e2008783e48021e126a0087849c8021e04660087865a8021e0a46008780aa8021e0eba008781dd8021e0baa008780e88021e0c4e0087827d8021e1762008784958021e19ca008781ef8021e117e008782838021e034e008780cd8149200fb0dfd05fe401ee0012007b8212801ee084e007b8238801ee086a007b8003801ee0466007b86f4801ee1af6007b811b801ee03e2007b8088801ee005e007b8305801ee1412007b8481801ee1756007b83a7801ee0dc6007b849c801ee07e6007b849a801ee0f92007b803d801f6155a007d803e8021e116a008785a88021e104a0087837c8021e125a008786738021e10f20506803ec335c19c5007b811b801ee086a007b8088801ee1af6007b8017801ee0c16007b83a7801ee0dc6007b84f8801ee0f92007b8212801ee084e007b8238801ee1412007b849a801ee1756007b8481801ee12f6007b81f9801ee1272007b8119801ee196a007b8291801ee02aa007b83ae801ee0776007b82ea801ee0a4e007b80e8801ee09f6007b85d8801ee1256007b8672801ee07be007b845f801ee034e007b8283801ee0336007b80ce81e5a005f010d0017c0424005f04250017c109c005f04710017c17d4005f02330017c08dc005f01ad0017c24f4005f05210017c0064005f05e50017c129c005f074f0017c1b8c005f000d0017c25f417f90019821b800661422042e8006c1094001b04270006c11c4001b05f50006c08dc001b06f90006c1d3c001b06e30006c06f417f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7b86f4801ee0b6a007b8027801ee009a007b85ca801ee0466007b811b801ee046a007b8632801ee00f6007d80fc801f600fa00d9810780366080600d982cd80366116a00d982b68036601b200df81de8037e167e00df85018037e07e600df85848037e141e00df82608037e12a600df82d98037e141200df817d8037e0e5600df851e8037e045e00df81da8037e06a200df82388037e00d600df80368037e03f600df835d8037e112e00df852b8037e004e00df85e18037e0082003c806cc108401b3041d006cc106401b30007006cc044401b30109006cc009401b3007b006cc01f401b3059b006cc07e401b30009006cc021c01b303c9006cc043401b305b1006cc37a401b305b5006cc013401b30a13006cc2e5401b30233006cc35ec01b30237006cc08d401b30bcb006cc2d2401b302f7006cc25bc01b3015f006cc01b401b30b09006cc28d401b30029006cc1aec1121008786328021e0fba0918803ec07e400fb0007003ec284c00fb0235003ec08dc00fb0009003ec08e400fb0b95003ec35ec00fb0ae5003ec2a8c00fb049f003ec00d400fb0471003ec25bc00fb015f003ec0f2400fb017f003ec364c00fb01730524401ee004a007b8210801ee0b62007b8003801ee1426007b8072801ee0212007b8088801ee083a007b820c801ee0e5a007b86f4801ee0b6a007b83cd801ee0012007b8027801ee046a007b811b801ee0472007b8026801ee0466007b86bd801ee18ca007b8394801ee1bc6) (ReplayFast.packedGroup 1 0x1ee0012007b8003801ee004a007b8043801ee0792007b8210801ee0b62007b8509801ee01ca007b8084801ee0222007b820e801ee0832))))
def a9 : List (Nat × Nat) := [(4,0xe283c01800ae04c0244082030), (6,0x358197438a0f007083741a80cf0640280102041), (12,0x1dac1c20de06802800f8078), (18,0x197038a0f0070835015c09804881c4082030), (23,0x197438a0f0070835019e0a004882040e2041), (26,0xe283c01c00d406603201820980420204082030), (49,0xcb81c507803801820ba057024410207c0370180098041018007c03a019), (61,0x197038a0f006a032015c09804881c4082030), (67,0x7e03c01c00c104081c4082030), (77,0x3811ac0d0e5d00e285802000ff07e83e41c80d404e02600c205e02a0140092020), (93,0x7703781a80d006783301920c5056028013e09c04c024411a084)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb09000ec00a4003b0063000ec23e4003b05b3000ec16ec003b09b7000ec07dc003b004105994003e0062000f80128003e0c42000f82108003e083a000f820c8003e0e5a000f82d88003e1bd2000f82da8003e0f36000f80038003e0012000f80278003e1426000f811a8003e046e000f811c8003e009a000f85ca8003e0466000f86bd8003e18ca000f83948003e1bc6000f80108003e006a000f82008003e006e000f81e48003e0066000f81de8003e07e6000f82938003e001e001d839380076007e001d8518800760376001d849680076038a001d8504800761b46001d800e80c3a001f03c90007c1db4001f079b0007c284c001f0a270007c003c004706210011c013400470b950011c08cc004702370011c319400470cc90011c218400470023003ec086c00fb0cbf003ec300400fb04d9003ec0c3c00fb01d30496400ce080200338105800ce08420033820e800ce083200338394800ce0b62003382da800ce009e00338026800ce142600338632800ce120600338238800ce0b92003382ff800ce0b8600338031800ce003a0033801f800ce0e4e00338664800ce00460cbe800ec1084003b05b1000ec003c003b05b5000ec1c5c003b09c7000ec00cc003b001d003ec19240e19006385098018e198a00638502818d2007f014f001fc0474007f0a71001fc29b4007f03b3001fc1e7c007f03ad03b8400860eda002180038008614260021821080086083a0021820c800860e5200218513800860b6200218007800860c4200218396800861bd2002182da8008600120021802780086009a00218119800861af60021811b80086041e0021820180086006e002181e48008600c60021839380086002e002186648008610c200218010800fe0066003f801f801f60436007d803e8027609b2009d81f980276045e009d8292802760d9e0406803ec108400fb041d003ec106400fb0727003ec001c00fb0a13003ec16c400fb0729003ec003c00fb072d003ec37a400fb05b5003ec002400fb004d003ec2e5400fb0233003ec35ec00fb0c65003ec2f2c00fb0903003ec11c400fb05ff003ec1e8400fb03b7003ec056c00fb0a35003ec1a6c00fb0717003ec16e400fb081f06624018e0792006381188018e0842006382d88018e0b6a006386328018e023e006380df8018e0cde006384188018e096e006380fb8018e0d9e006382608018e1b4e006381178018e007e0406801bc3194006f07dd0031400c6004a00318210800c6083a0031820c800c6001200318003800c61af600318018800de0e520037849f800de011a0037803d800de11c600378505800de103a00378210800de083a00378003800de0466003786bd800de00120037820c800de006200378394800de011a00378012800de00f600378471800de1416003781e4800de172a00378218800de02be0037851a800de0b720037821b800de127e00378396800de1bd2003782da800de009e00378026800de14260037811b800de005200378367800de0b760037801b801f6035e0dae801bc0d34006f03c9001bc1074006f0419001bc16c4006f0237001bc015c006f0a61001bc00dc00fb0727003ec166400fb06cd0173401ee127e007b811b801ee0dde007b82e582c32006300250018c10840063041d0018c10640063072d0018c16c400630de90018c16d40063079b0018c001c006300090018c013400630031003dc100400f70db1003dc018c00f703c9003dc207400f7094f06e94018e1426006380078018e009a006386328018e1496006385058018e0bea006384ed8018e11c6006384908018e08de006383928018e0b92006383618018e082e006382e18018e0f8e0063831a8018e13220063801982e6a006300070018c284c006304210018c16c40063000f0018c00940063041d0018c10640063072d0018c37a4006305b50018c1e6c006302350018c08dc006300090018c08e40063004d0018c08cc00630d7b0018c00c400c70ab50031c06bc00c7089d0031c36bc00c7049b0031c1c9c00c70a4b0031c086c00c705f50031c11bc10c100318509800c60b6200318007800c60eda00318026800c6172a00318119800c6046e0031811a800c618ca00318572800c6144a0031802b800c608e2003184a7800c60062006380198018e0bea006383248018e0bb2006385258018e0b4e006381e48018e14c2006383af82672004b04210012c1074004b04190012c1cb4004b05b10012c37a4004b05b50012c001c004b00090012c0144004b004d0012c284c004b0b950012c08cc004b0d7b0012c08dc004b0c650012c0444004b010d0012c0394004b00250031c021c00c703c90031c01ec00c704010031c135400c703fb0031c018c00fb01f9003ec1f3c00fb007d004ec0ef4013b0b3f004ec0fcc013b084b004ec1ec4013b0527004ec2c24013b0a0f004ec158c013b022b004ec16cc013b072b004ec0c1c013b0611004ec0d44013b076b004ec1aec11a9007d83e7801f603f2007d8210801f6083a007d820c801f600a2007d8027801f6009a007d85ca801f60466007d8632801f61796007d8181801f612de007d80af801f611f2007d8584801f6146a007d8595801f609ca007d80fb801f60692007d80fa801f60b1a007d801c81fe200c7007b0031c0fec00c704010031c002400c700070031c009400c700870031c0f2400c704210031c16c400c70a130031c039400c701090031c044400c7041d0031c106400c7072d0031c1e6c00c702350031c08dc00c702390031c013400c70b950031c08cc00c70de90031c35ec00c70c650031c1ca400c7000f0031c01f400c703bd0031c0fcc00c707b10031c149c00c70063004ec1c9c013b0511004ec1c5c013b0a31004ec00cc013b01bb004ec371c013b01c504964018e0c16006382108018e0b62006382da8018e009a006386328018e1992006380318027600460cbe803ec043400fb0111003ec284c00fb0c65003ec240c00fb0bc9003ec2d2400fb0303003ec11c400fb046f003ec33bc00fb00a5003ec02741725) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20f0011c166c004708b50011c280c004704c10011c2c240047056d0011c283c0047022f0011c254c004705b30011c0ed400470a090011c368c004706610011c0bf400470ba30011c0d44004701fb0011c11c40047006d0011c1aec004708970011c2e6c00470a570011c010400470027001e40086077a0021811b80086144a002184cf8008612f20952800ec003c003b01f9000ec00c4003b0421000ec1074003b0419000ec16c4003b0de9000ec16d4003b0007000ec0024003b004f000ec0134003b0a13000ec2e54003b0d7b000ec08dc003b0bcb000ec240c003b096f000ec057c003b0471000ec2484003b0a41000ec1724003b06c3000ec1bbc003b05cb000ec2834003b05c3000ec1f3c003b) (ReplayFast.packedGroup 2 0x3b000f000ec07e4003b0031000ec0094003b0421000ec1074003b0419000ec16c4003b0de9000ec16d4003b0007000ec0024003b004f000ec0134003b0a13000ec2e54003b0233000ec08dc003b0235000ec3194003b001d0010c1f74004303bd0010c2a7c00430b3f0010c0fcc004303c90010c00840047))))
def a10 : List (Nat × Nat) := [(7,0xcb81c5078035015c09e04c0244082030), (14,0xcb81c507803501900ae04c0244082030), (18,0xcb81c5078035015c09804881c4082030), (24,0xcb81c507803841a80ae04c0244082030), (31,0x1920c105e02e815c0ad050027813a091), (49,0x7150e283e01e00e004081bc08202f), (61,0x35707141c20d4060827c122041)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33811a800ce0b760033820c800ce0e5a00338393800ce0692003382dc800ce18ca003381b1800ce06d600338029800ce00b20033863b800ce00c2003381a6800ce00b600338644800ce01ee0033802f800ce000e003384fd800ce040600338394800ce006600378014800de0062003784ee800de099e0037819a831fa006704190019c1ca4006704710019c17d400670c650019c1c9c0067036b0019c0184006705bb0019c16e40067034d0019c1cb4006703490019c016c00670c890019c0d8c006704350019c06b4006700070019c1db4006708150019c090400670b9f0019c31e40067061b0019c31d400670a190019c17441b49003181b1800c618ca00318014800c613ba0031863f800c617d60cfe8014c10dc0053084502174002608420009820e800260832000983968002606c60009811b800261af60009800380026086a0009809280026035a000982968002613f60009811a8002618ca000981e88002615ca000981f68002607e200098238800260bea00098004800a6001e002982da800a606ce00298029800a600c20029807b800a6020a00298012800a60b7600298013800a60b7200298010800a6069a0029840a800a60cb20029843a800a6072e00298173800a60bba08388013c0494004f01ad0013c14b4004f01490013c2f7c004f0c4b061340096035a0025811b80096028e002582bf800960fc60025808c830a2001f016306f04002615ca00098238800260bea0009811b800261af60009800380026086a0009809280026035a000982968002607a20009821080026083a0009820c800260e5a000981b18002613f60009811a800260e52000980048003e0b6a000f84fc8003e06ce000f82448003e00b6000f80308003e01ee000f80828003e001e002582dd800960046002582dc800960042002581a680096102a0025832c8009610ea002581cb8009605ce002582ee820e20047041d0011c10640047072d0011c0d8c004701250011c14b400470c650011c052400470bdf0011c312c004704f70011c16cc004701ed047d4008618ca002182dc8008616d6002185b3800860d06002184228008601aa02ec8007c0fc4001f03ed0007c051c001f057f0007c1f8c001f07270007c07bc099d000985728002608e2000982fa80026046e000986bd80026000e0009821a80026024a000980d6800260a5a000981e880026083a0009820c800260e5a000981b18002613f60009811a8002618ca0009825e800260012000f83b68003e0c42000f840a8003e0cb2000f82f48003e0bce000f85508003e06da000f81cb8003e1276000f83838003e00a6000f82208003e00c2000f80828003e0bee000f83928003e082e000f83e38003e19e2000f82d98003e02c2000f86428003e190e000f82dc8003e151e000f81528003e05ce000f82ee820e2001304bd0004c08dc00130d7b0004c001c001304350004c0494001301ad0004c14b4001303d10004c0fc4001303ed0004c0884001303e90004c2b94001304190004c1cb4001303630004c24f40013021f0004c27ec00130c650004c0024001f05170007c102c001f06950007c13b4001f04fd0007c0f54001f04f90007c15bc001f057f0007c312c001f0bcf0007c16ec001f05b90007c014c001f08850007c017c001f00f70007c20d4001f0b670007c2114157d0009825e8002606c60009811b80026086a00098092800260a5a000984fd8002618ca000980b2800260382000983f080026190e000980a480026179e000982dd800260b72000980298002600be0009807b80026106a000985b38002616d6000984228002601aa02ec8003c35ec000f02370003c001c001302330004c0024001f000f0010c1bf4004300930010c11c4004309030010c28cc1ba1000f80048003e000e000f81198003e1bd2000f86bd8003e046e000f86328003e001e0021821280086084e00218238800860bea002185258008607920021800e800861412002184818008611ee002181de80086167e002181f9800860042002382008008e09aa002381fd8008e1096002383d88008e0a4e002384bc8008e1492002380e18008e038a002380ef8008e12a6002380b78008e1582002384968008e12e6002380dd8008e0ada002381da8008e0ae20023808a8008e0ac600238247813c2004305f50010c292c004309030010c0fcc004303bd0010c08b4004308f70010c2824004303c90010c08c400430a130010c08d4004302370010c08e4004302330010c35ec00430a9f0010c25e400430a490010c254c0043015f0010c05bc0043099f0010c378c004304c10010c0744004301d30010c24ac0043092d0010c33940043086b0010c1494004305130010c297c004301a5024640076084a001d82138007608e2001d82fa800761496001d8118800761426001d811a80076046e001d811c800760466001d810f800761b9e001d84a780076103a001d800e80086094e00218310800860bca002180868008600320021821b80086168e002185c6800861b6a002184bc8008607a2002180a881d8a003b094f000ec08dc003b074f000ec1b8c003b06f9000ec269c0fed000f80038003e0012000f80288003e009a000f85098003e172a000f81198003e1bd2000f86bd8003e046e000f86328003e0842000f82da8003e083a000f82d88003e0832000f83968003e004a000f80188003e001e001d80fc80076003a002182008008609aa002181fd800860f9e002180108008e0fba002381de8008e167e002381f98008e1096002383d88008e0a4e002385848008e141e002382b18008e0456002382d98008e1b46002381878008e1746002383528008e06a2002383b58008e0d7608d48010c1f3c004301f90010c10840043041d0010c1064004300510010c013c00430b950010c08cc00430c650010c2f2c004309030010c25bc0043015f0010c23e4004304710010c2c24004304e50010c2cac004301f70010c1724004305bd0010c07d4004303490010c28340043058d0010c0f24004300390010c28d415d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x369001bc014c006f0107001bc03dc006f0471001bc17d4006f0929001bc1a54006f0885001bc1d0c006f0439001bc242c05dd003380d6800ce024a003380a3800ce079a003385b9800ce105600338492800ce0e1e003383708069a001304210004c1074001304190004c1cb4001303630004c08dc00130d7b0004c001c001304350004c0494001301ad0004c14b40013093d0004c08d400130c650004c00240067020f0019c100c006709310019c31240067056b0019c22fc0067056d0019c1c9c006701470019c05240067036b0019c0d24006705bb0019c15c4006705b90019c014c006700590019c31dc006705ff0019c00cc006f000f001bc375c006f0509001bc059c006f0953001bc146c0769) (ReplayFast.packedGroup 2 0x1cc0d3400730363001cc18fc00730b6b001cc2d9c00730835001cc2f9c007300d5001cc1e940bdd00378632800de06d200378029800de020e00378238800de0bea003781e1800de124a00378117800de03aa0037801b800e60eda00398330800e60bce003983a1800e61276073e801bc3194006f))))
def a11 : List (Nat × Nat) := [(3,0x7141e00ae04c0244082030), (4,0xcb81c507e03e01e00e106a03201800980488200082030), (7,0xe2838419e0bb057828013e091), (14,0x32e87141e00e106a030415c0a00488204082030), (16,0x17e038a17007e03e01980c805402000e204f02080c005a019), (17,0x18d01ca0d0067831415e0a90500278130091040010407c030), (18,0xe283b01c20cf06602bc15a0a4050027c130091), (19,0x7283841a80cf066031415e0a9050027c130091), (20,0x3b585c01f80f8038813c05a029), (24,0x1abcba017009604a02300fc07c0300100071027811408203a01800b805a02900f806402800a), (25,0x1fa0f407603a81c20de06d033c1980c605782b4148091), (27,0x1abc1fa0f807a03c01d80e106603201800bb040019009e04101c00c005a01f), (28,0xe285e02e012c09403e01980c805402000e206402c013c08203b01800b4052019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7290028c1cb400a303630028c319400a309fb0028c1d0400a304bd0028c013400a3076d0028c003c00a305b90028c0d3400a300530028c03f400a300610028c017c00a303fb0028c11c400a305e70028c238c00a3093b0028c10dc00a3042f0028c110400a305f70028c1c9400a304170028c1f1c00a300510036c270400db05170036c059400db0c470036c0e7400db0bf10036c07bc00db05530036c153400db02010036c181400db095d0036c2c5c00db06b30036c303400db00c30036c07f40b0d0051820c801460e52005182dd801460b72005181a68014600c20051802d8014606d2005183968014606c600518632801460e4e0051863c801460692005186448014614320051830d801460ba20da48027c17741071004d821080136083a004d820c801360e52004d811b801361af6004d800380136086a004d8002801360802004d8007801360b72004d809280136035a004d8296801360012004d82dd8013607f6004d83968013613f6004d8018801360b6a004d84fc8010618ca004183968010606c6004181b48010600a60041803080106069a0041831f8010601ee0041801480106046a00418464801060e52004180828010600ba0041821a8010600720041837b801060b7a004182458010601aa0041804a8010601ba00418338801060d62004182be801060bb2004185c4801060bc2004180428010609960328801cc319400730363001cc0da400730053001cc03dc00730029001cc179400730235001cc23240073034d001cc03f40073005d001cc11c4007308a9001cc2774007305fb001cc17c400730791001cc221400730c0d001cc14ec0073062d001cc21a400730315001cc167c007306d9001cc36340c350037820c800de0e4e0037800b831e20063034d0018c3194006303630018c0da4006300530018c01840063005f0018c0fec006304010018c08dc006304350018c0494006301ad0018c14b4006309fb0018c080c006302350018c12f4006300230018c1c9c006309c10018c145c006301650018c311c0063039d0018c2fc4006301ef0018c154c0063054d0018c0804006300d50018c2574006305bd0018c04e417a1002381a68008e18ca002381b18008e06d2002380298008e01ee002380308008e00be0023802c8008e00b6002381a48008e1912002380188008e0b7a0023806a8214a001f014906db40026028e00f48002c08dc000b0d7b0002c001c000b04350002c0494000b01ad0002c14b4000b093d0002c0024000b05830002c0014001f04030007c30f4001f01a30007c255c001f01850007c1f94001f0c2b025840016086a0005849e80016035a000586bd800160012000582c1800160436000585088001608420005811b80016000e00058092800160a5a000581e88001607da000581f880016001e000580028008e1772002380138008e1852002384a68008e176a002381ce8008e02ce002382588226a000b0c650002c1074000b04190002c1cb4000b03630002c10d4000b01ad0002c35ec000b093d0002c2844000b0bcf0002c014c000b05bb0002c2b94000b04710002c08dc000b00070002c0494000b052d0002c0f44000b02210002c160c000b09fb0002c08d4000b07290002c008c000b05b90002c0014006f076d001bc1884006f08e3001bc17a4006f05e7001bc2a84006f093b001bc1c1c006f0441001bc17dc006f0725001bc105c006f07c7001bc33c4006f05b3001bc0eec006f06e7001bc08ac006f01c7001bc10c4006f0049001bc1cfc0eed0005820e800160832000583948001618ca000583968001606c6000580298001600be000581108001615ca0005821a80016046e0005811a80016106a00058002800de0e6600378024800de077600378373800de038e0037834a800de110a02ee8002c1cb4000b0c650002c0d8c000b00530002c017c000b08350002c16bc000b01070002c03dc000b00610002c0164000b005b0002c086c000b093d0002c06b4000b0005001bc25d4006f01b9001bc06d4006f0409001bc0784006f0695001bc2214006f02ed001bc110c006f02ef001bc18b4006f00b7001bc19340ee9000581a6800160e5a000581b18001618ca0005839380016142a000581a48001619120005819a80016000a003785ed831fa004702370011c04940047052d0011c312c00470c8f00114003e0842000f820e8003e0832000f80d68003e046e000f86328003e028e000f82bf8003e004a000f83f18003e1056000f80f78003e13f20a148004c08dc00130d7b0004c001c001304350004c0494001301ad0004c14b40013093d0004c0024001f05cf0007c2a2c001f04fd0007c0f7c001f000f001bc100c006f0931001bc2624006f08bf001bc0654006f019f001bc064c006f0149001bc1f04006f07e5001bc24ac006f04dd001bc0e9c0a19000f821a8003e035a000f849e8003e1af6000f80048003e0b9e000f827e8003e07c2000f81ef8003e07aa000f810b8003e0842000f820e8003e0832000f83968003e06c6000f811b8003e000e000f80928003e0a5a000f84fd8003e18ca000f81e88003e096a000f85728003e07d2000f81108003e07da000f81f88003e08e2000f82fa8003e0066000f82dd8003e06d2000f80298003e00be000f80308003e00ce000f807b8003e01fa000f801b8003e001e00398013800e60d3a00398271800e60b6a003982dc800e60412003980b6800e602ce003980fb800e6007200418330801060b660041834080106102a00418440801060ff6007e801bc3194006f0421001bc1074006f0419001bc1cb4006f0363001bc0da4006f0053001bc03f4006f00f7001bc0184006f005f001bc0174006f0ae5001bc11c4006f05f5001bc08dc006f03ed001bc0884006f0d7b001bc001c006f0435001bc0494006f01ad001bc14b4006f04b5001bc27ec006f0729001bc00dc008305b50020c27e4008300230020c16e4008300390020c1db4008306210020c205400830a370020c2a8400830a8f0020c168c00830b9f0020c26540bb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3690036c1cb400db03630036c10d400db01ad0036c001c00db0c650036c31d418f1005180268014608420051820e8014608320051839480146046e005186bd80146000e0051821a80146024a005180d6801460a5a0051800280146080200518004801460b7600518007801460b72005181a68014618ca005183968014606c6005181b48014600a6005180308014600ba005181fd8014613f6005183a08014600a2006d82de801b60992006d81a5801b60e4a006d820b801b60f8e006d8677801b60bea006d840a801b6111206588028c108400a3041d0028c08dc00a30d7b0028c001c00a304350028c049400a301ad0028c14b400a300050028c100400a300090028c16ec00a303690028c106400a3) (ReplayFast.packedGroup 2 0x7d820c801f60e52007d8024801f60412007d825e801f60eda007d811b801f61af6007d8003801f6086a007d8200801f6001e007d8092801f6035a007d8296801f60012007d82f4801f611c6007d8218801f600da007d8623801f6189a007d8089801f6025a067e8036c106400db07290036c16ec00db))))
def a12 : List (Nat × Nat) := [(2,0x32e07141e00e106a03201800980488200082030), (4,0xe406a033c18a0af0568280122084), (7,0x72035019e0c505782a4140091), (17,0xba00fc07c0330180080038813c08a04101d00c005c02d014807c03a019), (24,0x5d00e283f01f00f007083501920c005d82bc14009104001c408203001680a403e019), (27,0x17e038a14107802b015009c04c00f0076038018008003e012), (28,0xd5e5d00e283f01f00cc06002000e206a027810407c03001680a403e019), (32,0x5d00e283f01f00cc0600278130080038813c08203e01d80c005a029), (38,0x197038a0fc07c03c01c20d4060027813009104001c4082030), (39,0x5f025808003e81d009a04501e00c005a029), (40,0x32e07141f80f807803841a80c005d8278130091040010407c030), (54,0x2fc07142820f007083001580a804f027013009102080fc060012), (62,0xd5e5f80e285041e00e106a03241800bb05b8278130091038010407e030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f10009c1d3c002700330009c129c002706190009c1884002705e50009c11f4002704370009c244c002703650009c03dc002703ff0009c014c002702090009c0da40027036b0009c22c4002709170009c116c002709050009c012408610011809280046035a0011829680046127a001184988004607a2001180078004613120011826e80046032a001180cf800460326001183e0800460fca0011849580046074e050c8002c000c000b04350002c001c000b09fb0002c35ec000b02370002c3194000b00050008c0884002304030008c1d3c002304a70008c1864002306210008c17940023047d0008c10dc0023042f0008c244c002303650008c03dc0eb10005809280016035a0005829680016127a000581e880016001e0005826e80016000a0011861e800460346001184ab80046030a0011825881f92000b09310002c24f4000b01ad0002c102c000b05d30002c2a2c000b04fd0002c0f7c000b070f0002c2174000b01950002c24ac000b07c10002c04ec0a190003811b8000e1af6000380038000e086a000380928000e035a000382968000e127a000386328000e08420003820e8000e0832000383968000e06c6000380028000e0802000381fd8000e0012000382dd8000e06d2000380298000e001e000380098000e009a000384cd8000e0b06000380f08000e04360003800180046177200808001c10840007041d0001c16e400070c650001c10640007072d0001c0d8c000705bb0001c0da4000700530001c0414000703fb0001c1004000704350001c001c000709fb0001c1ca4000700110001c000c00770209001dc27e400770733001dc012400770045001dc0ebc00770603001dc0c9c0077030f001dc09140077092b001dc035c0077006d001dc04fc00770505001dc0f040077022f00ab4000e069a000386328000e06c6000381b48000e00a6000380838000e020a000380308000e00ba0003802c8000e046a000383a08000e0076000383618000e0b7a000382648000e0696000383928000e082e000383e38000e19de000382fa8000e0cb20003841c8000e009e00038001801f606ba0c7e801dc1db400770c65001dc11c4007708e3001dc179c0077042f001dc10c40077093b001dc1c04007700b7001dc19340077073f001dc110400770777001dc303409510011820e8004608320011839480046069a001186328004606c6001181b48004600a6001180828004601ee001180308004600ba001181fd8004608020011821a8004604060011811a800461192001182e1800460022003b82de800ee0916003b806a800ee0992003b803e800ee0122003b804a800ee0d26003b8282800ee008a003b801d814fa0023041d0008c1064002307290008c3194002303630008c0da4002300530008c03dc002303fb0008c1004002304350008c11c400230011003fc17d400ff0733003fc012400ff0603003fc198c00ff0431003fc24ac00ff062d003fc22a400ff022503c8401f618ca007d81b4801f600a6007d8082801f601ee007d8245801f61aaa007d826581a4a00230c650008c0d8c002303690008c014c002300f70008c08d4002308c90008c0d34002300610008c1a54002308850008c004400fb042f003ec0c5c00fb00b7003ec31f400fb0777003ec303c00fb0c0d02f84004606d2001181b18004618ca001183a08004600a60011807b80046046a0011846480046069a001180828004600c20011802e80046086a00118265800461076001183168004601a6001181a5800461846001182b2800460c6600118358800460a0a0011836c800460a820011829f80046068200118607800460022046a8028c086c00a301250028c06b400a3052d0028c319400a30baf0028c13e400a30a150028c2da400a303e30028c07bc00a30ac305f84004e08420013820e8004e046e001386bd8004e000e001380928004e035a001382968004e0802001380048004e0b76001380078004e0b72001381a68004e00c20013802c8004e00b6001381b48004e07f60013820c8004e0e5a001381b18004e127a001386328004e189e001382e78004e0102001383938004e042e001385dd8004e0e52001381a48004e1912001382fc8004e17d2001383358004e0dae0013810c8004e006e00138009831c2009b04350026c001c009b00050026c1004009b09310026c06b4009b0d7b0026c08dc009b004d0028c010c00a30dd70028c05b40a2d004d821080136083a004d811b801361af6004d800380136086a004d809280136035a004d829680136000a004d8200801360012004d82dd80136001e004d82dc80136069a004d8632801360832004d83968013606c6004d81b48013600a6004d80828013600c2004d802e8013600b2004d81fd8013613f6004d811a801360e52004d80268014600a2007d82da801f613f2007d83a0801f6006e007d803e801fe0d86007f82de801fe0992007f81a5801fe0056007f8392801fe082e007f83e3801fe19de007f863f801fe0bea007f81ae801fe009e0658803ec10d400fb09c1003ec145c00fb076d003ec0d3400fb0c65003ec0d8c00fb0369003ec014c00fb0105003ec018400fb005f003ec017400fb0059003ec0fec00fb0401003ec24f400fb0237003ec08d400fb0471003ec238c00fb05f5003ec10dc00fb042f003ec0e5c00fb004f003ec1cc400fb001b003ec16cc00fb0169003ec37c400fb0c4d003ec365400fb01b3003ec086c09dd001b86328006e17d6001b82c48006e0cf6001b800d8125200a3004d0028c108400a3041d0028c106400a307290028c08dc00a30d7b0028c001c00a304350028c049400a301ad0028c14b400a300050028c100400a300090028c16ec00a3000f0028c16e400a3034d0028c319400a3072d0028c0d8c00a303690028c014c00a300610028c0fec00a307ed0028c108c00a3041f0028c12f400a30051003ec082400fb0733003ec011c00fb0961003ec01f400ff05bd003fc132400ff0201003fc257400ff0b57003fc04e400ff0921003fc311c00d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1386bd8004e000e0013821a8004e000a001382008004e001e001385788004e18ca001384fd8004e0e82001380298004e020a0013802e8004e07f6001380088004e0436001383968004e024a001380d68004e0a5a001380048004e0006001382128004e084e001382388004e0bea001382d68004e0026004d84aa80136042a004d8026801b60eda006d8310801b61b2a006d8141801b611d6006d8374801b606fa006d81bf801b60e4a006d829f801b6082e006d83e382652009b0c650026c014c009b00f70026c109c009b02350026c2324009b00330026c110c009b02ab0026c0ab400770105001dc017400770435001dc08d400770c65001dc132c0077093b001dc2a0400770c2d001dc1684007706d9001dc022c007706d5001dc0dfc0a7d003385ae800ce0bf609148009c086c002702370009c0494002701ad0009c14b4002704010009c0024002703fb0009c1fb400270051050b4004612620011809280046035a0011829680046127a00118205800460ba6001185d8800461776001180c880046030e001180c78004609ea001184a1800461392001180cb800461256001186228004603960011809e81432000b00030002c08dc000b0d7b0002c001c000b04350002c0494000b01ad0002c14b4000b093d0002c27ec000b07ed0002c108c000b041f0002c3194000b00050008c173c00230a8b0008c13f4002303d50008c0f7c002300110009c0fa4002702210009c100c002703ef0009c0fb40027) (ReplayFast.packedGroup 0 0x4e0e52001383f68004e08460013820f8004e046e))))
def a13 : List (Nat × Nat) := [(1,0x197038a0f007083501800980488200082030), (2,0xe283e01e00e106a03201800980488200082030), (8,0x7e03c01c80e106e035019e0cc06483141800af0500278130091), (9,0x5d00e283f01f00f0070835018009e04c024410004101f00f006002c), (13,0xaa812808f046009e04502080ec06e030014809003e019), (25,0x1abc2e00fc07c0300100071032013c09a04101f00e0060029), (29,0x1ac438a14107e03c01c80c004001f40f207102e013c08203e01e00c003e019), (40,0x2e803f01c80e106e835019e0cc06483141760af0500270130091040010407c030)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1070026c0414009b00f70026c0184009b04250026c109c009b02350026c2324009b06950026c360c009b08850026c129c009b05e50026c10bc009b04310026c18b4009b00d30026c1204009b05050026c0d6c009b03750026c303c009b07b70026c1dd4009b0049013a400e618ca003983f6800e608460039820f800e6046e003986bd800e6000e0039821a800e6001e00398578800e600a600398083800e6000a00398092800e6035a00398296800e616ea003980f0800e600120039849e800e6142200398001800e6084a00398213800e608e2003982fa800e613f60039822d800e60e520039801c801360c42004d832c801360576004d8330801360dba004d8379801361276004d802480136016e004d839f801360882069e801cc1fb400730423001cc107c00730237001cc10d400730125001cc06b40073052d001cc00240073045b001cc1ca400730c65001cc003c00730af1001cc014c007300f7001cc24f400730583001cc0044007303fb001cc2dd4007301e1001cc284400730425001cc109c00730471001cc17d4007309fb001cc08d4007308c9001cc1a54007300390026c0124009b06630026c004c055d003984fd800e618ca003983f6800e608460039820f800e6046e0039821a800e6001e00398578800e600a60039807b800e6046a00398464800e6084a00398213800e6024a003980d6800e60a5a003985ba800e603c20039834a800e60012003982dd800e6083a0039822d800e60e520039802d800e6127a003982c1800e60022003981fd800e6142200398026800e612ea0039810a800e60072007d8217801f6058a007d8156801f6016e007d863e801f60eee007d8241801f6070e0a68801cc03dc007308c9001cc109c00730695001cc107c0073045b001cc1cb4007305bb001cc041c0073005d001cc016400730013001cc110c007302af001cc35f4007307b7001cc117c00730a21001cc07d40c450013806880fd20023000f0008c0494002301ad0008c14b40023093d0008c0f4400230c3d0008c068c002309570008c0614002304b103f240016046e000586bd80016000e0005821a80016024a000580d6800160a5a0005849e80016000a001182008004607f600118004800460022001386278004e0b9e001380c88004e030e0013827a8004e0926001381d58250a002307ed0008c108c0023041f0008c08dc00230d7b0008c001c002304350008c0014002304010008c003c00230af10008c0494002301ad0008c14b4002300090008c0fec002300030008c1094002304270008c27ec00230c650008c00e4002300110009c004c00fb021b003ec116c00fb0459003ec0da400fb0053003ec03dc00fb0105003ec01b400fb0621003ec310c11c50039821a800e6080200398498800e6035a0039811b800e60086003986eb800e602da05168009c1cb4002702370009c35ec002700070009c10d4002701250009c06b40027052d0009c0014002704010009c0024002703fb0009c000c002704250009c109c002704710009c17d4002709fb0009c1fb4002702350009c1ca4002700110009c004c00730369001cc0db400730367001cc22c40073080f001cc10bc00730659001cc0ab40073072f001cc2704007301b9001cc2554007305e5001cc1dac007304ad001cc01bc00730995001cc145c007304d1001cc0854007304a7001cc17ec00730707001cc059400730dff001cc311c007300ef001cc0e7400730673001cc356c05410013811b8004e1af6001380038004e086a001380028004e0802001381fd8004e00220013810d8004e0e52001383f68004e08460013820f8004e001e001385788004e024a001380d68004e0a5a001380048004e1262001380018004e084a001382138004e08e2001382fa8004e127a001384fd8004e18ca001380298004e01ee0013807e8004e020a00138009800e6041200398024800e60072007d8036801f6102a007d848d801f6104206588036c109400db04270036c08d400db08c90036c01b400fb0029003ec179400fb05fb003ec129c1bfd006d801d801b600a2006d8217801b6051e006d82fd8122a00a300d30410400ee086e003b8146800ee0bf6048a801cc109400730427001cc11c4007305f5001cc1fb400730423001cc107c00730235001cc16b400730039001dc205400770659001dc365400770661001dc2a240077022f001dc228400770501001dc030c0077022b025d400e611920039801c800ee085e003b8156800ee0bf60914801cc00c4007302af001cc0aac00730adf001cc16840073022b001cc08bc12e100318052800c6122a003183d1800c601a20031806e800c613b203f68009c08dc00270d7b0009c001c002704350009c0014002704010009c0fec002700110009c086c002700030009c1094002704270009c11c4002705f50009c3194002700130018c00c400730815001cc246c00730a2f032c400c6002600318632800c60fda00318211800c6083e0031811b800c61af600318003800c6086a00318002800c6080200318007800c615e200318029800c6020a0031807b800c607f600318008800c6043600318394800c60e5a00318001800c6084a00318213800c613f60031811a800c611920031801d800c600820031801c800c60062005180198014605c20051854480b7a00770013001dc3194007707ed001dc108c0077041f001dc08dc00770d7b001dc001c00770435001dc001400770401001dc003c00770af1001dc014c00770105001dc03dc00770089001dc016c007703fb001dc00440077021b001dc1ca40077072d001dc000c00770425001dc109c00770125001dc06b40077052d001dc24f4007709fb001dc08d4007705b9001dc10740077004d001dc255400770181001dc250c0077020d001dc014400770443001dc0a3c0077003b0146401461192005180528014609160051806a801460bf6005182a480146086e0051821780146072e05dc8026c086c009b03fb0026c1004009b07ed0026c08dc009b00510026c1e6408ad) (ReplayFast.packedGroup 3 0x490026c02dc009b08830603400e6086a003980d6800e61af60039849e800e6000a00398508800e6046e00398003800e6024a00398296800e60012003982c1800e60022003981fd800e6175a003985ba800e603c2003983f6800e608460039820f800e6001e00398578800e612620039810d800e6000600398212800e6084e00398238800e60bea003984fd800e618ca00398029800e600c200398082800e60072004d8026801f60eda007d8310801f61236007d832c801f60cc2007d82f3801f6114a007d836e801f60902007d8282801f61276007d8222801f606b6007d8117801f6181e007d8080801f60882007d82aa801f6087a007d8223801f60402007d80cb8142a009b0c650026c014c009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7001cc10d40073093d001cc06b400730005001cc160c00730011001cc0fec00730125001cc14b400730b75001cc078400730009001cc284400730003001cc109400730427001cc11c4007305f5001cc27ec00730235001cc3194007300390026c0da4009b036d0026c1964009b02c50026c0ab4009b027b0026c12b4009b006f0026c0294009b) (ReplayFast.packedGroup 0 0x730237001cc35ec0073))))
def a14 : List (Nat × Nat) := [(2,0x7141f00f007083501800980488200082030), (8,0x3901c20dd06a033c1900c50578280130091), (9,0xb802000fa071037013c09a030), (24,0xd5e17007c02000fa0710278134060029), (28,0xe283c01c80e106a030013c0980488200082030), (29,0x6af0b803e01980a804001e00e206402780c005a028), (40,0x5f00fa079038817008202d), (54,0x197438a17c0b803f01f00cc05402000e205c027810406002d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d8211801f6083e007d811b801f61af6007d8003801f6086a007d8007801f615e2007d81b4801f600a6007d805e801f600c2007d8210801f6083a007d820c801f60e5a007d82dc801f60eda007d8001801f60f36007d84fd801f60e52007d8513801f60066007d8104801f613f2007d8024801f61ade007d86b580c8a006704210019c1074006704190019c1ca40067005d0019c1cb4006704350019c001c006709fb0019c08d400670c650019c34fc0067088d0019c16f400670d090019c340c0b690023811b8008e1af6002380038008e086a002380088008e09aa002380048008e0fda002382118008e083e002380078008e15e2002380018008e13f6002386328008e0046003381ac800ce06d2003381b6800ce0b76003382d6800ce085e00338161800ce056e00338127800ce083a00338062800ce0bca00338054800ce016200338210800ce1a360033807f8152a004702370011c35ec004700070011c10d4004700110011c1354004700090011c06ac004707ed0011c108c0047041f0011c003c00470af10011c24c4004700030011c27ec004702350011c3194004700530011c02f4004700f70011c041c004708c90011c008c006704250019c109c0067006d0019c10dc00670033003ec375c00fb016d003ec082400fb0bef003ec10c400fb0695003ec30141a9900338632800ce0fda00338211800ce083e00338578800ce00a60033807b800ce00da00338217800ce086e003381cb800ce020a0033805e800ce0a3e0033821a800ce008200338014800ce01a600338019801f608b2007d82af801f60412007d8394801f6045e007d8024801f6124604308036c109400db04270036c08d400db08c90036c179400db05fb0036c129c1bfd00338632800ce0fda00338211800ce083e00338578800ce00a60033807b800ce020a00338036800ce084a00338213800ce046a00338464800ce017a0033803e800ce08b2003385b0800ce005200338019801fe108a007f8054801fe0bca007f868d8098a00fb0c65003ec014c00fb0105003ec034c00fb05fd003ec24ec00fb0061003ec15f400fb0235003ec18cc00fb0435003ec03dc00fb0565003ec0dcc00fb0425003ec109c00fb00bd003ec017400fb0729003ec1c9400fb0741003ec105c00fb07c7003ec265400fb0b89003ec14fc00fb037b003ec324c00fb0d4102d3401060fda0041821180106083e004186328010608b6004182d6801060e5a004183948010616c20041864a801060152004182ad801061a360041805880106086e05e48011c001c004709fb0011c08d400470c650011c1fb4004704230011c107c004702370011c35ec004704350011c003c00470af10011c014c004700f70011c2324004705c30011c01840047005d0011c0044004704d50011c0024004701ab0011c082c004700030011c147c004709310011c080c004704210011c1074004705bb0011c16e4004700290011c0d34004700390011c008c00830dd70020c05b4008307470020c059c008302090020c1a4c0083063f0020c2d9416c5002382108008e083a0023820c8008e0e5a0023821a8008e0e5200238011801060412004184fc801060092004186b7801061aba03248011c10840047041d0011c1064004707290011c17940047072d0011c27ec004702030011c08d400470c650011c0104004705b50011c008c00fb0d01003ec115400fb0b790677400e6046e003986bd800e6000e0039821a800e609aa00398004800e6083a003982dd800e6001e003982dc800e6069a0039820c800e60e5a00398632800e60fda00398211800e6083e00398578800e600a600398030800e600be0039802c800e6035600398498800e6000600398092800e6046a00398069800e6107600398319800e60afa003982a6800e6040200398392800e603de0039820b800e617e20039827a800e6073a003980f6800e60be6003982a7800e60f8e003980fe800e6082a0039824b800e60cf60039819e800e60412003982d9800e6116e003980b3800e602c200398688833d2002307ed0008c108c0023041f0008c08dc00230d7b0008c001c002304350008c003c00230af10008c000c002301250008c27ec002302350008c3194002303d10008c2b9400230b230008c14b4002304710008c051c002302110008c17d400230bcf0008c014c002300bd0008c03dc00230adb0008c1b8c002306c50008c108400230bd50008c1074002304190008c16ec0023072d0008c00840023076d0008c1a9c0cb1000380038000e086a000380928000e1af60003811b8000e035a0003849e8000e0a5a0003800180046046600118276800460a4200118008800e61422003985ba800e612c6003984cd800e61266003980da800e607ce003981f4800e60dde003980dc800e607ca003981f1800e608e2003982fa800e612da003980e0800e60e1e003983d3800e617660039861081032002304350008c06b40023093d0008c35ec002302330008c1484002304ed0008c0494002300050008c0fa4002304030008c1004002306ef0008c2a2c002304fd0008c11c4002303df0008c17d4002309010008c280400230c530008c0704002304e90008c13fc00230dab0008c05a4002301650008c0774002309530008c146c193d000580d680016127a000586bd800160466000582908001609da0005811b80016024a000582968001600220005861f8001607f6000585d88366a000704350001c24f4000701ad0001c001c000709fb0001c35ec000707ed0001c108c0007041f0001c08dc00070c650001c000c000b0005001cc284400730039003ec088400fb0403003ec100400fb074f003ec129c00fb0619003ec188400fb05e5003ec10bc00fb036d003ec013400fb00f7003ec014c00fb035f003ec0d8c00fb0af1003ec15d400fb014905ef4013608fa004d8009801360f52004d82df810ea00730435001cc24f4007301ad001cc35ec00730005001cc160c00730007001cc08dc00730011001cc0fec007300390026c2ee40101) (ReplayFast.packedGroup 3 0x858238802160cb20085822a802160dbe008582eb81a3200ff0023003fc08dc00ff0d7b003fc001c00ff0435003fc004400ff04d5003fc002400ff01ab003fc000c00ff051f003fc1fb400ff0423003fc107c00ff000f003fc2bc400ff0931003fc27ec00ff0235003fc319400ff0421003fc107400ff0419003fc16ec00ff05b9003fc1cb400ff0369003fc014c00ff00fd003fc01f400ff0dd7003fc05b400ff0167003fc082400ff05b3003fc01fc010b042f0042c0c84010b03270042c0c34010b08e50042c1d34010b06a10446401fe18ca007f803f802160dee008582de802161b420085846282b2a00ff076d003fc11c400ff08e3003fc115400ff0437003fc18340861007d8632801f60fda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x118578800460006001184fd8004618ca001180088008e041600238011801fe0eda007f8310801fe00fe0085821280216114a0085836e802160c020085821380216085a) (ReplayFast.packedGroup 0 0x1183f68004608460011820f80046046e001186bd80046000e0011821a80046001e))))
def a15 : List (Nat × Nat) := [(1,0x1c507803841a80c004c0244082030), (2,0xe283e01e00e4070835019e0af04c0244102041), (8,0x1c507e03e01e00e406a03301800980488200082030), (25,0xcb81c50a083c01c00cc060027813009104001c00bc04101f00c005a029), (28,0x31a07141e00e406a03301920c004c024410007d0388104078030), (32,0x65d0e285c02c00f807803801580a804f0260100071027810406002c), (38,0x3ab1c0ccba170066032010007d038819009e030), (54,0xed465d0e285c01f80f804001c409e030), (62,0x32e07142000f007203501980c004f0260122080038010406002d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb780b6802de1bae00b78575802de035600b78617802de043608cc803ec10d400fb0237003ec08d400fb0b8b003ec0c0400fb0dd7003ec01bc00fb016d003ec059c00fb0da102d94011e046e004786bd8011e000e0047821a8011e001e004782108011e083a004782dc8011e0832004786328011e0fda004782118011e083e004785788011e13f6004780018011e0012004780118011e0076004781b48011e00a6004783b68011e0022004783cd8011e00fa004783948011e0a32004780ed8011e144e004780198011e0412004784fc8011e0e66004780228011e12e2004781e18011e075e004780e58011e02ae0047809f824aa00770621001dc1db4007707ed001dc108c0077041f001dc2bc400770435001dc08dc00770235001dc3194007702b1001dc0af40077045b001dc16ec007705ad001dc0aa40077024d001dc08f400770283001dc028c00770863001dc10740077076b001dc01bc00770725001dc0a9400770421001dc105c007704d5001dc109400770ccf001dc1f1c00770427001dc02f4007705d7001dc0ffc00770053001dc290c00770209001dc081c007708b1001dc241400770d6d001dc012405810023811b8008e1af6002380038008e086a002380048008e0fda002382118008e083e002380078008e15e2002384988008e0006002384fd8008e046a002380f88008e18ca00238011800ee084a003b8213800ee008e003b81b4800ee00a6003b802f800ee00c2003b805e800ee01ee003b807e800ee1192003b805b800ee007600c383968030e08b200c383c78030e16c200c3806180336015200cd8354803361a4e0828801dc27ec00770235001dc319400770369001dc014c007700f7001dc2324007700bd001dc109400770427001dc10d400770089001dc2db40077003b0066c0274019b04d50066c06ac019b00b10066c02a4019b098b0066c05b4119d00b7811a802de18ca00b783f6802de084600b7820f802de15e200b781b4802de00a600b7807b802de119200b7807e802de017a00b78030802de00be00b7820d802de016e00cd8396803360cbe00cd822c803360f1e00cd864a8033616c200c380548030e0e2200c382ad8030e1aca0262805bc08d4016f0c65005bc0da4016f0053005bc03dc016f08c9005bc02f4016f0425005bc109c016f0435005bc1fb4016f0423005bc107c016f0089005bc00ec016f0459005bc1ca4016f0c95005bc0274016f00a9005bc02c40ab5009d821280276084e009d8238802760c16009d814a8027608aa009d849d83502008f00230023c08dc008f0d7b0023c001c008f04350023c0024008f07ed0023c108c008f041f0023c003c008f0af10023c000c008f01250023c27ec008f0c650023c116c008f05ad0023c1cb4008f0047004ec0224013b03ff004ec014c013b0209004ec22c4013b0a93004ec04cc12890089863280226017a0089807b8022616c200898054802261a36008982f280226086e00898058802261186084e8023c08dc008f0d7b0023c001c008f04350023c0024008f05bb0023c1074008f07ed0023c108c008f041f0023c116c008f072d0023c008c008f00110023c003c008f0af10023c000c008f09fb0023c3194008f07290023c0104008f03ff0023c014c008f02090023c0124008f00470044c22c401130a930044c117c011300850044c182c011302b90044c37640df1008586b18359a008300bd0020c03dc00810023811b8008e1af6002380038008e086a002380048008e0fda002382118008e083e002380078008e15e2002384988008e0006002380928008e13f6002381018008e18ca002382108008e083a0023820c8008e0b72002382dd8008e0e5a002381b48008e069a002380298008e00be002380308008e01ee0023841a8008e0046008584f880216010a008986eb8022602da008983a38022602ce00898104802260c7e008985b2802261a460089842b82d8a010b02370042c35ec010b00070042c27ec010b04350042c0494010b000f0042c1084010b041d0042c16e4010b00090042c16ec010b0c650042c1fb4010b04230042c107c010b0af10042c0da4010b00530042c03dc010b04190042c1cb4010b005f0042c20d4010b00230042c0f44010b09f10042c08d4010b08c90042c0184010b034d0042c0044010b09310042c000c010b02030042c1ca4010b00850044c0824011309f90044c1ccc01130d5d0044c0114011307e10044c01fc01130d590044c354c1aa9008580038021613f60085811a8021618ca008583f68021608460085820f80216046e008586bd80216086a008580078021615e20085800480216083a008582dd8021606d2008580298021601ee00858464802160b720085800180216010a008982de802260f46008982458022601aa008980488022601ba0089833880226111a05928042c08dc010b0d7b0042c001c010b04350042c0024010b041d0042c16ec010b03690042c1064010b07290042c1fb4010b04230042c107c010b000f0042c2bc4010b0c650042c27ec010b07410042c0494010b05b90042c014c010b00f70042c1cb4010b005f0042c20d4010b00230042c0f44010b02350042c2324010b00bd0042c0184010b005d0042c0044010b00030042c11c4010b0cfd0042c17d4010b007f0042c1a54010b09150042c0214011300a90044c1aa40113084f0044c194c011308170044c0c4418150085811a8021611920085834a80216122a008582388021618ca0085822a802161b8e008584058021606060085805b802160eee0085849d802160ce20085807d812e200ff09f1003fc24c400ff0125003fc24e400ff0ba1003fc05a400ff01db003fc25c400ff01cb003fc073400ff092b003fc24b400ff0197003fc250c00ff0183003fc062c00ff07c1003fc13d400ff0141003fc07bc00ff050b003fc089c0d610023811a8008e11920023811b8008e09aa002382968008e16ce002385b58008e0422002380668008e01aa002384278008e01ba05ee8004c0494001301470004c26a40011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x478023802de03f200b7803e802de016e00c381048030e1bae00c380d58030e0fe600c384f88030e119a00c381d08030e173a00c3810d8030e1ad200c381e781472016f0d7b005bc001c016f0003005bc10d4016f0931005bc008c016f09fb005bc08dc016f000f005bc0024016f003b005bc0da4016f0421005bc011c016f007d005bc1074016f0419005bc1cb4016f05b9005bc3194016f07ed005bc108c016f041f005bc2bc4016f0053005bc041c016f00bd005bc0044016f0203005bc08d4016f0d23005bc0f3c016f00b70061c3674018704d50061c06ac0187098b0061c059c0187074d0061c1d1c018705b30061c23140187088d0061c37040187030b0061c21b40187087b033c402de1262) (ReplayFast.packedGroup 2 0x4618ca001183f68004608460011820f80046046e001186bd80046000e0011821a80046001e001185788004613f60011800180046001200118011800460076001181b48004600a60011805e8004600c20011802f8004600b20011802d800460022004784988011e0406004782108011e083a0047820c8011e0b72))))
def a16 : List (Nat × Nat) := [(4,0x72035019e0c505782b4140091), (8,0x65c0e283e01e00e406a03301800980488200082030), (17,0x1c507c03c01c80d4066030013009104001c4082030), (29,0x1c507c03c01c00d406603001580a80500260100070027810406002c), (32,0x32e87142820f807803801580a804f0260100071027810406002c), (62,0x6340e283e01e00ee07003501980c0057828013e091038018008203c), (63,0x12c07f83f41c80d4067832418a0b7057828012208401e00c005a029), (66,0x65d0e283c01c00c005d82bc13c09d04882000e206102080fc060019), (68,0xcba1c50a083e01e00e006782000e204f02080c0052019), (78,0x65d0e283801800a804001c40c004101c00c005a028)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89000ac1084002b0023000ac1074002b0369000ac1064002b072d000ac0d8c002b0053000ac02f4002b00f7000ac0054016f00a9005bc02dc018700bf0061c16e401870b670061c2d7c018700b10461402fe02920bde805bc3194016f0007005bc000c016f0011005bc0884016f0403005bc1004016f06ef005bc08dc016f03ed005bc0fc4016f09fb005bc0224016f0023005bc0da4016f0421005bc1074016f0419005bc1cb4016f0363005bc014c016f00bd005bc08d4016f00f7005bc0054016f00a9005bc1aa4016f0107005bc016c016f017f005bc10d4016f0125005bc35ec016f05b3005bc022c016f092f005bc0274016f00b7005fc0824017f098306bc402de086a00b78497802de024a00b784fd802de1a3a00b784e2802de02da00b785f0802de05de00b78414802de0fde02ea804ec07e4013b048b004ec211c013b0695004ec05b41209008b820e8022e0832008b83968022e06c6008b86328022e0e52008b83998022e0e820cfc8044c1004011304030044c0884011302350044c1d3c011308d90044c129c011306190044c182c011306290044c17940113047d0044c02a4011304370044c21fc01130ddd0044c28a40113025d0044c03e411150023821a8008e13f60023811a8008e18ca002382108008e083a0023820c8008e0b76002383968008e028e002382bf8008e06c6002384158008e0e4e002385b78008e0b6a002381a48008e00a60023802d8008e017a0023807b8008e002a002380548008e1a3e002383548008e15e6002386a78008e0b5e002382b28008e19760442800ac11c4002b080b000ac1154002b093b000ac1334002b047d000ac2f24002b0ddf000ac0b94002b07a3000ac120c002b00bf03c44004600060011821a80046000e001184fd800461af6001183f68004608460011820f80046046e0011811a8004618ca001180078004615e200118004800460022001581078005607f60015800a8008e0eda002383108008e162a002380118022606d20089802980226017a008984668022606e6008980448022e084a008b86a18022e0c02008b836f8022e084e008b81358022e0492008b80648022e0bae08948044c3194011300030044c0044011303fb0044c08dc01130d7b0044c001c011304350044c003c011300150044c2c54011301a90044c166c011309310044c10840113041d0044c10640113072d0044c0224011708b50045c262c0117020906914022608420089820e802260832008983968022618ca008983f68022608460089820f80226046e008986bd80226000e0089821a80226001e00898578802260012008980088022607f60089800a802260046008981b48022600a60089805e8022600c20089802e8022600b20089800180226162a008980d4802260b3600898107802261262008980928022613f60089811a802260e520089805a802260ace008985cf802260bfe0089867b802260b660089801d802260412008984fc80226008a008986b580226075e0089849c80226173200898564802260a3e008980ed802261baa008981e18022612560089809f8055a00770421001dc107400770419001dc1cb400770435001dc001c007709fb001dc340c00770d0902da4008e057a002382d68008e049a0023843180a92002b0435000ac0044002b01a9000ac166c002b03fb000ac083c002b0237000ac35ec002b0007000ac0024002b07ed000ac108c002b041f000ac003c002b0af1000ac24c4002b0003000ac27ec002b041b000ac07c4002b0c65000ac008c002b0369000ac014c002b0015001dc109400770427001dc00ec011300890045c22d40117098b0045c082401170d1d0045c34a40cb50089805480226084a0089821380226046a0089807b8022611920089807e80226017a0089802f802260fda0089821180226083e008985788022608360089863280226008e0089822c802260f1e008980448022e0cbe008b864a8022e0ab6008b86b28022e086e008b81308022e0bf606448023c1cb4008f07290023c346c008f0c950023c1794008f055b0023c02c4086d003b8632800ee06d2003b8029800ee01ee003b85b080272002b0007000ac27ec002b0235000ac3194002b07ed000ac108c002b041f000ac08dc002b0d7b000ac10d4002b000f000ac2bc4002b0023000ac0da4002b0053000ac03dc002b08c9000ac0184002b005f000ac0044002b01a9000ac166c002b03fb000ac083c002b0931000ac000c002b0203000ac1084002b041d000ac1064002b05b9000ac1cb4002b0835000ac17fc002b0015001dc1ca4007708b5001dc262c00770727001dc082400770747001dc347400770b7b06b84005618ca001581b48005600a60015802f80056106a0015811a8005601ee0015846480056017a0015800a800ee0152003b805a800ee0ab6003b8058800ee086e003b817f800ee0bf6003b829c800ee0a76003b845781df2002b0471000ac3194002b0369000ac014c002b005f000ac20d4002b034d000ac08d4002b00f7000ac2324002b00fd000ac0184002b005d000ac10d4002b02f5000ac2dec002b0455000ac0bdc002b093b000ac0314002b0671000ac3544002b0869000ac155c002b04b9000ac1b64002b008b000ac186c002b07a5000ac320c002b001502a14008e086a002380088008e03520023811b8008e1af6002380038008e0012002383f68008e08460023820f8008e001e002385788008e1262002380018008e13f6002386328008e08b6002382dd8008e0b5a002383968008e083a002382108008e0112002381ff8008e00a6002381048008e1162002385498008e1bae0023808f8008e010a0d5e8008c08dc00230d7b0008c001c002304350008c0024002307ed0008c108c0023041f0008c003c00230af10008c000c002309fb0008c08d400230c650008c008c0023076d0008c18840023003b0008c0da4002300530008c0184002300bd0008c0044008f04250023c1b74008f0d430023c109c008f04430023c0994008f02490023c175c0e21) (ReplayFast.packedGroup 3 0x2b3000ac1154002b06e3000ac24ec002b05e5000ac223c002b00f7000ac0ffc002b0053000ac1d64002b0209000ac081c002b036b000ac3584002b0905000ac012408610011800180046000e001184fd80046046e0011863280046002200158201800560802001583778005608e2001582fa80056002a002383b68008e0c42002385118008e102a002383a78008e15420023851c8008e06ca002382108008e0bae0023820e8008e0832002383968008e0162002382ad8008e017a002380298008e040e002381b48008e13da002382dd8008e028e0772800ac08dc002b0011000ac0fc4002b03ed000ac1bbc002b0401000ac100c002b0221000ac000c002b0435000ac001c002b09fb000ac3194002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0f0058c324c01630ab70058c177c016306190058c16240163042f0058c0de40163047d0058c117c016307430058c175408610023811a8008e01ee002384648008e0df2002380398008e0c32047c800ac16ec002b041d000ac1084002b0425000ac109c002b0471000ac1fb4002b0423000ac107c002b045b000ac10d4002b0c65000ac182c002b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2350058c03dc016308c90058c1aa4016301070058c01740163022d0058c1fb4016304230058c325401630ca30058c0fe40163055b0058c1c9c016302170058c02b40163) (ReplayFast.packedGroup 0 0x58c31940163041d0058c1084016300a90058c02f401630d1b0058c17940163))))))
def a17 : List (Nat × Nat) := [(8,0x38a0f807803501800980488200082030), (10,0x38a0f007203801a80c00560280100078038818009e04101c00c0058029), (17,0x381997438a1410700330190080038813c060020), (29,0x357997038a141078038018009e04c0244100070030810407c030), (35,0x65d2e807142c00f80700278130080030814009e020), (68,0x197438a0f80728380130080038813c060020), (69,0x6af31a05041c00c005b027813004f0228104078030), (78,0x35797402e011c06a033c15e0a004f8210100071032018409e04d01800b4040019), (88,0x17e4ba01c50a083e41e00e006a02000e2061027812008203c01c00c003e019), (95,0x1ca0c505b82bc152091)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad82dc802b60e5a00ad841a802b60bfe00ad85bd802b6015a00c3845a8030e1bae00c383938030e1ae207468056c0fec015b005f0056c1084015b041d0056c1064015b072d0056c20d4015b02f50056c24ec015b09fb0056c08d4015b00f70056c2324015b020f0056c17fc015b04710056c1154015b0d510056c2dec015b005d0056c0164015b03690056c10d4015b01a90056c166c015b008b0056c33dc015b03bb0056c02b4018702090061c27e401870d590061c2b14018703af0061c24e4018709430061c1af401870dd50589402b6084200ad820e802b6083200ad8107802b60bfe00ad85bd802b60e5a00ad81b4802b607f600ad811a802b61a2600ad8137802b6023e00ad8675833ca002b0435000ac00e4002b01a9000ac166c002b07ed000ac108c002b041f000ac08dc002b0d7b000ac001c002b000f000ac2bc4002b0009000ac24c4002b0011000ac08b4002b0003000ac27ec002b05bb000ac16b4002b045b000ac1074002b00150056c1cb4015b04210056c02b4018708b10061c2a4c018708b50061c047c018700850688402b6083a00ad8210802b6086a00ad8632802b600a600ad805e802b6016e00ad8394802b6192a00ad82b3802c2007307ed001cc108c0073041f001cc08dc00730d7b001cc001c00730435001cc003c00730af1001cc24c400730011001cc000c007309fb001cc08d400730c65001cc030c00730369001cc014c00730061001cc02f4007300f7001cc00e4015b04250056c109c015b00950056c02a4015b00230056c082c015b04d50056c06ac015b00c90056c1164015b072d0056c02b41a3500c9805480326119200c9804880326018a04428056c02f4015b02350056c3194015b09fb0056c02a4015b06a90056c03dc015b08c90056c041c015b005b0056c0da4015b07ed0056c108c015b041f0056c08dc015b05b90056c1164015b00b10056c1ca4015b0dd70056c0274015b02090056c058c015b016d0056c059c015b028b0056c0a24015b06950056c0a44015b08290056c291c08bd0023837c8008e004604a6804ac1094012b0427004ac11c4012b060b004ac202c012b0455004ac24ec1a8100398003800e613f60039811a800e618ca003983f6800e608460039820f800e6046e003986bd800e6086a00398007800e615e200398061800e606d200398029800e601ee00398464800e6017a00398030800e600be00398498800e608420039820e800e60832003982dc800e60e5a003981a6800e6106a0039804a800e6015200398354800e6018a00398048800e60b7a00398221800e60b5e003980d5800e6007200ad86eb802b6041200ad80b6802b602ce00ad8611802b6105200ad82d9802b6178200ad82cb802b6086200ad818981df2007300c3001cc0da400730421001cc08dc00730d7b001cc001c00730435001cc003c0073041d001cc16e400730c65001cc1fb400730423001cc107c00730af1001cc014c0073005f001cc10640073072d001cc20d4007309fb001cc03dc00730235001cc232400730095001cc02a4007300c5001cc0184007300bd001cc024400730443001cc16bc007300390056c1354015b05bd0056c1aa4015b01070056c000c015b07290056c022c015b00b50056c156c015b00ad0064c0324019b042b0066c35d4019b0d5b0066c1c9c019b01170066c3444019b0d5d04fc403260b7a00c981b4803260bca00c986a880326085e00c9849d8032600fe00c981c980326062600c9834a81d0a0123048b0048c02440e2100c58253803160c320d50804ac08dc012b0d7b004ac001c012b0435004ac003c012b0421004ac1074012b05b9004ac3194012b07ed004ac108c012b041f004ac2bc4012b00c3004ac0da4012b0053004ac017c012b0419004ac1cb4012b0835004ac0d34012b09fb004ac08d4012b00f7004ac2324012b0061004ac24c4012b0003004ac080c012b00a5004ac06ac012b00950062c375c018b016d0062c059c018b07470062c215c018b05b30062c18fc018b08850062c165c0909009580618025606d2009580038025613f6009580018025618ca009583f68025608460095820f80256046e009586bd80256086a009580078025615e2009580298025601ee0095820e802560b720095802f8025608320095839680256106a00958052802560072009580d58025609aa009580308025600ba0095800880256024a0095839480256018a009582de8025609160095806a8025601220095804a8032610ae00c98358803260ce600c9849c8032603de00c982d98032617e200c9827a803260c0600c980c580326125600c980cc8250a018b041d0062c1064018b07290062c27ec018b0c650062c1fb4018b04230062c107c018b02370062c10d4018b000f0062c2bc4018b03690062c014c018b00f70062c16e4018b005f0062c1cb4018b08350062c0294018b04d50062c08d4018b08c90062c0184018b00590062c0494018b04710062c202c018b0b7b0062c022c018b04550062c24ec018b0ce90062c1794018b0d510062c11f4018b042f0062c1b64018b007f0062c10c4018b0049069740296046a00a584648029615ca00a581728029605ea00a5823880296014a00c5849d803161aa204548061c1fb4018704230061c107c018702370061c35ec018700070061c10d40187000f0061c2bc4018700090061c24c4018700110061c08b4018700030061c0494018709fb0061c3194018705bb0061c16b40187045b0061c10740187072d0061c1084018700150061c030c018b03ff0062c014c018b02090062c22c4018b0a930062c0214018b013304a24030e13f600c380548030e083a00c382108030e086a00c383f68030e084600c3820f8030e18ca00c3805e8030e1a3600c380118030e041600c3826a8030e035600c3805b8030e0e5200c380588030e116200c385498030e010a0d0c805bc08d4016f00f7005bc2324016f0107005bc02f4016f00a9005bc1094016f0427005bc262c016f0209005bc05b4016f0695005bc2c1c1a99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc384648030e00be00c381078030e1af600c382108030e083a00c3820c8030e0b7200c383968030e106a00c382ff8030e018600cd86ba803360e4e00cd808f80336116a00cd821080336083a00cd820c803360e5a00cd8003803361a2200cd86ae827e20187034d0061c02a4018701050061c03dc018705e50061c35440187093b0061c0e44018703930061c0e54018704610061c1584018701f30061c0d240187042f0061c1c4c0e4d00ad84fd802b6046a00ad8632802b60fda00ad8211802b6083e00ad811b802b6086a00ad8007802b615e200ad81b4802b600a600ad807b802b6119200ad8030802b600be00ad80d4802b6041e00ad8498802b6040600ad804a802b6084200ad820e802b60832) (ReplayFast.packedGroup 2 0xcd821a80336035200cd800180336000e00cd86bd80336046e00cd845a803361bae00cd81048348a016300bd0058c319401630c950058c159c016100c386328030e0fda00c382118030e083e00c385788030e06d200c380298030e017a00c3811a8030e000e00c384fd8030e015200c383548030e01ee))))
def a18 : List (Nat × Nat) := [(10,0xe283c01c80d40600260122080038810406002c), (17,0x197438a1410700330190080038813c060020), (28,0xe283c01c80d4066030013009104001c4082030), (72,0x5c02c012c06782000e2061027813408a03c01800b4052020), (74,0x197438a0e006002000e206002080e006002d), (82,0x38a17007203801980c804001c40c004f02400c005a029), (86,0x1c507c83901c00d4066830015e0a004c0244100071030010406002d), (88,0x1974bf25d00e285041f20f00700350100071030813c08203c01c00c003e019), (91,0x32e87142820f007703801a80d006782bc14009f04202000e206102780c0052020), (97,0x32e07141e00e407003341800a804c0244100071030810406002d), (98,0x1ac42e00e404001c40c805002780c005a029), (100,0x6870b805802580e40678330100071030813c08a03c01800b4052020), (102,0x38a0f0077035019a0c004f82601220800308104060019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57f0019c20ac00670b6f0019c014c006700f70019c00cc00730c8d001cc16e4007304b3001cc242405c900338632800ce08420033820e800ce083200338396800ce06c600338029800ce000e003384fd800ce046a00338045800ce1af20d14800ac000c002b0435000ac001c002b09fb000ac35ec002b07ed000ac108c002b041f000ac08dc002b0235000ac3194002b000f000ac2bc4002b00150019c1db4006706210019c00cc007303fb001cc00e400770369001dc014c007700bd001dc01ac0077003b0034c1cb400d3025f0034c092400d304190034c01a400df041d0037c108400df04250037c109c00df05d70037c1cf400df00790037c01dc10d1003b8001800ee046e003b86bd800ee000e003b821a800ee001e003b800a800ee0066003b801c800ee00d6003b8632800ee0fda003b8211800ee083e003b8578800ee06d2003b8029800ee017a003b8030800ee00ba003b802c800ee0352003b82cd800ee07f6003b8107800ee1262003b8008800ee024a003b84fd800ee046a003b8066800ee1a86003b8210800ee083a003b820c800ee0e52003b805a800ee0ace003b82ff800ee173e003b801d801be19ee006f8045801be0412006f84fc801be0776006f81d7801be1ad6006f849c801be1742006f80e7801be0d7a006f8564801be0ad201528035c319400d707ed0035c108c00d7041f0035c2bc400d703690035c014c00d701050035c018400d7005f0035c016400d703fb0035c35ec00d702370035c08d400d702930035c0bcc00d702650035c0d3400d7006b0037c31dc00df06750037c0d7400df01f30037c0d2400df0c390037c239c00df02730037c303c00df0a6b0037c1c4c00df042f0037c033c0abd00398019800e607f60039800a800e60fda00398211800e6083e0039811b800e61af600398003800e6086a00398007800e615e200398004800e6126200398001800e613f600398632800e6056200398126800e60b5a00398152800e6019a00398057800e604f200398252800e6017a0039805c800e600a6003981ab81baa006700150019c18840067076d0019c1fb4006704230019c107c006702370019c35ec006700070019c10d40067000f0019c2bc4006700090019c0044006700030019c27ec006702350019c3194006700390019c0da4006700530019c0184006700bd0019c028c006700330037c109400df0d430037c1b7400df04270037c110c00df02490037c175c0e2100338051800ce18ca003383f6800ce08460033820f800ce046e003386bd800ce000e0033821a800ce001e00338578800ce13f600338001800ce002200338004800ce002a0033801c800ce06d200338029800ce017a00338030800ce00b6003383b6800ce126200338101800ce046a00338210800ce083a0033820c800ce0b7200338396800ce069a00338019801be00de00b182de802c60e6200b18184802c608e200b1849d802c6088200b18056802c6035600b186eb802c6041200b180b6802c602ce00b183a3802c61a4200b18187802c605b200b185e2802c6089200b181c1802c607020c128056c16f4015b076d0056c28e4015b02e70056c1aa4015b05d702b3401be0eda006f811b801be046a006f8037802b60e2200ad8423802b6118a00ad82eb802b60e4e00ad80b6802b60b9609408019c10840067041d0019c10640067072d0019c08dc00670d7b0019c001c006704350019c003c006705b90019c028c00670c650019c1fb4006704230019c107c00670af10019c27ec006700030019c0044006700090019c0054006700390019c0da4006700530019c02f4006700610019c24c4006702350019c1ca4006700b50019c00cc015b07110056c159c015b02090056c1ccc015b09f90056c0b9c015b06030056c35ac015b092b0056c24e4015b01d903d34028e18ca00a383f68028e084600a3820f8028e046e00a386bd8028e000e00a3821a8028e001e00a385788028e13f600a380018028e002200a380048028e002a00a3801c8028e06d200a380298028e017a00a380308028e0eda00a384988028e0f3600a380928028e040600a3811a8028e171600a385118028e060200a3840c8028e052600a381328028e08aa00a382968028e095a00a380378028e069a00a386a18028e0b5600a382648028e040200a38051802b61bae00ad8104802b602da00ad80b3802b60e8e00ad8191802b605b600ad831b82f12014704210051c1074014704190051c09940147080d0051c01740147076d0051c08d401470c650051c1ca401470a270051c33c401470d3f0051c16cc014702090051c27e4014700490051c0eec014706030051c0ebc0147095d0051c0c8c0147092b0051c1af4014701390051c247c093100398310800e60eda0039821a800e60fda00398211800e6083e0039811b800e6046a00398632800e6056200398126800e60b760039822d800e605520039820e800e600de00398051800e6084200398212800e61a8600398371800e6084e0039805e800e60bae003981ff800e600a600398346800e60412003981b5800e6057e003984bd800e6120a0039802480b02002b07ed000ac108c002b041f000ac08dc002b0d7b000ac001c002b0435000ac003c002b0af1000ac24c4002b0011000ac000c002b09fb000ac106c002b0235000ac3194002b0039000ac083c002b059b000ac06a4002b00150056c0da4015b00530056c02f4015b00f70056c2324015b00ad0058c02a4016300c30058c02c4016f072d005bc1164016f00b70068c031401a3065f0068c180401a300c70068c129401a300790434402c6000600b1811b802c61af600b18003802c6086a00b18007802c6007200b1800a802c6002200b18056802c6018600b184fd802c6015200b1811a802c618ca00b183f6802c6084600b1820f802c615e200b181b4802c600a600b1807b802c6119200b1805e802c600c200b1802f802c6041e00b18004802c6126200b18066802c61aee00b180588034608b200d1806280346106a06008058c02c40e51) (ReplayFast.packedGroup 3 0x41d001cc1064007305bb001cc051c0073057f001cc20ac00730727001cc16d400730349001cc2bcc00730d4f001cc347c00730565001cc16bc00730cbb0221400ce0dde00338238800ce046e003381f8800ce07da00338200800ce080600338110800ce000e003384fd800ce046a00338632800ce0c160033822a800ce1016003383a7800ce127600338210800ce08fa0033820e800ce083200338396800ce06c600338019800e60b76003981b4800e6110a00398029800e605ca0039807b800e610aa0039825c818e2006704210019c1074006704190019c1cb4006703630019c11c4006704550019c001c006709fb0019c202c0067093b0019c11f4006704350019c08dc00670c650019c051c0067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3984fd800e60fda00398211800e6083e0039811b800e618ca0039801c800ee0e5a003b820c800ee08b6003b820e800ee028e003b8210800ee1056003b8011800ee00a6003b85b8800ee191a0af0801cc27ec007300a9001cc10d400730235001cc319400730363001cc014c0073005b001cc02f4007300f7001cc008c007306a9001cc10840073) (ReplayFast.packedGroup 0 0xe6086a))))
def a19 : List (Nat × Nat) := [(10,0x38a0f007203501800980488200082030), (25,0xe283c01ca0e006002601220800388180082030), (28,0x1c507603801980c806002bc14809804882000e206102080f006002c), (86,0xb003c01980c804001c00c204f0260114040019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab003cc03c400f301d7003cc13140879006b811b801ae1af6006b8003801ae024a006b85ca801ae0222006b8084801ae021a006b81fd801ae0806006b82cd801ae1262006b8004801ae00d2006b8007801ae041e006b8305801ae0466006b84fd801ae01ee006b8035801e6084200798212801e60de200798379801e6084e00798238801e6101600798504801e61206007985d5801e608aa0079849d801e61272007984bd801e607e600798225801e6117e007980a1801e6028a00798416801e612560079821f801e6170a007980e1801e6098a007981118251a00d7005f0035c08d400d7041d0035c106400d705b90035c1cb400d708350035c0bdc00d7023f0035c17fc00d702f90035c0bec00d7097b0035c082400d701690035c05b419f90069815a801a605720069815b801a612f60069849c801a60eae08be800ac000c002b0011000ac0444002b060b000ac2e54002b0233000ac10d4002b0007000ac27ec002b0237000ac08d4002b0c65000ac01a4002b0369000ac005400d704010035c1bbc00d700330035c1d3c00d70aa30035c11c400d704210035c33b400d709030035c349400d70d8b0035c27e400d7008b002a40056000e0015821a800560006001580088005600d2001581b48005602220015830580056172a0015811980056024a001584fd800561af6001583f68005608460015820f80056046e00158632800561262001580078005615e20015800a801ae084a006b837c801ae0de2006b8379801ae19f6006b8213801ae0886006b80d5801ae08e2006b8405801ae01aa006b8676801ae1412006b8481801ae11ee006b85d5801ae1a4a006b822a801ae1276006b849c801ae1762006b84bd801ae0baa006b823e801ae105e006b8104801ae1256006b8347801ae00aa006b80e8801ae00ca006b807b801ae09ae006b829e801ae0456006b8060801ae0712006b847680a1a002b0237000ac35ec002b0007000ac10d4002b0003000ac0044002b0233000ac0444002b0109000ac005400d7000f0035c1d9c00d707ed0035c108c00d7041f0035c2bc400d709310035c01a400d703690035c2e5400d70c650035c108400d7006b003cc015400f30209003cc01bc00f301ab003cc375c00f309f9003cc1ccc00f30c69003cc0ebc00f30bcb003cc0c9400f30603003cc0eec00f3092b003cc1dec00f301d7003cc04fc097d006f8551801be1092049e8035c108400d7041d0035c106400d7072d0035c08dc00d70d7b0035c001c00d704350035c003c00d705b90035c1fb400d704230035c107c00d70af10035c24c400d700030035c004400d700690035c0da400d7010d0035c042400d701110035c2e5400d702330035c27ec00d702350035c016400d7005f0035c018400d708350035c01ac00df04d50037c06ac00df006f003cc16f400f30303003cc0c1c00f30305003cc24e400f30d17003cc01fc0115006f81a6801be0842006f820e801be0832006f8396801be06d2006f8003801be086a006f8092801be1af6006f8632801be0ed6006f806a801be0992006f82be801be0d62006f8429801be0402006f8392801be03de006f81a1801be0e4e006f820b801be09ea006f80f6801be0be6006f82a7801be0f8e006f80fe801be092a006f824b801be0cf6006f8104801be0b66006f80b0801be02ce0cf88035c10d400d709310035c08d400d70ae50035c2a8c00d702f70035c24e400d70d170035c2e840115006986bd801a6046600698088801a602120069800a801a60c1600698086801a6172a006984fd801a60fda00698211801a6083e006982dd801a608b600698153801a6056a00698125801a605720069820e801a61272006980e0801a612be00698210801a608ae006983a7801a619f60069868b801a6174200698393801a604ee0069814e801a6002e0858800ac08dc002b0147000ac0024002b0bed000ac1004002b049f000ac0f3414c90011800180046000e001184fd80046046e0011811a8004618ca0011800a80046080600118200800460dde001181f68004607e200118019800460022006983b6801a60c4200698511801a60e9e00698550801a6147200698210801a60bae0069820e801a6083200698396801a600720069801d801a606d200698029801a6017a00698345802b200730c65001cc0dac00730af3001cc02f400a50011800380046002a0011801980046080200118201800460006001184fd8004618ca0011801c800460022006981b4801a6004600528019c1fb4006704230019c107c006702370019c0d7c006703630019c2bc4006705750019c052417bd0011801c8004606d2001180038004613f60011800180046002a00118019800460152001182008004608060011811080046086a0011811a8004618ca0011821080046083a0011820c800460e5a001181b18004600a60011802f8004600c20011805e8004601ee00118008801a60b720069841a801a60122006982d7801a605d200698221801a6127600698253801a608fa0c5e8008c001c002309fb0008c000c002300150008c00cc002300a90008c08d400230c650008c00e4002303690008c10840023041d0008c10640023072d0008c0d8c002300530008c02f4002306a90008c03dc002300590008c016c002302370008c0fc4002303eb0008c05fc002306ef0008c1004002304030008c0884002300110034c10d400d301250034c35ec00d301490034c2f7c00d303bf0034c022c00d3050f0034c24bc00d3009d0034c07b400d30b290034c082400d3016d0034c2f8400d302ef0034c308c00d302e90605400e600060039800a800e600660039811b800e607e2003981f6800e6046a003980bf800e6080200398201800e6086a00398003800e613f6003986bd800e60fda00398211800e6083e00398632800e60072006981b5801a606ce0069801d801a6083a00698210801a608ae00698011801a607fe00698104801a6130200698643801a608b600698549801a6010a072c801dc1064007705bb001dc15fc0e4d) (ReplayFast.packedGroup 4 0x69821a801a6126200698310801a6172a00698119801a60fda00698211801a6083e0069811a801a618ca00698158801a6049a0069811e801a6050600698160801a60b760069822d801a6021600698087801a612720069820e801a60e4a0069815f801a6057a006985d0801a61a2e00698210801a6082e00698424801a612be0069814f801a604f200698371801a60f8e00698104801a611620069837d801a6192e0cf0800ac0044002b0b95000ac000c002b0007000ac10d4002b0125000ac35ec002b07ed000ac108c002b041f000ac08dc002b0c65000ac0444002b0109000ac0434002b00150034c0fec00d304030034c166c00d309310034c003c00d300090034c2bc400d300690035c01ac00f30079003fc0da400a90079811b801e61af600798003801e6024a007985ca801e6022200798084801e6021a007981fd801e60806007982cd801e6126200798004801e600d200798007801e6035200798119801e613f6007983f6801e60412007986eb801e600f2007f8212801fe084e007f8238801fe19da007f8504801fe1756007f856b801fe12720866803cc082400f30403003cc0fec00f30109003cc044400f30b95003cc08cc00f30237003cc108400f309f9003cc107400f30ced003cc35bc00f305b9003cc11c400f30bcb003cc09a400f302fb003cc28f400f30325003cc031c00f305c9003cc20d400f300a7003cc15ec00f3))
def a20 : List (Nat × Nat) := [(8,0x1c507803501800980488200082030), (10,0x1c5078035018009804881c4082030), (25,0x7141ca0af04c0244082039), (28,0xcc064030010006102f01500a004101c00c003a019), (29,0x17e01d80af052024405801c), (52,0x7141e00e407003501800af0560260102070027810406002c), (55,0xe284001c80e006a033c1980c805f01f80f8060)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b0016c0c9c005b057b0016c1dec005b01d70016c15b4005b0d57057140006000e000184fd8000600060001800880006002a000180158000608060001811b800061af60001821a800060012000180348000606d200018007800061262000182cd8000607f600018310800060852000183b680006172a0001811980006024a000183f68000608460001820f80006046a000186328000600c20001803380006017a00018000800b6084a002d8452800b60dba002d867d800b60876002d8213800b6085a002d8238800b60bce002d8330800b619da002d8481800b61756002d8692800b608aa002d849d800b61272002d85d0800b615ae002d842d800b60dbe002d82eb800b60882002d845f800b60116002d80a1800b60136002d822b800b6105a002d820c800b60f1e002d821e800b608be002d8607800b6005a003d81a8800f2000300590000c001c000309fb0000c000c000300110000c00540003002b0000c100c000302370000c35ec000304350000c0024000300690000c0da4000307ed0000c108c0003041f0000c003c00030af10000c06a40003059b0000c0fec00030b950000c08cc000302350000c3194000304210000c1074000304190000c16e40003072d0000c0d340003006b0000c042c000300770000c0bf4000303270000c02bc00030001003cc1bac00f30097003cc07cc0e25007783f6801de08460077820f801de046e0077821a801de001e00778578801de1262007784fd801de046a0077803b801e602da0dd6803bc108400ef041d003bc106400ef007f003bc02d40e51006b802f801ae00b2006b8498801ae05e6006b8191801ae0002006b849c801ae1742006b8320801ae0aa2006b816d801ae063e006b803b801ae1a2e006b82c8809fa005700150015c1884005700110015c2e54005702330015c000c005704350015c001c005709fb0015c08dc005702350015c31940057002b0035c100400d706ef0035c00cc00d7074f0035c289400d704710035c108400d70ced0035c240c00d70d250035c16d400d70d8b0035c27e400d703670035c022c00a9002b800a800ae0c42002b8008800ae172a002b8119800ae0006002b821a800ae000e002b84fd800ae1af6002b83f6800ae0846002b820f800ae046e002b8632800ae1262002b8007800ae0012002b8578800ae00d2002b81b4800ae00d6002b8085800ae021e002b8015801e600aa00798104801e600f2009d821280276114a009d821380276085a009d8471802760cc2009d849c8231a00f30209003cc08dc00f30009003cc003c00f30767003cc24c400f30b95003cc08cc00f30421003cc011400f301ab003cc375c00f30733003cc27e400f307cd003cc0ebc00f30bcb003cc0c9c00f30603003cc0eec00f3092b003cc1dec00f301d7003cc04fc097d0045849880116172a004581198011615ca004585128011608e20045849c8011617320045868b8240a005700110015c01ac0057010b0015c001c005709fb0015c000c005700150015c08dc00570d7b0015c10d4005700090015c01a4005703690015c003c005709310015c188400570b950015c08cc005701250015c1fb4005704230015c107c005702350015c016c005700610015c00ac008b04250022c1be4008b06e30022c2294008b0cfb0022c109c008b01ab0022c10b4008b04710022c2814008b06610022c1964008b0ced0022c3494008b09390022c2e84008b0bb10022c0fcc008b008b0022c20bc008b04570022c24ac008b01d10022c2664008b092d0022c065c008b09430022c060c008b018b0022c0624008b07c10022c13d4008b04eb0022c07bc008b03a90022c15dc008b05030022c089c008b021b0022c1534008b078f03cc400ae00c2002b802f800ae000e002b84fd800ae0006002b8008800ae002a002b811b800ae1af6002b821a800ae0012002b8034800ae06d2002b8007800ae1262002b85ca800ae0406002b8210800ae083a002b820c800ae0b72002b8396800ae069a002b803c800ae0356002b8022800ae1a4a002b86eb800ae08e2002b80b6800ae0e8e002b80b3800ae0d86002b82de800ae1746002b816e800ae0992002b833d800ae005604948022c001c008b09fb0022c10d4008b00030022c0044008b00150022c01e4008b04d50022c08dc008b0d7b0022c0024008b00690022c003c008b04210022c1074008b05b90022c0d34008b04190022c1cb4008b00610022c0174008b005b0022c01ac008b03690022c1fb4008b04230022c107c008b0af10022c2e54008b02330022c08d4008b0c650022c1ca4008b00b50022c01fc008b0a090022c0c3c008b0ba30022c211c008b04c90022c33c4008b0cef0022c1c9c008b02010022c16cc008b02090022c27e4008b0045004ec2574013b01390623401fe0842007f820e801fe0832007f8394801fe0e5a007f8032801fe1262007f8632801fe1272007f85cc801fe1742007f83a0801fe0b66007f8477801fe19e2007f8637801fe0f8e007f83928105a00f30421003cc107400f30419003cc1cb400f30931003cc1db400f30b95003cc08cc00f30237003cc08d400f30ae5003cc289400f30471003cc17a400f30939003cc33b400f30d25003cc2e8400f30d79067e401ae000e006b84fd801ae0006006b8008801ae002a006b811b801ae1af6006b821a801ae0012006b8034801ae06d2006b83f6801ae0846006b820f801ae001e006b8578801ae1262006b83b6801ae172a006b8119801ae024a006b8632801ae1716006b8180801ae0526006b8132801ae0646006b822a801ae0a5a006b83b5801ae1272006b8238801ae1742006b8213801ae05b6006b8212801ae00d60079802a801e60412007986eb82a3200d7076d0035c115400d704710035c109c00d704250035c108400d7041d0035c106400d7034d0035c203400d703690035c319400d7005b0035c017400d7005f0035c018400d7067b0035c132400d704950035c320c00d70ca50035c00ac00d705890035c0b8c00d707290035c058c1209) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7290001c051c000708230001c1f5c000707e30001c13dc000707270001c07bc000708ab0001c133c0007040f02da40006086a000180038000613f6000186bd800060fda0001821180006083e0001811b8000618ca000180018000600220001811980006172a0001800a800060c4200018015800060806000182cd8000603520001849880006001e00018004800060ae2000185788000600d2000181b4800060002002d802a800b60412002d86eb800b6005a003d8212800f6114a003d8213800f6085a003d8238800f60cc2003d842482eaa005b02090016c166c005b04030016c2e54005b02330016c1084005b09f90016c1ccc005b04bd0016c35bc005b03af0016c2f2c005b03230016c0eec005b) (ReplayFast.packedGroup 2 0x2b08c9000ac1a54002b048b000ac10c4002b02ef000ac029c16850011811980046046a0011846480046046e001180bd8004602f200118360800461b3200118253800460c32001180f2800460bca00118026810ba000701250001c10840007041d0001c1064000705bb0001c1cb40007))))
def a21 : List (Nat × Nat) := [(0,0xe283c01a80c004c0244082030), (1,0x32e04701dc0dc068033c1900c5057828013c09804a024410802c), (8,0xcba1c50b804041c20d503881b809e030), (10,0x35785c01fc0cc06402000fc071027811406002d), (34,0xcb81c507803901c00d406783301900af04081c008203f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b0015c07f4005705290015c24b4005701cd0015c1ccc005705b30015c23bc0de9001782108005e18ca001784a48005e151a001785688005e149e05b48001c10840007041d0001c03dc0007005d0001c27ec000702030001c295c000705bb0001c07fc0007063b0001c2dac000703b10001c0edc000702270001c16cc00070a670001c00ec000705890001c005c0b69000180038000613f6000186bd80006046e0001811a8000618ca0001821a800060002000381098000e0dfa000380bc8000e02f6000382388000e0006002b83b6800ae0c42002b8360800ae0842002b820e800ae0832002b8396800ae06c6002b80158012614460049851c801260bae004980248014e00a600558676801561a4a005580258015613f200548029c0d8c00a706210029c1b0400a704210029c107400a704190029c08dc00a703d90029c0f7400a702350029c05ec00a701790029c084c00a70c650029c00e400a70053002dc1c9c00b70369002dc208c16ed004980038012613f600498000801260dfa00498109801260006004983b680126046a0049811b8012602f2004980bd801261af600498310801260d820049821080126083a0049820c801260e5a00498015801261446004982eb8012608e2004981ed8012607ae0049821a8012618ca0049805e80126005a004981198012619da00498504801261206004986928012600960049839a8022a005b0a390016c1db4005b068b0056400ae0c42002b8360800ae0842002b820e800ae0832002b837e800ae0eda002b82f3800ae1276002b811a800ae046e002b80bd800ae02f2002b851b800ae174a002b81ec800ae07ae002b8109800ae086a002b8632800ae0e72002b8385800ae035a002b8277800ae0ba6002b8394800ae0466002b810e800ae144a002b84ca800ae0092002b8608800ae07fe002b802e800ae020e002b8324800ae0a7e002b82a2800ae06fe05a68001c0004000706fd0001c11c4000702370001c0f6c000703d70001c10d4000700070001c35ec000707ed0001c31940007002d0001c000c0057002b002dc08cc00b70ced002dc282400b70903002dc349400b7004b002dc1cd400b70699002dc2b5c00a9002b8001800ae1af6002b8003800ae0002002b8016800ae086a002b811a800ae046e002b80be800ae1262002b8570800ae0fda002b8211800ae083e002b8632800ae07fe002b8104800ae1ae6002b8578800ae00a6002b81b4800ae06ce002b8025800ae190e002b82dd800ae1526002b822d800ae083a002b8413800ae0e5a002b8210800ae0d82002b80428182a00070d7b0001c001c000700010001c00b4000706fd0001c11c4000702370001c0f6c000703d70001c10d4000709fb0001c08d4000700030015c08cc00570ced0015c2824005709030015c3494005701110015c012c005707350015c182c0057008b0015c1b040841000380838000e01ee000386bd8000e000e000380008000e005a0003821a8000e046a0003811b8000e02fa000384988000e0dfa000381968000e02f6000380bc8000e15c2000381098000e13f6000381018000e18ca000380118000e1192000382108000e083a0003820c8000e0e5a00038001800ae06d2002b802d800ae0b72002b80a4800ae1ae6002b8104800ae00be002b834a800ae002a002b8304800ae0bc6002b8015801861a62006183a3801860b660061861880186148e0061843781692005700010015c2b84005700070015c10d4005702350015c08dc0057017d0015c24c400570c650015c27ec00570d7b0015c00b40057017b0015c05e4005700230015c10840057041d0015c10640057072d0015c000c005703690015c016c005705b90015c35cc005702090015c041c005706fd0015c03dc0057005f0015c0054005705e30015c084c005706090015c2324005706950015c122c005703630015c022c005707290015c34140057002b0030c08441811005f869a8017e02da008a802dc03dc00b700bd002dc018400b7005f002dc08d400b70835002dc16bc00b700c900524000e18ca000380038000e13f6000386bd8000e0002000380168000e046a0003811b8000e02f6000380bc8000e0046000382108000e083a0003820c8000e0e5a0003821a8000e02fa000384988000e07b2000381ee8000e15c20003837e8000e0426000382dd8000e028e000384118000e130e000383938000e0412000381b58000e007a000380018016e1a3a0d148001c27ec000700f70001c08d4000708c90001c1a5400070c650001c008c000704210001c1074000704190001c16ec000708230001c1c9c0007036b0001c051c0007072d0001c0d8c0007005b0001c10d4000702370001c022c000707290001c000c00cf0d330033c2a6c00cf04c70033c084400cf09090033c31cc00cf00390033c32fc05c9003d80a3800f61182003d86968022a005b04350016c08d4005b02370016c05f4005b09310016c0f64005b03d70016c2b84005b09fb0016c1fb4005b04230016c107c005b0c650016c1ce4005b070b0016c06b4005b05d30016c08cc005b002d001ec0ffc007b0209001ec35cc007b0c8b001ec2bc4007b0053001ec0da4007b05bb001ec116c007b041d001ec1ca4007b0421001ec0124007b06c1001ec10c4007b05e50253400b6046e002d81eb800b6086a002d80d6800b607b2002d8277800b6043a002d84fd800b60e16002d8119800b60ba6002d839c800b6046a002d80be800b61262002d81ee800b602f6002d80bc800b615c2002d837e800b618ca002d802d800b600c2002d807b800b6020e002d8464800b60d2a002d8008800b60842002d8001800b6083a002d81b4800b60916002d820c800b60e5a002d8394800b6002a002d8024800b60e86002d83bb800b60056002d82dc800b6069a002d8484800b6181e002d8606817ba005704210015c1074005704190015c016c005701250015c27ec005702370015c08d4005701490015c312c00570be50015c30ac005707270015c33c4005701ef0015c133c18d9) (ReplayFast.packedGroup 2 0x3820e8000e0832000383968000e0e52000381b18000e0006002b800b800ae02fe002b83e2800ae0056005381148014e0916005380248014e0042005383998014e1afa05b28010c057400430b410010c0edc004306d10010401261b3e004984da80126014e02ea8015c1074005704190015c253c005704e70015c13a4005704050015c08ac0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5e50015c11f400570a29021b4000e02ba000384a78000e03c60003807b8000e00ca0003802e8000e00b2000380a58000e13f60003811b8000e046a000386328000e0842) (ReplayFast.packedGroup 0 0x1c2754000700030015c1be4005704a70015c18640057))))
def a22 : List (Nat × Nat) := [(0,0x7141e00c004c0244082030), (1,0xe285c02820ff07803841a80cc064030417c0b0057828013c09804882000e20640278114082030), (11,0x65c08003fc1c80de06a02f81600af04f0200082030), (16,0x2fc07142e00ff07c03301900c105b82c015e0a004702000e204f02080c005a019), (22,0x6af0b003c01980c804001c00c205e0278114040019), (30,0xd5e6340a083fc1c80e0067830015e0ad04c024410804f0228104078030), (36,0x6b00b803e01980c804001c40dc04f026011406002d), (47,0xd5e6340a083fc1dc0e0067830017e0af054826012204f0228104078030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1800 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1800 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1800 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1800 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1800 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1800 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1800 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1800 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1800 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1800 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1800 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1800 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1800 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1800 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1800 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1800 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1800 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1800 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1800 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1800 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1800 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1800 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1800 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1800 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1800 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1800 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1800 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1800 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1800 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1800 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1800 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1800 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1800 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1800 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1800 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1800 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1800 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1800 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1800 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1800 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1800 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1800 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1800 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1800 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1800 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1800 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1800 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1800 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1800 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1800 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1800 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1800 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1800 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1800 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1800 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1800 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1800 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1800 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1800 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1800 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1800 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1800 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1800 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1800 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1800 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1800 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1800 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1800 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1800 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1800 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1800 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1800 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1800 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1800 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1800 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1800 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1800 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1800 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1800 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1800 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1800 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1800 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1800 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1800 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1800 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1800 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1800 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1800 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1800 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1800 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1800 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1800 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1800 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1800 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1800 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1800 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1800 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1800 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1800 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1800 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1800 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1800 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1800 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1800 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1800 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1800 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1800 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1800 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1800 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1800 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1800 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1800 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1800 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1800 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1800 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1800 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1800 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1800 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1800 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1800 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1800 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1800 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1800 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1800 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1800 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1800 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1800 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1800 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1800 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1800 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1800 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1800 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1800 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1800 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1800 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1800 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1800 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1800 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1800 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1800 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1800 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1800 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1800 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1800 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1800 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1800 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1800 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1800 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1800 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1800 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1800 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1800 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1800 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1800 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1800 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1800 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1800 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1800 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1800 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1800 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1800 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1800 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1800 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1800 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1800 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1800 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1800 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1800 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1800 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1800 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1800 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1800 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1800 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1800 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1800 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1800 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1800 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 1, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<1800 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11329) : outRef i%2≠0 → outRef i/2<1800 ∧ newAt (outRef i/2)=i := by
  by_cases he0_89 : i<5696
  · by_cases he0_44 : i<2816
    · by_cases he0_22 : i<1408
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
        · by_cases he11_16 : i<1024
          · by_cases he11_13 : i<832
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · by_cases he14_15 : i<960
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
          · by_cases he16_19 : i<1216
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
            · by_cases he19_20 : i<1280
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
      · by_cases he22_33 : i<2112
        · by_cases he22_27 : i<1728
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
          · by_cases he27_30 : i<1920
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
        · by_cases he33_38 : i<2432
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
          · by_cases he38_41 : i<2624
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
    · by_cases he44_66 : i<4224
      · by_cases he44_55 : i<3520
        · by_cases he44_49 : i<3136
          · by_cases he44_46 : i<2944
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · by_cases he47_48 : i<3072
                · have h := routePg47 ⟨i-3008,by omega⟩
                  rw [show 3008+(i-3008)=i by omega] at h
                  exact h
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
          · by_cases he49_52 : i<3328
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
        · by_cases he55_60 : i<3840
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
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
          · by_cases he60_63 : i<4032
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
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
      · by_cases he66_77 : i<4928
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
          · by_cases he71_74 : i<4736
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
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · by_cases he75_76 : i<4864
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
                · have h := routePg76 ⟨i-4864,by omega⟩
                  rw [show 4864+(i-4864)=i by omega] at h
                  exact h
        · by_cases he77_83 : i<5312
          · by_cases he77_80 : i<5120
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
          · by_cases he83_86 : i<5504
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
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · by_cases he87_88 : i<5632
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
  · by_cases he89_133 : i<8512
    · by_cases he89_111 : i<7104
      · by_cases he89_100 : i<6400
        · by_cases he89_94 : i<6016
          · by_cases he89_91 : i<5824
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
          · by_cases he94_97 : i<6208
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
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
        · by_cases he100_105 : i<6720
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
          · by_cases he105_108 : i<6912
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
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
      · by_cases he111_122 : i<7808
        · by_cases he111_116 : i<7424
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
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
          · by_cases he116_119 : i<7616
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
        · by_cases he122_127 : i<8128
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
          · by_cases he127_130 : i<8320
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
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
    · by_cases he133_155 : i<9920
      · by_cases he133_144 : i<9216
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
          · by_cases he138_141 : i<9024
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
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
        · by_cases he144_149 : i<9536
          · by_cases he144_146 : i<9344
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · by_cases he147_148 : i<9472
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
          · by_cases he149_152 : i<9728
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
      · by_cases he155_166 : i<10624
        · by_cases he155_160 : i<10240
          · by_cases he155_157 : i<10048
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
              · by_cases he158_159 : i<10176
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
          · by_cases he160_163 : i<10432
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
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
        · by_cases he166_172 : i<11008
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
          · by_cases he172_175 : i<11200
            · by_cases he172_173 : i<11072
              · have h := routePg172 ⟨i-11008,by omega⟩
                rw [show 11008+(i-11008)=i by omega] at h
                exact h
              · by_cases he173_174 : i<11136
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
            · by_cases he175_176 : i<11264
              · have h := routePg175 ⟨i-11200,by omega⟩
                rw [show 11200+(i-11200)=i by omega] at h
                exact h
              · by_cases he176_177 : i<11328
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h
                · have h := routePg177 ⟨i-11328,by omega⟩
                  rw [show 11328+(i-11328)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11329 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11329 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11329 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11329 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11329 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11329 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11329 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11329 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11329 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11329 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11329 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11329 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11329 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11329 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11329 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11329 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11329 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11329 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11329 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11329 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11329 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11329 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11329 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11329 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11329 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11329 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11329 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11329 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 8, newAt (1792+i.val)<11329 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1800) : newAt i<11329 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
