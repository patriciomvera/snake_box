import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xa974f913e48fd83e515ad56d57505f70f28527d698aaaaa8ca9fcca132d4ce4aa2ca174608a34226085821d087caaa2a8aa9691a4aa6aa7ca9653260e9c3a54c7ea5846a421e086919da9eaa57a958cd50e4ccd20838a620bc05ac168c5a207983670d9444b112813f0d5430407501d3 else (if page < 2 then 0xab4eab0aa4ea635b76af6ab4aaafaa12a6253014c1530dba46e993f04fbd3fe6c152f34bbaad1aae2aaeaa46a83a984f453d1ce2438cce2322d88bc22e48b122d2a9016645d61755b976e0db7a6899a23688831e0c75a1e686eaa668ada250631a1f6876ac5aafeab5aaaea9eaa36a80 else 0x67f1a0367c6589964e769961659d9dca5889ffa5929d9e7ff59a96638f8e6b79c966939d866a39a8a7169a126e984e66eb84de0ac82ae00d993a46695e2444910e3da848e4678f49ff78f5e3d388e9fcc6621989665598a665ab00abe6ad5aa56a65abfeaf8ab52a94a991809603aaf7)) else (if page < 4 then 0x8b4196a3d68faa3de8fba8168f8a3f2a06a82aa3aa402a0ca8f2a42a906a44a7b29eda8ba815a0629d5a89a7829e06788a69273f9cfa750a63a747a85e74ca8ae6cf9b6a6d7a56e5afa6665aea66e9e9a79e4b1929a4af92ba97ca64a973a5ca2258512961a4d1a386909a4168fe5bc else (if page < 5 then 0x480d0b23b0cec23b04ebb3ac4eae3a80e9e3a6ce803988e4f2d54b532d3cb4d2d30b3a2cb0ad724ec9092415968a41da12773ddc2769dda37619d6e74f9d2d7495d1b73ddccb720dc6d7139c1b6fa1b066a998f25d795fd53914004cd92f546ed1563d8ce3733b8a7527a05d911c0323 else 0x46e11b7742515068c9a3168c1c5b29d0a7368b09562554954048ce1a5d552d25a4c9e75d749e0453960e583514142b50a405809442444902240436e08341d8074417fad06b3e7525a66593564c5925643590563a5159453513143b50e943950d943550cd43050313954d85344495124d))) else (if page < 9 then (if page < 7 then 0xa07e47e884698ba568fb327ee94904cceb740ed0366a3aa3ea8b2926a85aa1293a69e8a79a923a48a9bca6e1f0a9cba8a59cb648e91d684392366c19f8a4829aea7e18eb6634a29e63098be7d098ba7ce989a39e7d36124842a0f783d20137cb9f227f4dd7e75d1d724cd5d2146e5a54 else (if page < 8 then 0x7c48b5f9aa27688871dfb00e95756e7eb314df9fe29ad8ee295a80164275096425401423d88ee23d001e006c01800849bb5a09466000125872f5b722d79c547025c086ba1d67747406e6a21d9576828d16d69dca76f6b3dacbeb2eacaeb2aaca6b28ac9eb26ac96b2301043bc20365a0 else 0x5655597135854808e83bf0f7c98f09201b980ee73a958e75395a25eb892e8d2a3568d7a80a05783924ec89764c9a3028c7a5021df88367b29ea603aa0d624989528c1a30e1e787721f8860e17f984a9ee7e3c0a9acec1f401766a75c19824a4769209e592f19b45b003291cd2acd23a8)) else (if page < 11 then (if page < 10 then 0x6a29bf6479dbee6fe144732dc2279d7c3b37e45f510e71808054572b0ef47d92652792a47e6c69d09f9a83b69845d19f5e8186002921c340070442c06ea69593860cd7eb0fac274d2d63d943ec1dbce141e7d83640d0e17a5e03ed8779a56612000540e5037107574708ed89a62704fd else 0xacd50f1258111c740c27846c1a764d55cbb0ba666b03647903a69a6d69b9cb1257646a20bd7e3ace66ae1fe42ea02ac3d87341f7724a80aa6fa41569a6c1fa45d895f75dc1f8acf188c9c69bef92adb8d6e2043a091e80f280e24d08d283073e9bf9504dae94e8925a6dd1c555a11468) else (if page < 12 then 0x679c4be36eca190ee44754b5c3c521304af1698dda06e258f28687a36b3440c5fa43741beca37376d80b5b666bb38ba06384cd2fa05e1dba7568ac12d2e470518d4647551257a6210f4158809f14d43b501781490f48507268458012b415879317544f40fa79611b898f21d63734557d else 0x75e6839127e48a24d52c11349c296ef4f4313ec498389971260dc4cc5cd88c2a718f8e226569ba4f269c9e514147081cf82304499a87a05b06656727e4d7dd5cea61b9e4e06d1021c1e1761337534df18a710f445824ddd59ad602443c42d5f4155840492c34574f74981a69e7de5b9d)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x157a58b6dd92f0455c99214f912a12c16b9387c27d2112205432c4351ed5f768f09d6506492aa733689b9338dc9026c1ad1288c9a36ae81137607a6221aa1c227197b698811852f8fa652fc5536e85042a039d5739a0ecd4e78ebe2d80afd2d69cae3b488d242850a238e02649696060 else (if page < 15 then 0x95894a15fbc85d596db8707ee616a05dd9d7534eca3b11c9b3955ca0234c09d62144fa158e6784c155d39b6d5d881625dd68246fa918de5b4958fb972a4ecc2b08b353a8cb502b8145a51513929755e46791e7f678b09007925dd547023cb864610093359796ff9897a309722378c25e else 0x575d5d221e882d7588152a23d5d07071ef6482077a6dc000e555a8ac7669b86379517a84d618978a6b327235adaa84542f031d6014020cb8211c3fe40f926526984973f40ed59b20dde105883f3df07847adc77c0ade480a2f28bb0ff1b9b5578dc326412de128d497129c8a9387996b)) else (if page < 17 then 0xa8967c87c169b497927859e11e2d7bfa99598d9d429cf29a075c2a0fa65a5b2a685fbaa7229d89dfe5aba6c2a0e9b66b3f1dec44ca2d09611e787e742b07e55d6575198e93020774f1d136d2bc7af98c721815e6a532a03a75d9d267d54039a3563d5d60a0e2302054709c3e17b515aa else (if page < 18 then 0xdc0714bb40590e0011988a0c961d999869cd47a17d754e21091e1d8f6dcf25380579538c56c32e9e1c969d5ffa5d8f68a001ec37bb51c281f61029a21b489c79ea892aa7459269ee899ea764776a43ea2bced759c1b4378c1e2e7b8d6867af24959d6a5da7bc257aa5fe4b000d5e2f else 0x5a217cb7b924ee474c8bf4750f4214182eb08b9b57052ded37bdd2a82a990ef76d89aa37a81983ec44bb73d9b8e0f6e0740ca69217e05b239cbd9d6675d9ca673a799673e822674e7329e54f774c198cc993278b57a15d57df1eee5735f116dbd5d9888a848744ab221baab214d51149))) else (if page < 22 then (if page < 20 then 0x1e2dec550558bd3ee9e110440b43925c2d96789e3b5d5d8e7755971fa4f88a72af18ee22e9f9268ba7f86324abf594dcce1e2080a5952891792e21a2461c2239e5d781ba5e1e6774789835449a9dd58c17074432373841c374de397b3583207887b66c9a1ef090e5ba9d616899d6571b else (if page < 21 then 0x91dc6e66725cfc03c4e357c4c50e1259d5f75657b9756d9a08e422559dd04941302570678260b98282754e7089b724df0992a64a1a61dd5372e5d9472e9fdb7b4968c7bce20854f449d9179ced6985b2c6a3d96f5525f5b633883e885cb5d05e9b5523308cb01d01bf1be48001f39652 else 0x5319edf4b7ca1041a1cb89db188b4a14e9c56126ad51b9f597a6e4587a981125a8569a90f24622ab64605f065d101f557c876911122f95cb5731ec901911ed9c863b591859a354743e23aae6a069b0b3b065df7d88557e19fd1ca41eea57c2006052202175b6f7498e54308e50bd96e4)) else (if page < 24 then (if page < 23 then 0x4afc101669dfc538059a8148d5153ed55093f1558a55c92bd4a40fb43f1d96d03615865ee17e4561e8b0403cb0162294c25ac56b05616805973d8da47958d953e9e3462b4b1c69a18b563598d77e11a5c57d91ce4789ef831e4b009634b2b66d125c3cf8b028fc8f4a081d2ad4304ef4 else 0x1ecc7b291555b41f447742a9043676708ab1dd819c0cb01e00ed19e54c1e45c958572c80f675b7715b6467368087721d99765e607102817c373187e61f587999b9ef57b958c2543a591377de3c37b0ce342fcdb15b9d4bd7b9850b369cf4c7bd1d766a65d603fb952c84fa45b0410fed) else (if page < 25 then 0x1bf078254e0b0e7aa5ac71f28ebd4d0d8ac0f943141c30df85f4d5a413215021efa4841eac4a191a47b0153c7c900207b99ff28b81e5479422904a537647d075847bf132d20d47317c41e7079b9db478337087961ddc7b736aa57176a80991f0dc991e5dac81f508891f007c21f047c5 else 0xad087b8965470e1e1d62b3b40073)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xadf2b7cadf1b75adf2b7cadf2b7c92099c19185bdb96beb7c12725c95a126b893407917b319c292d19c4141e460a076b7cadf26e338cc7129204def1e958ff38c88ca1ef009391cc7c31e2de3f1c507e31ee59f21f648b3545ab7cadf06fe030c7921dec88c1f2814e97217330004000 else (if page < 2 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c1286b7c91cab7cadf2b7cadf2b7cadf2b7c128eb7cadf2b7cadf2b7cadf07c5379eb7c38147daadf2b7cadf050fadf2b7cadf04a21ee198c7b256ac23707891fa4719adf07ab9e4eb7c7f6d98938d44c11c42b7c76feb7cadf2b7cadf2b7c else 0xadf2b7cadf2b7cadf2b7c91c6b7cadf2b7cadf2b7cadf2b7c1edc7d422e2b7cadf2b7cadf2b7cadf2b7cadf2b7c225eb7c2302b7c5a0569fadf2b7cadf2b7cadf22382de6b7cadf0098adf2b7cadf249badf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c)) else (if page < 4 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf08ecadf25ac1e65770adf2b7cadf2b7cadf2b7cadf2b7c1eaab7cadf2b7cadf2b7c5d62b7c1e721a7adf2b7cadf2b7cadf050a37eeb7c9d1ab7cadf2b7c7b46b7cadf2b7cadf2b7cadf0e312d56b7c58504faadf2b7cadf2b7cadf2b7c else (if page < 5 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c39d48afadf2b7c2172b7c7b2871189e25ab9b56b7cadf2b7cadf2b7cadf2639adf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf0433adf2b7cadf2b7cadf2b7cadf2b7c else 0xadf2b7c7466b7cadf17d25aae46eadf2b7c5f4c89f14487a4adf2b7cadf2b7cadf07ecadf2b7cadf2b7cadf0494adf2b7c60948de24dccd3adf2b7cadf2b7cadf2b7cadf2b7cadf07d2adf2b7cadf2b7cadf2b7c1282b7c609a5b39268793adf25adadf088e6c16b7cadf2b7cadf2b7c))) else (if page < 9 then (if page < 7 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf00f2adf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else (if page < 8 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c89e6b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf08a0adf2b7cadf2b7cadf2b7cadf2b7c)) else (if page < 11 then (if page < 10 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf226dadf2b7c else 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c) else (if page < 12 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else (if page < 15 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c)) else (if page < 17 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else (if page < 18 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c))) else (if page < 22 then (if page < 20 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else (if page < 21 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c)) else (if page < 24 then (if page < 23 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c) else (if page < 25 then 0xadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7cadf2b7c else 0xadf2b7cadf2b7cadf2b7cadf2b7c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x282111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070020a0030010004101e00e0060020c102080e40638204101f80c70408203f01cff02080fc0770407e03b00fc101f80ec05f0407e03b01bcec25b3b08fcec23b3a05d00f807803b01900a80353a05d01e807c03c01d80c8035ec07e03b00dcdc23f3605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802dc4082031008c101880a40230406202d008c101880bc0232f096cbc23f2f088ef01780ac04f2d094cb423b2d088eb01d80bc057d80bc05600bec05a02b005f602f01680ae52111ce037017809f7017809c00f780a404e007dc05e029013c7c23b1f088c742236c07601d00df601d00d802fb00f80740375c06e017003d701b807c02f100780340133c05e011007cf00f804401f7807c02200f9e011007801e7804401e00bf804401e00b9a01d0088036d00e804401bd008803400bd008803401724052011004c9008802400f48044012007,0xbee0bd80b740b100aac0a480a1909ea09bb098d095f0931090308ed08d708c1085d07f907cb07b5075106ed0689065b062d05ff05d105bb05a5058f0561054b0535051f04f104c40497046a0454042603f903cc039f03890373035d032f030202d502a70279024d021f01f101c401960168013c010e00e100b50089005b002d0000) else (if page < 2 then (0xbc8506f212dbc847ef2111f207702b80dee2161b88506e212db88476e2111de06702780bf781ac09e02fe206f02780bf881bc0ce04fe206f035813fe81b409a02de206d02680b7e81c40da02dfa0710368137c81c40d2029e206903380a6c2141b084bec212db0847ec211db08446f815c09e01fc205f027807fe817409a01dfa06102e80770817409a01de205102680478814409e011c205102780468813c092011a204f02680469e11fa703380dc05e028013c08c00ecf037813c01f9e05f027803f3c0de05f027e781bc0a204fcf02f814409fb40ba04d022ed028813408b740a204d022e9024811401364092045004e902c812408ba40a2049022d142578a06502a8117140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211d,0x980096a0954093e092808fa08e408ce08b808a2088c085e0830080207d407a60778074a071c06ee06c00692067c06660650063a0624060e05e005b205840556052804fa04cc049e04700442042c03c80399036a033b030c02dd02af02810253022501f701c9019b01850156012700f800c9009a0084006e00580042002c00160000) else (0x4041820b1020c041820bf020e082fc142041ff05f82bc13ffe0bf05b827ffc17e0b7057df82dc15e09fff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1ee0bf05bfb02f81700b7059025806dec0be05c02dc14c09601b7b82dc14e097f106082c4153e20c105882b7c41620ad054f883041620aff105882bc153820b105782a7c41620af056d882bc15a0a9b105782b4157d60ad055822fac15e0ad055d782b415608be9054829c113620a90538226bc1520a7043db82bc1520a7e10608284133c20c1050827f8414209f04ce0828413e099bf04f826c12fb609f04d822f841b20a104cd0827c132097b704f825c10fae0b704c825edc13e09904be782bc13e08fa904c822410f020710308106040f2061020c081e40e20418103e81840830207d0388106fe171bf8586fe141bf847efe111be85c6fa161be8506fa11fbe8447e81ec0d603bfe07d03d80eef2161,0xafb0acb0a9b0a6c0a3d0a0e09df09b009810952092308f408c508960867081107bb078c075d072e06ff06d006a106720643061405e505b605870558052904fa04cb049c046d043e040f03e003b103820353032402f502c6029702680239020a01db01ac017d014e01380122010c00f600e000ca00b4009e00880072004400160000))) else (if page < 4 then (0x87003c28016020f10708306020f90788306020fd0708306020fd0788306020fd0788386020ff0708306020ff0788306020ff0788386020ff07c8386020ff07c83c6020ff07e8306020ff07e8386020ff07e83c6020ff07e83e6020ff07d83de020ff07e83effc1f60eb06dff83f41f60dbff07e83ec1d7fe0f707382dffc1f20f705bff83e41ee0d78083c41da0e9ff077833c15fe20ef06782bffc1e20ef057ff83c41de0cffd076833415be20ed06682b7f41e20ed056fe83c41da0cdf1076839415bfa0f10768397c41da0eb056fe83c41da0ebf10748324153f20f107482a7c41d20e7054f883a41ce0c9ff06f833c13ffe0df06d833f841be0cf04fff83841be0cfff070837c1b7fa0e106e836fe41c20d904cf08364192099f906c835c133c20d906b8267c41c20d1066f883841a20cff1068833c19bc20d10678337b81bc0d0067832818c08eeb067832c117d60cf066832f9c1ae0cf063f2831410a045e506a831408baa0cd0628117541920c5022c001820be05e02e01600a0,0xbec0bd70bc20b920b620b320b020ad20aa20a720a420a1209e209b209820952092208f208c2089308640835080607d707a807780749071a06eb06bc068d065e062f060005d105a205730544051504e604b704880459042a03fb03cc039d036e033f031002e102b202830254022501f601a001710142011300e400b5008600570000) else (if page < 5 then (0x1fc0ae05401f805c028f005601c0058023fe07802780fc07000f7e03c013c07c038007be01e009e03c01c003df80e004f01f00c001efc06702780f804e00f70033813c060027007be019009e03c012003dc00c804f018009001ecc064027809804800f7802d813c07001b007bc015809e03800b003de00a804f01c005001efe07c02600fc07800c7f02600fc07300c7f03c013007e0380063e01e009803c01c0031e009803981c0031fc0cc04c01f8098018cc064026009804800c6602a013004c0140063c0158070016004fe013007800c004eb013002c00c004f3c18a0c10278114083c506271408901040fe81f7ec0f7f2079f703bf881c7bc0dfda06deb035f481a7940cbc2061df02fee8177640b3aa055d1028e68137240937e03fb901cd880c6bc05f5a02dab015d480a69c04f4a0259f00fce80766c0372e0179500ac7803e3401b12009,0xa3d09f409b8096f092608dd0894084b080207b90770072706de0695064c060305c7057e053504f904b00467041e03e203a6036a0321030b02f502df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xde067013e9033809fb81a40cf9408a025ea065022ed03281174819408bec0be05bee05700bdf02b805fa815408b6c0275c027540274403201500980480228012080f403be408203982039014c101c80dfa8057a80e7900af2025e4067d80dc067680a404b5808e7011f402a005cc027b009dc0275009d600f005ce017003ce009003f802400f1404a005ed4757e8072dfc07c03c00f80780387e033019007c0260123f81f80b603f01f006dfc0f805b01f80f0036fe07802d80fc07001b7f038016c07e03000dbe01c00b603c018006df00cc05b01e0098036f807802b80f00700177f038015c07e03000bbc01c00ae038018005df00cc05701e009802ef006602b80e004c01770033015c06002600bbf01900ae03e012005df00c805701e009002ee006402b80c004801766032015c04c02400bbc016c0ae03800d805df80f005601f00e002cf005b02b00e00360166402b815804801700b3f81f00a803f01e0051fc0f005401f80e0028,0xb580b370b160af50ad40ab30a920a710a500a2f0a0e09ed09d909c509b1095a0939091808f708d608c208ae089b08880875085508350822080f07f007dd07cb07b907a70787076707470729070806f006d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0x4001f20e506c0314171e20e106082f81780b004cf702f81600af053023b8a0e5066f141ca0c9a0030010004101f00c00411e02780f804001f00d005b8a0cd064e0804401e009002c0418209e03f01e00c001eb002000c205e02e01400416003081780b805802800838a04d024fe83e41ebf60ed075f4839418bd60e5e7072fd836c137f60dd06def83741b7ba0d5062ec835418bb60d5d706af203501980c80628213f417a0adfd06082f70417a0adf905c8266e4152099f906082e704172099c105c82a7e41720b7b905b8266e416e0a9c105c82dfd412bea0a5f505ede8296e414bea0b3b3052de82ceb41520a5d504c82566412a085ab04d822eac11e08bab046822e6c11a08bc7053821f1411a085c504482162c10ff40f2075f6073ee073f606b015fb03681afb819c04fdc0ce047,0x987093d08e7089e087b0858080107aa0787074b06f4069d06460623060105df05bd05a805930571054f052d050b04e904d404bf047604540432041003ee03cc03aa0388036603440322030002de02c902b4029f028a02750260024b0236021401f201d001ae018c016a01480126010400e200cd00ac009800840063004200210000) else (if page < 8 then (0x7883901a80d10678314109698130018f107682dc15e0a9ce05f82dc15fdc0be05802bc15408ecc04e024011a08a04255400500180097004001c40dc06802680c3ab1c0c0e206f032013f761abed807003681a80c804c0165c02c01520a4047821fc41d80e7068033c1600a9a0030010004101e00dc04001fe006f83681ac0ce04f7203501980c8022009002800c004b681c80d4066032008a8a07203501980c80229581c80d4066032008b901680ac05401100480140060025440e405a02b01500251703901680ac0540095140e405a02b015002527011004801400600245c044012005001800909011004801400600251404401200500180094103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a3811bb41c0060d60687067013ad415fc130018e046d906d016b6d1ac41a8054db06af06a0153581a1c19804ceac74107801c3a01c5c1d406aaa808a0420028009a20cba0c802476907e03e00f8078ed60f803c71419c0c0e2830009ddac1fc07eed60fc03e73e38beb0344eae343e8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd54043021000c0048801c409a02f010004401c00ca002000e204101f00f0070020008c041f80f806f833c18009f,0xe830e2d0e080dcc0d9d0d540d0b0cd90c820c360c1e0bc70b7e0b280ac40a7b0a0c09c20978092e08bf0875082b07e10797074d070306b90662063005fe05cc059a05680536050404d204a0046e043c040a03d8039903670328030302e002bd02980273025b0243022b021301fb01e301cb01b3019b0183016b012c00c800570000) else (0x2e008003881b80d00500185c010007103701b00a00308f00f804001f00d005801d2e01f00c005e02a013003a20030010004401c00c0044400a0030010004401c00c8e00f004001d00d00500191c02e00f004001d00d005220050018008002200c0044580ac01e00c005c00dc20b804c82581280888003f41e80dc06682b70017e0ba05b02b813dfc0c005f82e816c0aefe06002fc1740b604f4001c20de06e0340141c00c005082701300908083f01f00f00700302020fe07e03e01c00c08083f81f80f80780302020fe07e03e01e00e0e805c02a414c0a40446502a813408e046022ff01800bd05d02b0139e00c005882b0150090fa06f03701b60ca04d7f83e81ec0ee06f02fa000ff07d03d81dc0bef807003641ac0d40646f02f813e09a04b023bb81600af055029811d0007883b81d80e80587883b81d80e806802c36017009904b02501110007c83d01d00d805c60028413c09c04c0243801800a104f02701210007f83d81dc0de05f4001fe0fa077037817dbc0be050027c12c08ede050027c1340960476f02f814009f04d023bb01780b00568290119d80bc05682a814808cec05e02c015a0aa0524001fa0fa07603738a0c9042d5400f804401e004e807038f00f806e02000f8068022007e406a03200dc0520270090028009e20e505b82bc153c505b80df8a0bb01dc001fe0e106a834019e0c58003841bc0d50680316000f1077039418a0b0eac70307201e40d4069014c001e20ee0760340153c50328136740ba01f00ec07202a00d74037681a80cc064e046b1e4066032018a095,0x120611af1158110110aa10530ffc0fa50f4e0ef70ead0e640e1a0dd10d880d3f0cf50cac0c620c180bce0b840b3b0af20aa90a600a1709ce0984093b08f208a9085f081607cd0783073a06f106a7065d061405cb0582053904f004a7046a0447040803f0038c031d02e102be029b024401fa01b00157010d00ea00930054003c0000))) else (if page < 11 then (if page < 10 then (0x3430320091ac41ac0d402b0152fd02b015002c01470235781680ac054e046af06b81680a9ac019c0ae02700bb8a13a03d00f807803b01b806a6c0b603b00f8070037019001e000f1076034019e0b0057d7e06c03141700a004c8250017c50668217141700a004c825810b4101d80c005a02000e802ef808003e81d00e206b01dc7007802000e8068022005bc02000f207603a01240711002480c00400110070032c007f03e818409e01d008c700b803b010007c03a0148003c41ca0cf06282c3fc1e20e106a833c18bf20f107703b01820a98003c41dc0e806802b72018a0a8048022410d780af05682a411808bfd07883b81d00e1066de010007903981a0071b00c505c0280132085e705c02c01520a40445b82c01520a404c821e000ff07c835416e0999501a805c02c015802a4c06601b00a004e0069600ec05e02d01480322c05601b006002e006f107382dc15a0a9fc07d83a817409bda05d027013608ad605b027812e086c004001840bc05c028010407c0300105d02000f404101f00ec06002000d005700100071037014009204101f00f00538006c02080ec07002f01680900410007d03081780a002000e80500191e03f813c07c02000f80680233a05d01fc0b603e01d80c803b2c02080b405402400e8046f808003e81e80aa04501e58010006102e015c0a0020be02000fa07402d80ec03b0007e83c41dc0e806783363807d030808003a0140067f833c17c09f04d025811d5003801800a204e0260122f808003e81e80e805c01e42009002800c002400c004b002000c205e02c01400416004001840b805802800825803c01800b40540240065e010007903b01d00d003888014004001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c03400e,0x14761451141213d313941355131612b2124e11f71191116e112510ce107710200fc90f720f1b0ec40e7a0e310de80d9e0d550d0c0cc30c790c300be70b9e0b540b0a0ac00a760a2c09f009b40978093c08bf084207c5075506e50681061d05c6056f051804c1046a041303bd0366030f02b80261020a01b3015c010500ae00570000) else (0x757358eb1011eb1009cb00fa07101d80bc05a024eac70303e81c40da066aa811002800c005e02000e80440118d8ba20ae05400dc04f9741e20e106881380918d01820b101700b35883800c15500520110050026000f907a03c01c80d806402e0151c80c805a02b0150098048022804800955022004f02480c004001d008f141e009e038013009001ed6065d0e28130091ab838a04c02470235783b01ac0d40678334118060aa8013f906482c01520a404ccb00d804d01e00c005a024008f4035785f80fe07d032015009e04101df3e376fc83c41c20cf05782a6aa04400a004d01780a4040011aa8049008802801355009e0110078012aa04400a004f02280c004001100676a35781a80cc064e806282e01600ad05482166c0b601f00e006e026009d54017804401e004d5e0e003001680ac05488013c08a0300168080022005f907883b81a00cd05682a62004f02480c0040011003cb809e03e01d80c005e02d013702357804f811abc0e710028013c060029010004400fda8e077e04001fc0e604f01f7883a019e0cd05782b75881680ac0548003e41c20de06e0340133c08d5e07f02f815009fc08d5e06102f815009f7e8ba212c05602a00fa04d01e00c00191002780c00400110060023fc1fa0f906c02de3c05e01f00ec04001f00e805a000e106f03601a00c004f0260121e00c004001d00d005002200e0060023f41f20e80708360171ab838a065d620d702d01531b02d815c0360176890660132fc02b00597e0150028d5c0ce0276db06d016b1a02d806d8d015c02e,0x11cf11b7119f1187113010e4107110250fd90f9a0f750f360ec50e490de30d8c0d4d0d1b0ca80c900c470be30b630b4b0b020a9c0a5d0a1e09ab096c091608bf0880083407d0077a072306bf069a0675061105f905af0566053404dd0491044503c5036e033202ce025d01e2019901740142010300de00b90094006f004a00250000)) else (if page < 12 then (0x1f80f907083301920c104c81068208003881b8092045018008002200ec005d010407603801900c005401f00ec001e40ec07403400f806e032013005a480f006002d01500900400110070033e814009a03001000740280110076001e40e206e028010407c03c014ee01f00ec06002f016809001c00c9701b809e03e01b80bc05201188013c092041014808002200eaa81100278114060020008803ef811c04001f40b603b0100076aa038415209904b007402a006ff07083041780b8058027e6c0b602080ec06e02600b4b00d8030016809003a011f006601c00b405602a01323805c01d808003e01d0065f80fe07d037017808203b8e00ec04001d00a00440171c03e813404001d00a00478a13603b010407603700b47c10007d02d80ec04001dbe02000fe07d03a01b00777804001f40f205802b80dfd81dc0e7067832416e0a9be02000fa06c02a8077e41e20b00548290111d60cd05802b414808b9601f40ca03001680aa5803001680a803a005e7e0fe07e01f80f9cfc1fc0f003f01c2e9027813001e00c55507002600c0018f106482b4152099aaa0fc05701f005d5541fc0ae03f00bb9f83f01e007c03855507f02a00fc028fd07d03c41c20cde06023c004001b808203e01e00e006002f015003aaa04b80dc06701f00ec06002f00700130010006e02080f806002f013008001d4007803001000740340140088038019c80d406401b80bc04e0120050012800f006002000e806802200e002f102480e005202401000440191e02f00f807602000f807401d0007d03a016c07602000e80525c07103580f8076030017803a2004f02480c0052020008803a5003801800a404c011002ec03201700a805002641280900427802d813007002080e6e008003e81c40d004f01800b70010007103701b009e04d02080f80600208003841820bc05c02c015e09fd6206102f815009ff20de06b833c1920b704b6b107801c35881a80cc064b802000e2068033818409e030,0x1681161e15a0152314a6142a13bb134b12dc1278121411ae114a10e4108e10370fe00f8a0f330edc0e850e2e0dd70d800d290cd20c7c0c320be90ba00b560b0c0acd0a8e0a4f0a1009d409950956091708d8089c088407fa077a06fd0681061205a3054104dd047a041603b2035b02eb02a2023e01b40150011100bb009600640000) else (0x6b1039c001fa0f907b036017110027813406002000e804401d0007c83d01e20c905c0266740ba01f00f007602a009dc010007903881b80a0030014de02e00f807602000f807402800edd81c502d015a000e106a833c18a0a0027f02357817c0a804f00fc780c204f01f008003e01a0077d027813406002d010007402200ebe02000fa074036013403b0007d03d01e40ec06c03400f00717c04001f40ca05c02280f23c03e010007c02600ebc02000fa079034015c071ab838a05102780475707141ab40060010407c03c01b80c00417e01d80aa0460104062011e284d80be05702080ec06fac0cba1c50660323c41dc0eb074034015a0a98003c41ca0d006282c31a030417e0360176ae0e2815758197438a065d6065d0e2814409e011d6065d0e285c022008003881b80a002f010007402200ed5c1c5072f383241600af0548290111ac0cba1c5002ff835c17c0b805b82c8132036d6065d0e282171b02d815c04101f80eef008003e81e40d005801c68833418a0bc05802b4149e20ee072834018a0b0e805c02c015a0a90444700b802000e8068019ac0cba1c502af14180051007e5c05d02b815802bd6207f037819005f6e0a004f8264110085d6065d0e2835758817c0a804f00fce817406f03580f807803b0196b10b002000c2054027812408a02000eff83e417c0b805b82c812c0369b02d80de06701f00e006e0329401bc0ce03801800a40492c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03bb802000e206502801140616004001840aa0500228083ab1c0c2e008003e81c40dc05001800a65006502280e00600290137d03881b80a004902080f8052020e807302e016c0b005702a4149f20e506282e016c0b005702a7141700b605802b8152085d5e0fe03881bc0c804f,0x149b1483143913d5137e132712c31254122211cb117f111b10ac10550fe50f8e0f440eed0eae0e890e250dcc0d750d360ce00c960c570c320c000bb40b000adb0a850a5309f009be0972091b08c5087c083307e907b707870748070906c0068e064f05eb056b050804a4044d03f6035c030502ae022e01d70168010500a2004c0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x97019c09e03e01800bc05200eee070834019e0ca06302bc13fc507f83e409dd00dda07103501a40537e8ba20ac05400963804d01d808003e01d00a4b807c030017808c01d8d8ba212805b02a00d00300178092200500248104052020008803afc08003f81e80f204f01f00dec007d03081780b004100eca006e02f01480900220089601c409a03c01680a4023dc0c105802bc15409f0474e817407a01f00f00760238003e81d00e206b01d80c005a00cd6065d2aa071418008002080e006001d008e282e01600a905302178a0f605c02dc1640a604b70307801c38a04d002d04100079038819c06e030014f0303901a80cc0648003fc1fa0f4076036c179960ba04e026f2e04e817407301f00f003e01ded46af2aa04b80e406e03200f8076030017803800955008a01d008803400d10024810405a01d008803a740ba01f00f007602300d4700aa04501d808003e01d8003fc1f40ee06f02dfe81e40e206102480e004001d96010405a02a0148074023dac1fc0fc06001b80bc04101f00dc060011d6065d0e28396fd02b015004101880470017e06102a81078a0f007281c0098048ed46af2aa04b80e406402780f80760300178013b51abc0de06402780bf0010006102a814008a04101f00c0041d58e0606f032013c05fd58e0614e06701b80c805e028013c05602700775635783c00fe06f032013f2e87142c00e004001780aa0208003fc1f20f406c02df58840418207e038555056027805801eaaa0fe04f01f803d5541f80ac03e00b2aa838013c06000f5d004c0062aa82b813002e00c55507f02600fc018aaa0fe07001f80c174013c01efe07e03e4180011ba05a70115d22d4808ae9169c13c02200f5d2088027013005002080c002200e00470835418209ff807803901900b805802a4148088,0x1488142413c113911345130612af126511f2118e112a10d3107c10250fcf0f780f080e7b0e320ddb0db60d930d2f0cf00c990c6a0c040b5d0b110aba0a630a0c09c209600909087c084a07fe07c2077806de0692061505c9052f04d60470042603e703a80369032a02eb02c602870248020901e401a80183015e011f009f00700000) else (if page < 15 then (0x4001fc0e106a831414009ebf01fc0fa06102780ec05f7c04001fc0fa06502280eee007903881b00c2029008fb02dc15e09f04380db5783f80c205f02a013e5006801780a4022007fd07582c015e0ad0527f83f41f60f907882df9f83f81f007e03c73f07c03c00f0070e820f804f01e003d5541e009e038007aaa83c01c0070030555054027805001ed5e0e00398182020f90788047ab1c0caa812e037019007c03b01800bc01c004e0617e07202000fe07d03301900bc04f01f4780bc037010007c03400e9701fc09e03e01800bc05400ecd05e02c015a0aa054ce817407f03e80f80760320155f80560240082031fd07c83d81e20a9c680ae0480104063e20b80548298148088ff07e83841bc0d006682832f87140830007d03a01b009a02000e8050023f20f107083781a00a004cf141fc0fd07d03e41e20ee070835019e09004255507e02a00f8028fc07c83c01820410180082aa83f01c007c03055507e02780f801eba00c105080780315541900980240062aa832013c04800f5d22aa83c013007000c5550540260050018c6c55507802b80e002eaaa0e0057018005d5541c00ac03000b3e41e20e106a033c1920a0af04f823c1099e09f0478212000ff072035019e0be05bf702f815e0ad05482381095f8aaa012cf057823c109140860426362e883b813208e04200d805c02c0147f839c1bc0d806b831812dfa0fa07603701600ad0466f036c16e0a004f8238117b40bf05d028413809bd6214103e81e40d806802a01075887141f206102f8152fc08003f81e80dc05701f7f83e81f20ee06f02faf008003c81940b004501c7d03c81c40c205e026808003b80080028010407c030010004401c008,0x1363130c12b5125e120711be1172112810df1096105710180fd90f9a0f5b0f1c0eea0eba0e200d930d3c0cd80c8f0c2b0bec0bb00b710b280ad20aad0a3d09e7094f091008ba087b083c07fd07be077f073306f406a80669062a05d405a50576051f04c904a40475045303d3037d032702d10288022201d6017f013600df007d0000) else (0x6360e283c01aa0ae04801040638d815c0ac0480104063d58e0617004001f40f207102680c005e0118003881b80a004d01e00c005a024008f6a35783c00e11c01d808003e01d0088016000fd07d035418a0bcbf00a8048010406397438a0e502af2033c17c0b705802bc1098d81e20c105880b80511c02e013407602000f807402397438a0e5067013a740ba02d01580a803e01e00ec03401200500180097004001c40ca04f02280c2000ff07703901bc0d4067831c17ddac2000ee07203781a80be03f01e3f81e0070030817c0a804fb001f40e206102c013c04001d97033c0a204f01f00c005e026e7072033c1600af05682a4117d80b005682a8119dc0e406082c015e0a904f8238109da8e826afcba1c507001a80cc060cba1c507c01c40d406903301338b1ac0cba1c507271415c085026012005d55023c05e02780ec06e02000f80440097809b02d810007903a015c07c03801b80cb811abc2c00d404001f40c2054027812408a0209d03b81d80eb06502e807c03c01d80dc03555025c12803280f807603701800bc052011ba01f00ec06002d015008003a01a00670232e87142c008003e81840bc0500105f410007d03c81c408203f01700b40536104001f40e8061026811404001d00a6e02800f807602f016808003a0110076001fc0f206e02f01040780370105d008003fc1f20ee072035017c01e8003fc1fa0f907703781ae0c5054df023808003e814409a0450100076f811c04001f40d804d010007401900071034013407803001680a40237408003d010407603701780b40415502c205e01f00ec03e01d008f7037817c0b0057828013e0848f01fc09e03b010007c03a011c004001a008202d0148080011fe0fd07c83901b60c005b0266000ff07e83b81c80de06a02fa000ff07c83b81c80de06a02fb901800b405402000e8068019c507f03c01c006f030013ee0080038819c09e04901871427406b01d80dc03e01d8e01f40c202000e80680297003c81c40dc05002080a62005002080b403a01100771427407d03580ec06e02f88018409a03000e804401d6003c81840bc0490208046f807d03a01c409a04100edf00fa074038817009a041,0x18d3186d18211794171716e5168e1644160515d3157d153114cd148e13e91392132112ae125811f41190112d10f11081105c10100faa0f6b0f210ea10e160d7c0cf10c640be70b670ae90a6b09ef097f090c089b082a07b9074906d90673061005ac054904e60482041e03bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 17 then (0x1f20f107503a6e816c0b38003c41d00d40678314160084ff070837c1a9c507883841b80d806a0340141fe0ef07202bfc41de0e4057f7039017c0b005782a411c084e406f034019e0ca06302bc109c20df06a033fc41da0b805682a414dd042020c103f01c80e1da0e606682b7c41de0e4067f570397f83c41de0e4ff06f835019ffe0df06a027ffc1de0e4067f141cc0cd05782ac10dfa0e106e835be41c20da06cf7839019e0afdf06a033c13fb40d606a7503981c9f20ea07482a7b41cfe000fa074036013407602000f8074023ac0d0e0fd05802b415401d0088036000ff07d03b81a80cf05f6ec009cb0078030016808c03a0119700f806002f011807c0232803c81c4070030014808e3c05b02780f807602000f80471b174415e0a702080e7b596981c20cf060827809c04101cf883941700b0054829afd17442580ac054013407803001544006002000b80440180079b02d80f205701d80e006e01f8f00f807602000f807402c00ed5e17007c02000e206e0278134060029ff06a033c16e0a004f82132f18d81740ae04f010407f2e037013c07c03001780a8023fe0ef06781040630007f83f41f20e4070833c193c508003fc1fa0f90728386000f907b03a01b1cfc1f80f80780204083820ad05481072f02e816c0ae01980bbc41dc0e706803341600ad054f141e00b6048014409e036f805b0260082039cbc5f905d02d810004101f00e0060026010005b2e87141e00510278047601700b7059829c132088e0465d0e281680ad7408002080f807803b01800a804001f00e8050019c80cc06403141780b805902901098d816c0ae048010406c031,0x12c112921270120c11dd1179114a111b10b8105510260fdd0f910f620f330f1b0eec0ebd0e8e0e5f0e150de60db70d880d590d370d150ce60cce0c510bde0b870b6f0b180ac10a6a0a0609ba094708fe088b083407d0076c06ec0696063d05d9059d053904e204a50459042a03de037b032402e8024e020201ac016d00c900590000) else (if page < 18 then (0x3b515540d4066032008801400600255408f00f807602000f805802200b0026af07c01c40d406903300a75895f825006f035019006002900880280092c01d80c005a029008802fab1c0caa812e05702100c804f01f00ec06002f0026702b813c090047dd005d027012003e01d80c005e02d010006ae807c03b01800bc05a02000e8068023aa0c104f82600c0041fd07a03c41b80c1056cb00d604101800b404801d008eb83141700a004c82172e87141fc0ce03780be000e206e03601a00780300168090019fe0d4060828013e0990470212000ff07703781a80be04d825f2e871410a065cba1c506701fc0de02fed463509702e80dc03e01b80c005e00eed465d0e283380de02fb6037019c0ae03e01c00dc064030017803bb587141fc0fc07c02000dc03b01b806b781a80be050027c13208e04270837c18209fd6213605b01680b204501f00e006e032fd07c83c41c80db0678336800c002080f80600250104001fe0e406a033c1820b7ee06a034019e0be050027c109c80cf05f02c015e0ad0426362e8839019e0be047021005c02c0147e83e41d00e106a033c1920c50447c83901bc0d006783341600ad0548238117fa0f907202bc15a0a9ee07203781a80d0067833411c04e8003c41d80e406802bc15ba80cf05f028013e0990427e83e41c20d40678334133dac2000ff07e83e81f20ee06f02b7e41c20d006683041330007883b81a80d006282c0152084f105f02dc15e0aa054c001f20f107783a018a0b805b02bf581700a004f826c13209604302130017c0b7050027c133fe0f907203841a80cf05f5d007f837c1a801e8003e41ec0de06d03501700b705702a0132036ee07203781a80d0067832411c04eee072030417c0af0568238109dc0e406082f815e0a904702139019e0c105f02bc152084ff07c83901bc0d406082dc06da80cf05f02dc14009f0424001c20d40678324182099e2833c19a0be05b82c015f0007c838419e0cd05072033c1820be05782b4109c80cf05f02bc1540a604ff083741ac0cdf906d0364133abc0e406a033019004400a0030013c41c80be05782a411c084,0x182217af172f16d6164915f2154b150f1482140513bc1373130f12c6127a11fd119a1136110410b810380fec0f620ee20e7f0e500dd00d7a0d230ccc0c690c130b930b230a990a5009e00989093308dd086a082107b0076706f60686063d05e705a8051004a0043d03da0384032102cb0274021d01d3017d012700f800c900560000) else (0x18d8bf210007f83e41dc0df06a030417c036bf02000fe06b02f013c07c03b8003c41c80e106a03141820af05482138a10007e83941c00d405e0272fd174418204101600a32e87141c00510278046fc030408202c0146af07f017c0a804f00feaf08f03800a804f01f00ec04001f00e803aaa011402e00a004dd02aa801f2e87141aa0b705802bc09d1002280c00400110070016000f907883901c20de06a0314140084e4067830416e0b005782135785e02500fc07c02000f806a03200dc060029ba457f060828404401e00c554011f6b08083040fc07cba011c04f027009a03b01000534385801f00cc04001840bc05001000775807141980c8002c001f40f206c02e010407c03001076b07e03e00a004d022810407c03c018008002200ecba1c506603200cbac40fe05f02a013e3803c010007402600ce506282e01600a90445540a082d80a004101d80dc06002000880380150007883b81ca0d0062e282f01740b005702b410bc5040813a000f107703901a00c9062830415bcfc1fc0fc07c0204083dac1f80f804081077683f81e00e004081077683f81f00e004081078a10007e83c41c80d40678324161ac41f00e00408106000f907a035c18e0b8e7e0fe07c03c01020418003c41c80cf066830415b0007f83c41d80d006282c32e02e813c09c040010407c03801900c0054020cb813a05d027813803e01e00c805597017409e02080ff1c16c0a8053fc83c41dc0d00648304161c502700c70415c09002080c7141700b705802bc1520858003c41c80e106a03141820b005782b41097e81580a80480104063c80e106a034419e0c504265d0e2835419c04ebf00c104801040630007f83f01f00e405f02e816c0b0057823a000ff07e03d81dc0ea05f02eb5881e40e206a034eb12e815563c03e017808003e013008f6a3579740aab8d8ba20c105880b80598d8ba20c105882a005c025,0x1599150c14a8142a13c6137a132e12ef12a3121611d711b2115911021084102e0f940f3b0f230ee40e7e0dfe0dbf0d4f0ca80c690c2a0be00b970afd0ab30a5d0a3a09c9097d093e08f208a6083507f607ac0760070906b2061805a50566053704e104be0482042c03a1035502ff02c0028101f601920153012e00d700a500590000)))) else (if page < 22 then (if page < 20 then (0xa082000c205e024811406002d0100074023dc0e406082f815e0a904f821358997827413605d02d815c06f03200f807803801765e0e283f81740ae042810407f0107c830408203001066032c1380900468212aa04d825c12805b01b807c03801b80c005e0290025d22aa833813004e00c7883841bc0c906082665006502280e00600290047f83901a80c105b82bc13e08e020f883901820be05b82bc11c084bf40a804c0104073c507f03941820af04e02400fc03fe7e0ef06782bc0fc070bc02000f206802a8114071ab838a0cc0645d007f03301900c105782700fc03f008dd006c03201820a804a024010801e00c6082bc10a03ff006603200e005102780478a0d5042e5d066032018a055022c001fe0ee07203781a80be05be5e05d02d813c04101fdd00e2830416e08e00f00639c1820be05b82c015e0ad04f821006dabcba057e2aa81a80cc064ba0161028013c08a03c01800b404001d008d540b0833810806e02f014009e0450180080023c80d406783341960be05b821006d0007e83d01cc0dc06282f3601900b705402801320940480213c419e0be05782b415408e8e017007802000e804f58197438a07203501980b4056bf40c104f024008203100f75635781ce3803c016808003a013008ef03501820be04f826411c084ff07703501820be057828013e084020c001f40f204d02080c005a02000e80478a0ea05b82bc14e08a80028013408203e01c00c004001d008803a000fd07c83c41a00c506082bf2f18d438a0fe05d021408203fd601c507281565806c01d80c005e02d0066b107e03e01c004101f00ec06002a01000772e02e815c0ac04f027007c030010003358850410007d03c81a00a803b01c008003b0007f83f01f00e405f02c015e08e0424001fe0fc07c039017c0b0057827c109ac42f817804001fc0fa079030815008203ca080f807603001780b404001d008803800f8d02580c1057010407603901800740230007883901a80cf064831416008e042013b8a0c105b828013e0990477702f81600af05500e0060029012008002200c0047883841820be05e02e015e0a0e284001fe0fb07c03c41c80d405f02e016e0b0057e362fc84001fe0f907703901a80c105f00da000fb07c03c41dc0eb072032017c0b705802bfb59ac42f00ff07d03c41dc0e406a030417c0b70400114082038,0x1ab81a2d19ca192318bd1873182a1783173716ee1697162715c41585151414c81471143f13bf133f131012ba1297124b11e7119b114210c5106c0fdf0f450ed50e7e0e0e0db80d6e0d080caf0c8a0c330bd00b530ad60a8c0a02099e0938090608af082207a2071506970619058c0501048103f6039f02fb029801f3016600ce0000) else (if page < 21 then (0x4001f20f406482a4133ab838a14102780f806002f0100074024011dda0fc0780380102041cba1c506603200d4066e2e6b034387141fa0f1072035010808103201840a805002080ec03e01d00270236c9ac0d0e1c508003f41f20f107201840ba01d8003fc1fa0f907883901b00d406282135784781c0054027810407601f00e803b58197438a110028013c082030014808003a0110075550e283c01aa070aaa1c507f03c01c807e0385d02aa84e817407a01f00f007755438a0f004281c2040fe0418003f41f20e707082b4152094e283941980c105782b41380908003c41d80d0062830415f5502200500278114060027010007402200eaa812f06701b80bc0500278114060020008803bc41c20c105e02e015e0a004ff142000fc07c83c41c80e106a0330182084020f883a81c80b705802a4149e20ea07202e016e0b00548292aa047022004d01e00c005e02000e8068022008bf455507c02b00f002cc6c0ae0540240082031008ff03f41f20f107083241200780380182000fd07c83c41c80d406883141820848003f41c20de068033c19a0998003e41ca0e106282678a10007e83e41e20e1066dd02aa83f01e007c0386af2e815541c0060ba055507e03e00f8078ed45d02aa83800c1f20ee05802bc15a0a9047021e000f907203841a80cf0628280109c0ccba1c50a083e010007d038819007803b01c00de000ff07883901a80cf06282c015a0848003fc1f00ee07203781a80ba05b02c015e09f0475f90a003001740b6040010406197438a14107c0380100050027812006002000e804401d00070835019e0c905002678a0f006603200e0065e283c01aa0700260123901a00cf06082f81600af042013b8a04e024f883901c20de06a033c18208e0270107e41e20cf06283041520410187083141820b604f026410b0007f83b81c80d4067830413c04101fca00e204901c00c005a029008f141820b705782a411dda8d5e5d22aa82600310004502080ec07002f016808000bc504f813b5707140e2051008e5d0e283800e2051008d540a082e816c05002080f807603701900c005a020008803000955028203b01800b405402000e801b581974afc1c50a0812008203c01800bc04001d00a0047819ac4aa81700970440100079038814008a04101f00c005e020008f140c204e02680f803a011c6c5f906f03501820a904f8264108036,0x1b071abd1a3019e4199818a317fc177e16fe1657161815bf1559151a14f81494143013d9134c12b2124f11b7116110fe106410180fbf0f420ec40e600e160dbf0d730d340ce80ca90c460bd50b2e0ab00a0b09a508f1089a085008060796077306f60693063d05bf055b051104c50455043203f303a702d9026601b200d700800000) else (0x32e87141e006f02780bf3c18a0be05b82c015e0a90426b10e283c018008102080a66c0b601f00e006e02300b41010e5d0e283c41a20cf0307f83e41e20e406a033c16e0afd6265d0e285f81980c804001fc0fa06e02780fb5885c0100071037014008a03001680a78a0d504f013009001ed6265d0e285c010a08003c81c40dc04f0184001e20ee072034019a0af054f6b35818d438a101078838418004101f00dc06002fb805b028013c099042eb032e87141fc0fc077038419e0c805d028013e09a04c8213c41c20c905802a4140099d6065d0e283f81c20cf05d02d81600af056828013e09904255409b02d813e09904b821008203b01b80a400936072033c16c0b005782b413e09904b821008203b01beb032e871419e07f03e81e409e04101d80df58197438a0ff07c03c01c20cf05f82d81600ae05682a414009f04ceb032e87142000e106f033c140099bf05e026c0b604001fc0f2056027811407c03b01c00dc03c0188003841bc0cf0668280133ac428208003f81f40bc04f02280f8077e20e106f035418a0a0eac7032e884b815c0ac039019009e03e01d80dc06002f009003800997438a1700780380190080035018009e030cf06282e014009f04d026412c08ec004001dc0ce04101f00f00600290126b006603200a204f008f141e20e505782a013c09002080c78a0ce054027c120041018f703901820af056827c1095f806e01f00b80280097e81e20c105880b00510007f83c41d00d005802b75418a0b8050026412d0007083781a00cd05002679f83f01e00e4070835019e0c50500210102041cba1c507f03f01e00e0030013c07c030cbc55508e02e809804801e008003e01d00a0032aa833013c04c00f72831416e0b005782a6aa833019004c0245550660260098018cba1c5066032000bd00c505c02c0152085ff077039017c0b005782b415208ed5e17e07f03f01e0070032015009e04101dff83f01f40f007703801bc0c005f02dfa083e01c007803070232e871416e0af027010407c03000e8047fc19e0be05782a814c09fd605d12aa044018204f02080c005e020008f0835c14009f04c8222820cf04001c40c2050027813408a03001000471b02d815004101cfc83c41980900308146000fa06102f014007802000e80680290007d03a01c40d806802e0140078030bc05c010007e03e81e40e407103601a80d006602d0150070030017004a380b8050026412c03c01000740340110078027b585e01fc0f804001d00b0037,0x1c521c061ba31b4a1af31adf1a931a301996191618cc183f17db173416eb162a15d41513147913c7133a125f11ec112010c9104910000f250e980e280dab0d5f0cee0c970c410bf50ba90b520b090ab20a18099808fe08bf0876083707f807b907700700067305f605b7052a04d4044703fe0366032702de026101e400fe00660000))) else (if page < 24 then (if page < 23 then (0x197438a17007002000e206002780c0053abcba05540a0838013c09c030015009e04501f00f0040004dda0f007203801a80c90600264102041af05682a4132088043cb00e204d01800b405201ddda0f007203801a80cf0668264102041e284781c00d505c028013204f01f008003e00ecba1c507f03e01c80e006a030415e09804702000e204f02080f806197438a14107f03e01c80e006a02000e204f01f00c0041c50a003041600af04c021410004101e00c32e87141f00e5070026010007102780c0041da8cba1c50b803f01f0080038813c0617004001f40e206e0278134061abc2e00f804001f40e204f02680c0053dac2e00fc07c01c409e02d014eb032e87142820fe07c0380100071037013c07c0300106b032e871428208003881b80c205e02800c0041ac438a14107f83841a80d006082800f204e020f4037698d025c0ae037019009e03e01d80c0024004d6065d0e285c01f80f804001c40dc04f0186b10bf05f01a808003f81f40dc064027811407c03c01df6b3811abc2fc0fe07e01b80a804f02080efb59ac0cba1c50b803f01f008003881b809e030ff07e83901c20d406782fb58858010006102c014009e0450107141fc0f006a8338182098040013c08203000c65d0e285f81fc0fc0780390100070037013c07dc507f03c00e006f02780bfb583f81f00c0037017808203c01bf141fc0f80780380180070030015008203c01be5d0e285c01f00d504001c40dc04f0184001fe0f9072831416ffe0e106a834018a0a0c6a1c507f039417404101fdf807202bc1560a701600a32e02e816c04101fe5d0e284001e00e507003381820bc04e01c40820380187f839017c0b705802bc11c084fe07002e813c06002080ff2f02e813c09802080fc03155438a08502601238a0f0070033c15c09f04e020408203fcbc5f905d02b808203fcb80ba057010407fc507e03e01780b805902178a0f004281c0098048e283fc19e0af05682a413e08e018df80e283fc19e0af04f823806202c0145f80e283fc1dc0be05802bc11c02c0147f839019e0b705802bc10955028205e027811407c03c010007c03a01ae283c01c00c0057827c13008e030013c08203e0180062000ff07c83b81c80de06a02bc13fc504c021409804800c6ed07803a81ce0e005482040837e01f20e705b82c015a028cba1c503c01840be04e00ff141aa0c105482600f004101800638a0e505e02e016409c04c65d0e283800be04f00ff6b3961c5c38a13608002d81600af054815c08203b01b805800f97438a0f0072830008203c01c00c00537e8ba21c509604a01580a801e00e0060023cba1c509b02d80b403e01c00dc04601f,0x1e391db91cf81c781c2f1bd81b581ac019e5193118a618191799173516b5164f159b1501146713c01333127f11f211581102108f0ff70f5d0f060e930dfb0d7b0d310ce80c8f0c360bf70b430ae00a8a0a3109f20974092808e90892084807d7075706d7068105f4054204d10487042103c8036f02fe02a7025b018d010d00800000) else (0x6ae2aa0714220080027810407c0380180074023c08d5e5540e2850418009e040010407c03b01c00c003a011fd078838419e09f04ce5c078833c17409f02080fc063c08d5e16004001e40c204f022810403a011d601c5030813807c01e00e80478804101d80740312c03881ac0760300168032e815541fc0f803f01e2c007103081780b8041008d5408f047022006101f00ec06e030010007c03a011ba0555002d5408f047007c03b01b808003e01d008802a20030013808002200c003dd02aa802e440837e09d02000fe07902d80f807803b01b80aa000ff07083401920c50500266000e106a834018a0a004f73f0bc03f81f80f804001f80ec04901c7c03801a80c805b82801320940447f83c41ca0c506082c015f97438a10007c83d01aa0b703f65d0e2833819004ee046ed07e03e01c0081020c001fa0f907883b81d00e406802df2e87141f20f107283501a00cf03f76b07c83c41dc0e406f035017c07e03c65d0e283c41aa0b805481f80f1f20f4078836016c0b005702a41491f060020008203e01e007403400ccba1c509401a8070030014809000bac0d5e65d0e285f82c00fe07e03801920a8040019009e03e014008003babcaaa17e07f03f01c80e004001900c005402780fb5785f81c80e004001fc0fa064030015009e03ed5e17e072038010007f03e81900c005a02a013c07df00e9072032018e0a8f107683501900c50568212000f106a034019e0c505802a41099781e20e406082c015e09e047010407fdacd6065d2fd174438a14107e03e01580a804000f0061fe0f107203501820be05b827f57997438a16007f02000f206102a013c0980490100077c41c80c105b82bc11c084d6216007c038010005e028008003b740aaa13606f02d814009f04700f807003700dcb809e03e01800bc047974aa81c508f021409e03e010007c03b97438a0fe03c81dc0b4037d5e0fe037819009e02fff07883841a00cf06282c0152084cba1c508f03c41c20cf05802b40be04f01f008003e01d0077142820cf02780f807803b01800bc04001f00ee5d0e283f80be04f00fff83c41c80e106783141600ad0425d02aa81cef008003c81d80e2057024eaf2e815541e0070e285041ca0e004f02700c004f01f00f004197438a0fe07c03c01c00ce06082000fc0710260104061a20cd06282c015e0ad045ff83841a80d00668304140099e0465d2e8071418009e04e02000a804101f00f006002200265d2e807142820e004f02700c005402780f8078020,0x1c631bc91b081abf1a5919cc1966192918d21886182f1788176316d6167f165a164515ba155614ff147f140f13b91353131412bb124a11d7115710f1108110100f9d0eb50e0e0d740ccd0c840c2e0bbd0b3d0a890a260972091c08a9080f07c5074506ec06a00630056f04d7048b041b03f6039f036002d5022101cb016800a70000)) else (if page < 25 then (0xcb85540e2830416e0a904f020008203e01d80c005a01d00a0047811abccba5540e2813c08203e01d80c003e01d008e5d0e283c01aa0c103c010406174038a0de06a030416e09f04c80d8031c506082dc15e09f04c8212aa871419c0c10270132aa07142820ce06082000f807102080f807601d008eaf32e9740aaa1c506782f813206000f76a32e9744aaa1c50b8033c17c08e04001c40dc050026010405c02cd5e65c2aa8300174099030010407f7101f80f0076030016809004001d00a00332e87142c00c004001c40de0640308130040009a0830010007102080ec05a01d00c00472e1554274136097038419e0ba04c810407c03b018008c03bdace066362fc85f817e0af04f82000e406e032017807c03bcba1c50b803841aa0c005001c40dc030cf06002000e2061027812408a04101f004401dc0ccba5d02aa87142e013a04001c40a004f02600f807803b01876a357955438a0c0040018408203e01800740230007f83e419e0c505f02dc1335500a004f022810407e03b01c80c005a01d008d002080fc07603901800b403a0110076783141700b705782b41520a404ceaf2aa07142820c004c82000e206102080ec05c01d008cb80e204f01f00c005e02600776a357955038a1700970440132080038813c08203e01d80740234105d01c80a804f01f00f007602000f807402200e00500180099e0c004001840a004f026810407c03000e80478a10007f83f41dc0de05f02df58197438a10007f83f419e0bed625d22aa847823809e027811407c03b0100074023abcaaa11e08e038013c060027811407c03b0100074023dacd5e65d2aa87142fc10107e83c41c80e004001900c005402780f8076011d6065d2e8871422010007e83c41c80c0028010406001d008803b819974ba05550e284e82380f106780f807803b0100077811bb4cba1c5080035018209902700f803a011ed455507801c381197438a0c0040018408203e0180074023c0cd6065d0e2847c1c00ce04001fc0e406002f014009e03e011004801dc504f026408203f01d80c405197038a0ff05d027c08203f01880b0051d00e046af0bf03c010007f03201780a804f01f00ef811ac0cba1c50b002000c205e028008003a011ed66af32e87142c010107e83c4100061027808003a0118003fc1c80de06a02dc15fc08d5e5540e2850410004101f00ec06001f00e8046380ba040017c0b604101f00ec06001f00ef6b3579978cba5540e285041fa0f1070030413c06002700f807602000e8046aa050419e04f02280f807803b018008003e01d008e5d2aa07142820fd078830013c099030010407c03b0180074023ac4aa8141027811407c03c01d808003e01d8003c41820bc05c02bc14009fed60f1072035018209f03f01f2fc155025c0c103f813c08203e01d80c005e00e00265d2aa07142200fd060827c0e006002080c003a011d620fd067827c13207003065d31b155038a14107e83c418209e038018409c03e01d808003a011cba1c5067030409c04ced670235787142c00fd06082e0100061027810403a011bf055408803041380500278114082030008e5d2aa07142820fd06082e0100061027810406001d008eb032e955038a110027810406001d008f023579974aa81c5040018409e0410180074023ac0cba5540e2844015e08f02080c003a011,0x25b424e6243f23d92359230222b6220f218f20b420411fb61f1c1e9e1ddd1d1c1c9c1c051b371a9d1a39199f192318b317ff179b16cd1601156a150614a013f913451250118210ce103410020f750e8d0e290da90d020c680bb40b5d0ab60a2b0936088f07c1073406d0066a05c3051c04c303e8039c02e8025b01a70127008d0000) else (0xeac7032fd17441c80c005602000f206a02080a4040008ba25540e283f41e20c005b82b813e084040010407c03b0180074023c507f83f41e20ee06782dc13ffa099040010407601d00c0046aa04400a004f02280c005202000e8046fc87141820ba04f826408203f01b76a3579748aaa09e00f5d02aa027813805002680ec06002000a0044018004,0x43c038802ad024901e6016600f300a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1608 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11074 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x40000000000000000000080000000000000000000000000000000000000000000000000000000000000000040000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000001000010000000000102000400000000020000020100000100
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11075 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11075 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11075 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11075 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11075 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11075 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11075 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11075 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11075 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11075 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11075 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11075 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11075 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11075 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11075 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11075 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11075 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11075 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11075 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11075 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11075 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11075 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11075 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11075 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11075 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 8, refAt (1600+i.val)<11075 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1608) : refAt i<11075 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11075, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1608) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11075, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1608
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f381ca807ce191201f3834b807ce071601f3857b807ce071e01f381c9807ce074601f380df807ce00a601f381ba807ce00fe01f38044807ce01e601f380f1807ce078a01f381c8807ce18ce01f381e1807ce069601f3808a807ce01fe01f38046807ce011601f3805e807ce074a01f38170807ce03e6025785528095e06e20257839a8095e04ae025b82568096e016206ee812bc0dc404af0735012bc13ac04af0379012bc1a5c04af038b012bc0e3c04af0393012bc0e5c04af0399012bc1d1c04af0395012bc0e4404af038d012bc285404af03a5012bc0f1404af0127012bc0f0c04af034b012bc083c04af03a3012bc092c04af0249012bc0f0404af08c1012bc053c04af0255012bc1d5404af08bb012bc05e404af03c7012bc085c04af080f012bc0e9c04af0693012bc2f7c04af0ad3012bc2e7c171d01f3834b807ce049201f382a4807ce190e01f382b2807ce040601f38003807ce001201f381e0807ce162a01f3826780eb203c7024900f1c1f8c03c700bd00f1c08f403c7001900f1c2bfc03c70c4f00f1c166403c7047f00f1c191403c702fd02c1406fe17e601bf81d2806fe074601bf8644806fe0d2e01bf81c5806fe071e01bf81c9806fe072e01bf81cc806fe0e8e01bf81ca806fe072201bf8125806fe049201bf8170806fe041a01bf85f0806fe037e01e382048078e012a01e380f1807ce043a01f38026807ce00a201f38027807ce078a01f381e0807ce078601f38093807ce04aa01f381f3807ce164601f381e3807ce0db201f382c2807ce04b601f383fb807ce04be01f38292807ce0d7201f38431807ce0d4e01f3845d82d1a03c703a300f1c02dc03c7000d00f1c0d9c03c703a500f1c1a5c03c7074700f1c0e5403c7039100f1c0e3403c7024b00f1c092403c702e100f1c2bdc03c7037500f1c312403c7008100f1c01fc03c7008700f1c252c03c7067b00f1c152403c7071d00f1c006403c7073100f1c1cd403c705bb00f1c0eec03c7069500f1c0ddc03c7018300f1c07cc03c7068900f1c24d403c702cb00f1c055403c701510418406fe17e601bf81d2806fe074601bf8644806fe0d2e01bf81c5806fe071e01bf81c9806fe072e01bf81cc806fe0e8e01bf81ca806fe072201bf81c6806fe049601bf8124806fe15ee01bf812b806fe06ea01bf80f1806fe00fe01bf806a806fe022a01bf850a806fe0e6201bf8552806fe06e201bf81bc806fe037e048380ca8120e0e6a048384328120e011e048380488120e0906049b800c8126e0d2a049b82528126e0816049b845b8126e093604ab8397812ae078604ab811a812ae000a079e8252c0e5c094b03990252c07cc094b0c29061f41216074a04858124812160496048580c28121610a204858275812160e46048581bc8121610ca048580ca8121606e20485820b8121602e604858440812161126048584e18121608be048584378121603e60485852181216176e04cc8241c1a5c09070af70241c17b4090706c70241c137c0907072f0241c0f0c090702030241c0564090703230241c0d2c0855025785f98095e074a025781d18095e19120257834b8095e0716025781c78095e0726025781cb8095e0732025783a38095e072a025781c88095e082a025781258095e05c2025781068095e17c20257857b8095e043a025780268095e00a2025780278095e078a025781e08095e0786025780938095e0646025785918095e0ee20257812a8095e078e0257816d8095e059e0257803c8095e0116025780468095e022a0257812b8120e0a5a048382528120e10c6048381f38120e0db2048382c28120e0762048384038120e0c5a048383248120e0caa0c2c81f3c0c8c07cf077101f3c0d2c07cf024b01f3c072c07cf01c101f3c10ac07cf042701f3c0c4c07cf031901f3c0fd407cf037901f3c065407cf081304264095e04be0257812c8095e0382025781bc8095e032a025781f38213204ab0173012ac04fc04ab0337012ac1b7415f901e385f98078e074a01e381d18078e191201e3834b8078e071601e381c78078e072601e383a38078e072a01e3820a8078e049201e381708078e15ee01e381ba8078e00fe01e380428078e011201e380458078e011a01e382b28078e0bd601e386028078e162a01e384b38078e080601e382bf8078e0b0a01e382978078e04aa01e381e38078e05b601e382088078e03c60257812b8120e0a92048380038251a04af03a1012bc0e9404af03a3012bc1a5c04af038b012bc0e3c04af0393012bc2f8404af0af7012bc02ec04af00ab012bc02a404af0975012bc2d1c04af07b3012bc07cc04af0a4b012bc290c04ad01e380e58078e059e01e380f18120e02f2048380d68120e08660483821a8120e04860483811f8120e00be048382788120e004603f28208c1d1c082303950208c0e2c082303c70208c0b6c08230af70208c0924082303a30208c17ac082309670208c0e94082303910208c0f14082308f50208c0bd4082302f30208c0be4082304ab0208c1bc4082303c30208c0564082303230208c0d2c082301c10208c109c0823042b0208c085c082302030208c208c082300ab02a44095617e6025581d28095619120255857b809560746025581ba8095600fe025582b280956162a02558391809560d2e025581c580956071e025581c980956180a025582bf80956080602558124809560bd6025584b380956022a025583a380956072a025581c880956191a0255810d8095602e60255812a81046190e041183c58104607820411820c8230204ab052f012ac0e9404ab01cb012ac322c04ab03a1012ac05cc04ab0417012ac1c8c04ab03a3012ac1a5c04ab038b012ac0e3c04ab0393012ac1d1c04ab0395012ac0e4404ab024b012ac2f8404ab0af7012ac089c04ab00ab012ac02a404ab0975012ac120c04ab0485012ac25f404ab01f3012ac06a404ab0243012ac08fc04ab0945012ac104404ab05af012ac1ddc04ab07ed012ac220404ab0741012ac0954191f03870647c0544191f03a70647c0004191d) (ReplayFast.packedGroup 3 0x4150053c092c014f02490053c0b84014f020d0053c2f84014f0af70053c06fc014f023d0053c014c014f00bd0053c0dd4014f00810053c01fc014f00890053c0234014f00f30053c319c014f03c30053c078c014f03c50053c049c014f01f30053c0894014f03670053c0034014f00950053c3124014f067b0053c252c014f046f0053c1524014f0b190053c02c4014f071d0053c0804014f07350053c06a4014f03f10053c1634014f03bb0053c108c014f01830053c08d4014f02390053c029c0347068900d1c0ed4034708bf00d1c18bc034705ad00d1c1b8c0347082900d1c082c0347002500d1c0ee40347024300d1c0f04034701a3012bc113404af014f012bc27d40e2501f385f9807ce0e8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19381248064e05c20193857b8064e06ea019380408064e00fe019380418064e183e019383618064e0cf6019383d08064e0902019385528064e12de019383498064e045e019380c981d22014f0bf30053c0e94014f03a30053c3224014f06970053c0e2c014f038f0053c0e4c014f03970053c0e64014f07470053c0e54014f03910053c0e34014f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19381c88064e071a019380538064e0b7a0193800b8064e0042019381068064e17c20193821c8064e074a0193834b8064e0716019381c78064e0726019381cb8064e0732) (ReplayFast.packedGroup 0 0x64e17e6019381d18064e1912019383a38064e072a))))))
def a0 : List (Nat × Nat) := [(83,0x1fa0c004f820008203e01d8074030011), (201,0x1fa0c0040010407c03b0180074030011), (241,0x197438a170097044010007102780f8076030017808003a011), (298,0x33c18a0b705802bc15209f), (499,0x38a0fd078833c1600af05682a4138090), (520,0x1d58e065d12aa071425c12808803f41e20c005b02b810804101f00ec060011), (578,0x7141fa0f1066830016e0af04f8270130090)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69700afc0e2c02bf012d00afc0f1402bf00a700afc0e4402bf038d00afc092c02bf02e100afc083402bf0be100afc2bdc02bf015f00f0c1cc403c301e100f2c0f1c03cb02db00f2c01f403cb008100f2c021403cb008700f2c079404b3032b012cc0cf404b30257012cc0f0c04b30b03012cc26cc04b30689012cc0eec0e39025780ab8095e03ea025781a48095e03820257852f8095e0856025782138095e0c6a025781898095e063203f480f2c029c03cb015700f2c07d403cb034900f2c322403cb0c1900f2c162c03cb01a302dd40786014e01e185f9807860e8e01e181ca80786191201e1834b80786071601e1809680786078a01e181c880786071a01e180af807860e6201e180ab8078603ea01e181a48078605c201e1857b80786066a01e1860c807860b1601e182dd80786034601e1803e8078616da01e184f3807860e4a0a1680d1c32240347069700d1c0e2c0347038f00d1c0e4c0347039700d1c0e6403470bf300d1c1d1c0347039500d1c0e440347038d00d1c285403470a1100d1c083c034700a700d1c1054034702e100d1c2bdc0347008100d1c0234034700d500d1c302c034705ad00d1c257c0347071d00d1c15ec034709b300d1c252c0347067700d1c0f0c0347021704224057e1422015f81c58057e071e015f81c98057e0e8e015f81ca8057e0492015f81708057e15ee015f80d18057e078e015f816d8057e00fa015f803f8057e01aa015f80af80786182601e1860280786068201e1811880786017601e18307807860b120ba680d1c0e2c0347038f00d1c0e4c0347074700d1c0e540347039100d1c092c034702e100d1c2bdc0347033500d1c057c0347007d00d1c279c0347083700d1c054c03470a1700d1c1b740e49012d8053804b617e6012d8124804b60496012d8508804b6049a012d8644804b60d2e012d8122804b60e8e012d81ca804b60722012d8170804b615ee012d800c804b6025a01a3805e8068e01ce01a383da8068e12ee01a3810a8068e05ba01a380ee8068e18e6007c8096c2fcc025b0a110096c0064025b00a70096c0d24025b0c890096c1a5c025b038b0096c0e3c025b03930096c0e5c025b03990096c0914025b07470096c0e54025b03910096c0e34025b04150096c092c025b02e10096c0834025b0af70096c068c025b0a150096c1cc4025b01f50096c0774025b02150096c0cf4025b012d00f0c25dc03c3087d00f0c0f1c03c307a700f0c00dc03c30b0b00f0c0b6c03c3024300f0c01f403c307f300f0c022403c30757060b407760e8e01dd81ca80776072201dd81708077615ee01dd83978077613ce01dd803e8077600fe01dd833d807760bda01dd85528077606e2073480d1c28440347038b00d1c0e3c0347039300d1c1d1c0347039500d1c0924034702e100d1c2bdc034701a300eec0f1c03bb02db00eec01f403bb007f00eec035403bb015f00eec304c03bb0c0500eec0d0403bb023100eec02ec03bb060f00eec1624174d01a385088068e003201a381a48068e071601a381c78068e072601a383a38068e072a01a381c88068e05c201a3857b8068e066a01a380af8068e00fa01a381698068e05ba01a384f38068e12ee01a380058068e0be201a3857f8068e03ea012c80afc284402bf007f00afc301c1825012d819a804b602d2012d8508804b60032012d81c5804b6071e012d81c9804b60e8e012d81ca804b60722012d8170804b615ee012d810a804b602ba012d84bb804b60302012d801b804b60276012d84ba804b60f16012d803f804b6007e012d803e804b605a604a28053c3224014f06970053c0e2c014f0bf30053c1d1c014f03950053c0e44014f04150053c092c014f03a50053c029c025b00690096c2cc4025b0b2b0096c0f1c025b012d00afc087402bf005100afc09540781012d85f9804b6074a012d83a3804b6082a012d8644804b6014e012d8598804b60d2e012d81c5804b61656012d8093804b6072a012d8034804b6078e012d8037804b60442012d81d1804b6071e012d81c9804b6072e012d81cc804b60722012d81c6804b60492012d8170804b6041a012d85f0804b615ee012d80d1804b6017a012d80f9804b6142a012d8349804b6039a012d80d6804b6188e012d80f2804b603c2012d80ee804b60b76012d822f804b6074e012d8225804b60862012d816f804b603aa012d80968057e02be0257803b8095e152a025785478095e10b20aa480f9c1d1c03e7039500f9c0e2c03e7006900f9c0f1c03e7041500f9c2cac03e703a500f9c0e8c03e7039100f9c092c03e7024900f9c0b8403e70af700f9c06fc03e7007f00f9c01dc03e709e700f9c315c03e7025500f9c053c078501bf82a4806fe190e01bf8005806fe078201bf81e1806fe029e025480d1c1d1c0347069700d1c0e2c03470b2b00d1c2cc4034703a500d1c0e3c0347039300d1c0e5c0347039900d1c0fb40347055300d1c0e540347039100d1c0e34034709e300d1c068c037f073100dfc322c0d2501a383a38068e0d2e01a381c58068e165601a381c78068e072601a381cb8068e073201a381f68068e0aa601a381d28068e13c601a385988068e024e01a381108068e074601a381ca8068e072201a380d1806fe191601bf84d2806fe167a01bf81d0806fe110201bf8297806fe13ce01bf820181b7a0347069700d1c0e2c0347038f00d1c0e4c0347039700d1c0e64034703ed00d1c1b640347058500d1c097c03470c0300d1c0efc034706b900d1c188c16a1019381d28064e090a0193864580962014f0bf30053c0e94014f03a30053c3224014f06970053c0e2c014f038f0053c0e4c014f03970053c0e64014f07470053c0e54014f03910053c0e34014f02490053c0b84014f020d0053c2f84014f0af70053c029c032705bd00c9c00840327019300d1c08740347005300d1c01340347005100d1c013c034703c500d1c0f04034703c300d1c0f9c034706d900d1c16140347073100d1c1ae40347062d00d1c22ec0347066d00d1c097403470b1b00d1c0b7c00f1) (ReplayFast.packedGroup 3 0x1f781c5807de0e8e01f781ca807de025a01f781e2807de03c201f7803e807de18e601f78043807de010a01f780b6807de069201f7819a807de03ca01f78397807de03ba01f78102807de04b201f78481807de03ce01f782c5807de030201f780d1816ea03cf023d00f3c092403cf024b00f3c093403cf069700f3c0e2c03cf038f00f3c0e4c03cf0af700f3c07dc03cf09f700f3c079c04b70b6b012dc2d3416e102598373809661432025985528096606e2073480f2c0cd403cb024b00f2c054c03cb0a1700f2c246c0e4901e183a380786072a01e181c880786049601e1810f8078605b601e184f380786078e01e180a980786142e01e1848d81c9202bf0bf300afc1d1c02bf039500afc322402bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9b3012cc20fc04b3071d012cc1a24077501f785f9807de048a01f780af807de014e01f78124807de049601f78508807de049a01f78170807de15ee01f78644807de0d2e) (ReplayFast.packedGroup 0 0x1a380538068e02da01a381a48068e191201a382c58068e030201a380d1816ea04b3))))
def a1 : List (Nat × Nat) := [(83,0x7e830010004101d8074030011), (150,0x3f413e08002080f80760300178074030011), (175,0x3f413e080038010407c03b0180074030011), (201,0x38a0fd07883b81800b7057827c13809804801f8098018), (209,0x155428210007e82e01600af04f820008203e01d8074030011), (223,0x2fd1744aa8110067831416e0af04f814009e045018008003a011), (238,0x5550e282a0130080027810407c03000e806002200e), (240,0x2fc87141820af04f8260082039), (242,0x38a0c105b82bc15209f), (243,0x38a10107e830415e09804702000e204f02080f8060018), (249,0xba25540e2830013e098040014008203f01d80c003a011), (251,0x3f416e09f040010407c03b0180074030011), (299,0xfd07883141820af0568290138090), (300,0x2e9155425811c04c00f006002d0100074030011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9781708025e180a009782018025e0afe009782c28025e0a5e009781cf8025e025a009781198025e11ba009783318025e05ea009781798025e012e024583bd80916018602458386809160742024582b68091615ea024581d38091603da024580d68091602720245859f82592025b06ab03ae4029e080600a782978029e021600a781258029e049200a781708029e0cc600a7817a8029e05e600a7804b8029e0ef600a780618029e0e1a00a781d08029e0ada00a781d38029e03da00a780bb83162006b0bf3001ac1d1c006b0395001ac0e44006b038d001ac1054006b024b001ac0924006b020d001ac2bdc006b0245001ac3224006b0697001ac0e2c006b038f001ac0e4c006b0397001ac0e64006b00a7001ac0d24006b015f001ac04b4006b0221001ac01a4006b006b001ac01bc006b0071001ac2cc4006b0b2b001ac0f1c006b09d9001ac0794006b0725001ac0f04006b01a3001ac07d4006b0035012dc285404b70693012dc256c04b7025b012fc240c04bf0901012fc002c04bf059f012fc1cd404bf0377012fc060c13d5025b83928096e0492025b81258096e1422025b81268096e066a025b82f28096e166e0b34801ac2fcc006b0c89001ac029c006b0747001ac0e54006b0391001ac1a5c006b015f001ac04b4006b006f001ac1054006b0b31001ac0e2c006b0b2b001ac01a4006b03c7001ac2764006b0725001ac0834006b01a3001ac07d4006b0a11001ac0e3c006b0393001ac202c006b01e5001ac0f04006b0071001ac01ac006b0221001ac0e34006b0249001ac2f84006b0af7001ac2574006b0689001ac0eec006b0c87001ac00d404b7003f012dc03b404b707e3012dc07dc04b7000b012dc2ddc04b702cd012dc286404b70bf1012dc23dc04b70bc1012dc158404b708f90577407de072201f781c5807de078e01f780f2807de078201f781c7807de072601f781cb807de073201f781e1807de120601f784e5807de03ee025b81bc8298203ef072500fbc0fb403ef0abd00fbc2cd403ef084d00fbc08ec03ef03a100fbc08dc03ef047f00fbc1f440df101f5834b807d6071601f581c7807d6072601f5812f807d60b0a01f5835c807d60c4609ea80d1c1c940347033500d1c0d240347024b00d1c0924034701f500d1c055c03470ba900d1c162c0347018704bc4057e00a2015f8027825da025b00a70096c3224025b06970096c0e2c025b038f0096c0e4c025b0bf30096c1d1c025b03950096c0e44025b038d0096c1054025b024b0096c0b84025b0af70096c04b402bf05bd00afc008402bf015f00d1c0f14034701a300fbc07dc04b70731012dc096c06330383018cc087c063302d5018cc0b6c063302dd018cc279c063303c7018cc25dc06330153018cc2aa40633091b018cc258c06330a17018cc002c063309f1018cc08140633080b02d24096e0d2e025b81c58096e071e025b81c98096e072e025b81c88096e071a025b80408096e010e025b80468096e04b2025b83628096e0786025b84818096e0d12025b81dd8096e0e3a025b82bd8096e1296025b833b8096e042e084480fbc322403ef069700fbc0e2c03ef038f00fbc0e4c03ef039700fbc0e6403ef0bf300fbc1d1c03ef039500fbc0e4403ef038d00fbc029c03ef012d00fbc16f403ef015f00fbc0f1403ef01a300fbc285403ef002100fbc092c03ef02e100fbc2bdc03ef01f500fbc055c03ef01f7012dc01f404b70b6d012dc0b6c04b702df012dc279c04b703c7012dc2c3404b703a7012dc2aa404b70a4904d3407de0d2e01f785f9807de0e8e01f781ca807de072201f781c6807de082a01f78125807de05c201f78106807de17c201f7857b807de010201f78043807de011a01f7812c807de0d8a01f781e1807de0d1201f7812b807de077601f78198807de0e3a01f78475807de045a09ba80d1c00840347038b00d1c0e3c0347039300d1c09140347041500d1c092c0347024900d1c0b8403470af700d1c079c0347007d00d1c02040347008300d1c068c03ef07f500fbc1b0c03ef0c7300fbc108403ef024d00fbc120403ef047b00fbc288c03ef0c2300fbc0bb403ef052900fbc158403ef09a900fbc028c0fd101e780108079e071601e783a38079e072a01e781c88079e082a01e781248079e05c201e7857b8079e05aa01e7816d8079e05ba01e784f38079e078e01e784bb8079e142e01e780058079e0f7a01e781028079e0a2e01e782398079e007201e780158079e12da047a80d1c00840347039700d1c0e640347074700d1c0e540347041500d1c092403470af700d1c02040347007f00d1c020c03470c2500d1c1fd4034706c300d1c14bc034706d900d1c10840347048100d1c11ec0347022f00d1c308c034702ed00d1c14a4034706b900d1c188c03470c0500d1c3004034703bd00d1c303c03470a2106104057e1912015f85f98057e0e8e015f81ca8057e0722015f81c68057e025a015f82de8057e0042015f80538057e0d2e015f81c58057e071e015f81c98057e082a015f81248057e05c2015f857b8057e002a015f84778057e12ee015f816e8057e00fa015f80408057e00fe015f80418057e0112015f83618057e0cc2015f82408057e08f6015f83798057e1846015f81768057e0d12015f82948057e0776015f838e8057e180a015f85118057e0ac2015f84d48057e014607e88096c029c025b0c890096c1a5c025b038b0096c0e3c025b03930096c0e5c025b03990096c0914025b0bf30096c1d1c025b03950096c0e44025b038d0096c092c025b02490096c0b84025b0af70096c2844025b024d0096c04b402bf03c500afc057c034700bd00d1c07840347007d00d1c02040347007f00d1c02140347008700d1c03cc034700ff00d1c31cc0347061100d1c2854034701f700d1c0f1c0347025900d1c25dc0347090300d1c08540347053100d1c07740347020500d1c0044034701e700d1c068c04b70341012dc0e9c04b700d9012dc1e3404b7083b012dc1b5404b704cb012dc038c04b70583012dc18fc1105) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf7012fc0dd404bf0089012fc0e9404bf03a3012fc0ab404bf03b3012fc029c04bf0403012fc15fc11e9025b857b8096e06ea025b803f8096e0bd6025b84b38096e0112025b81708096e05ba025b86438096e0fb2025b80558096e005e025b82d58096e007603f28122c2bdc048b03750122c03cc048b008d0122c0224048b007f0122c0204048b03a50122c0e8c048b07470122c0e54048b02e10122c0e3c048b03c50122c0e4c048b00190122c078c048b06f30122c0e5c048b068b0122c0e64048b03890122c025c048b0b8d0122c1c74048b0c3b029a4025e15ee009781ba8025e00fe009781248025e07460097800c8025e12ce009780798025e0112009780f18025e0216009781d28025e0496) (ReplayFast.packedGroup 2 0x12fc0d0c04bf0af7012fc0dd404bf03a5012fc0e8c04bf024b012fc16e404bf0159012fc13fc04bf025f0166c13ac059b06dd0166c0ab4059b03b30166c084c059b00a70166c100c059b057f0166c1aac0b4d025f80ac8097e0646025f82628097e0b72025f838c8097e04be02cd81bc80b360b8e0a54812fc13fc04bf))))
def a2 : List (Nat × Nat) := [(26,0x3f410004101d8074030011), (75,0x1974aa81c507e030013e099040010407c03b01800bc03a011), (83,0xd621c50a083c419e0b704f826410007d032810407601d), (150,0x3ab1c0caa812e032013c07c03b01800bc01c004), (175,0xbf45d10608104062011), (209,0x1c507e83c41820b7057827c138084), (243,0xba25540e2830415e09802080f8076039018007c03a011), (250,0xe283c01820b7057827c13008e03f01c0082018), (251,0x18d8ba21c50b8030417c0af04f827012008404001f80e205001b00c005c02c), (290,0x17e4ba01c507e030015c09f04c820008203e01d80c003a011), (301,0xaa80cf060020009e04502080f807603001780a403a011), (303,0xaa81c507e03c41800b705702b415209f04c820009804802080f8076030017807401c004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe30160c2e440583096b0160c0924058305610160c3174058307930160c1f0c058305350160c0efc058303e10160c04e405830ba503624039e072e00e781cc8039e07da00e781d28039e035a00e784848039e15ee00e781ba8039e011a00e780408039e05c200e7861d8039e186a00e781df8039e027200e780f682b52008b03a50022c2424008b06b90022c216c008b03970022c0e64008b01ad0022c18ec008b06230022c0b84008b0af70022c0dd4008b008d0022c1054008b0a690022c090c008b020f0022c0204008b01770022c209c008b09d10022c31c4008b07070022c04e4008b0c350022c30ec08b90033857b800ce06ea00338079800ce011a00338045800ce01120033803f800ce0102003381d2800ce07460033820a800ce049200338170800ce003200338379800ce0cf600338345800ce07120033838e800ce058200338173800ce05d200338420800ce13660033833b800ce0a160033801e800ce04be00338284800ce01ce003381a1800ce058600338162800ce072600338281800ce0bc600338022800ce00660331817d80cc60fc6033182fe80cc61392055e817dc2e4405f70863017dc0ec405f70b8d017dc144c080902c3804680b0e05c202c3820a80b0e0cee02c3810b80b0e010202c3857b80b0e129602c3810180b0e058202c3804580b0e03fe02c380ac80b0e072602c383ea80b0e0a0602c3843580b0e042605e28073c0c8c01cf0af70073c0dd401cf008d0073c0b8401cf04150073c022401cf03a30073c006401cf06f30073c1a2c01cf03890073c1c7401cf06770073c085c01cf00810073c252c01cf02030073c210401cf02e90073c0b9c01cf02c30073c0b9401cf02bf0073c01fc01cf067b0073c29a401cf00f30073c0e9401cf03390073c06f401cf02fb0073c02f401cf00e70198c313c066307010198c11fc066302130198c080406630235022a40bee0bbe02fb852080bee14ce02fb853680bee0db202fb81bc80bee020602fb83c780bee077e02fb853580bee027208268162c078c058b06d904034097e0112025f800c8097e0de6025f83458097e0712025f838e8097e058a025f815f8097e00fe025f81248097e15ee025f816e8097e0b2e025f837f8097e0abe025f84e48097e05f2025f817b80f22037b04b900dec0564037b07d500dec06f404bf01b90426407fe05d201ff8173807fe011a01ff8040807fe18760806804bc2bdc012f0375004bc03cc012f008b004bc0224012f007f004bc0e94012f03a3004bc1d1c012f0395004bc0924012f05eb004bc1594012f067b004bc157c012f009700ffc02f403ff07e300ffc313403ff070100ffc11d403ff0a5d00ffc0e7c03ff020100ffc001c03ff06c900ffc313c03ff096d00ffc07fc04bf0c51012fc140404bf07c9012fc1c6404bf0393012fc1c8c04bf0c05012fc100c04bf057f012fc15b404bf03ef012fc04e404bf01a9012fc318404bf0a91012fc11f404bf047f012fc213c04bf0577012fc0bec04bf0711012fc17540a1d0097857b8025e06ea0097803f8025e0746009781248025e0bd60097833d8025e12ce009782b28025e011a009781d28025e0e8e009781ca8025e082a009781258025e05c20097804b8097e0a02025f81c98097e180a025f82018097e0b0a025f82978097e073e025f812f80cc6102a0331828780cc605b60331802c80cc60a160331819780cc60a120331864380cc6044e0331805480cc60156033184ba80cc60d760331809c80cc60352033180f680cc617ba0331856880a32065f07c90197c1054065f05b90197c0a34065f0379018c4016600fe005982f58016612ce0059804580166001600598273801660a3e005981f98016612da0059815c8016204bf0af7012fc0dd404bf007f012fc0e8c04bf0501012fc0e4c04bf0c05012fc100c04bf052f012fc159404bf0249012fc17ac04bf067b012fc1f2404bf03a5012fc092c04bf0339012fc04a404bf025f0197c142c065f02ad0197c1424065f0c870197c02a4065f09750197c2b3c065f01390197c0e84065f0ab5041340ab6067202ad83e480ab60b7202ad80ac80ab6064602ad814680ab6098a02ad81bc80ab60e3202ad82e38294a04bf0129012fc0ce404bf03a5012fc1c8c04bf007f012fc2bdc04bf0249012fc0e8c04bf05eb012fc259c04bf024b012fc002c04bf04e7012fc1e2c04bf051f012fc0fcc04bf0975012fc080404bf01ff012fc04e404bf0a91012fc229c158d0097857b8025e06ea0097803f8025e0746009781248025e0bd60097833d8025e0aca009782af8025e07da009782a98025e12ce009782ad8025e0216009780448025e074a0097820a8025e05c20097804b8097e0726025f812d8097e0a12025f81668097e04be02ad82d980ab60fee02ad836c80ab60d6602ad851380ab6164a02ad829980ab610c602ad81d880ab6055a032f842d80cbe0656032f828180cbe0062032f823a80cbe000e09468018c0b6c00630af70018c0dd4006300890018c1f64006300ab0018c00c4065f05ab0197c00ec07e5032b839180cae10a2032b857b80cae06ea032b804080cae0252032b80bb80cae104e032b824b80cae0272032b810580cae077e032b854d80cae0f1e032b8121812ba055b02490156c0e84055b0b490156c1dec16b5025f81918097e0686025f857b8097e06ea025f80858097e01fe025f80468097e0116025f80448097e0102025f81258097e05c2025f82dc8097e02b2025f812f80ab60a0602ad816d80ab6055a032b81ae80cae06c206068156c0b3c055b04150156c21f4055b024b0156c0564055b06030156c13fc055b03230156c0e94055b03a30156c0924055b03190156c0ab4065703b30195c200c0657034d0195c17a4065704030195c15fc0657032f0195c0d4c065708cd0195c14bc0657012d0195c2f140657070501d340c6610ca031980ac80c660646031980ca80c6603860319840980c66109a031980c680c660b8e031983e080c66004603ac8166c142c059b06290166c264c1411) (ReplayFast.packedGroup 3 0x33004bc1a3c012f0021004bc005c012f0c1f004bc1fd4012f06c3004bc20e4012f0373004bc1b14012f0481004bc1984012f096b004bc2e44012f0be3004bc0bb407b10033857b800ce06ea00338085800ce01e60033806a800ce011a00338045800ce0102003381d2800ce0746003383a3800ce072a0033820a800ce05c200338122800ce012e00338484800ce14d20033801980b160b6e02c5828080b16020602c581c980b160b6a02c5831d80b160c8e02c580d680b160e4602c5802280b160a1e02c5816d80b1601ce02c5839680b16058202c5800680b1601b607aa8160c0e5c058303990160c0fb4058309090160c19240583062d0160c188c058304150160c29a4058301050160c2fa40583))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3803f8000e0646000382628000e0252000381a18000e074a000383918000e070e0003838c8000e0006009782438025e0406009780de8025e063a009780a58025e158e009785298025e0272009781bc8025e0d720097830e80a52006703a50019c0e8c006704150019c0924006702e10019c2bdc006703750019c0204006700830019c02340067) (ReplayFast.packedGroup 1 0xe0746000381258000e0492000381568000e0126000382a58000e011e0003805c8000e01aa))))
def a3 : List (Nat × Nat) := [(1,0x32e955038a141078830016e0b005702b415209f04c821010004c017008003a011), (24,0x155019e0c0040014409e04101f00f007603701800bc01c004), (25,0x5d00e283f01800ae04c820008203e01d80c003a011), (34,0x65d2e8155438a0ff07e030016e09f04c820008203e01d80c003a011), (44,0x15502820b6027811407c03b01c00dc064030016808003a011), (115,0x32e9740aaa1c507f83c418009f04c820008203e01d80c003a011), (222,0x1e20b705682a815208c), (255,0x65d2e8155438a141078833c07c03c01d808003a013), (303,0xba05550e285040d404f026010407c03c01800bc052011), (342,0x38a0f105b82b815a0a904c813009002e), (352,0xcba5d02aa87142e016009d04d81bc0b604f826411c08003e81c40a004f02600f807803b01c00dc060020), (353,0x1740aaa1c50a083c419e0b805b02b415204101f00ec03a013), (358,0x1970bf05540a082e815c0ac01f00ec06002f010007402200e), (381,0x3769740aaa1c507801c00d4066), (396,0x2aa04e81e20e406783341740ad054821007c03c01d80dc03a004), (405,0x70237683fc1f80f0077035019e0c005d02dc13e09904202000fa04101f00ec06001d), (407,0xaa81c509d03c419e0ae05682a413204c02400f807803b01b80b803a004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c50075c2bdc01d7004d0075c0dd401d7007f0075c022401d700330075c0f0c01d7010b0075c03fc01d7008d0075c022c01d700810075c006401d7038f0075c0e4c01d7024b0075c092401d703430075c0c8c01d701590075c16e401d700eb0146c0f1c051b06030146c0914051b02db0146c0b3c051b08650146c052c051b04030146c15fc051b052f0146c0e7c051b05e90146c1e24051b08cd0146c070c051b094f0146c274c051b0a790146c1aac051b08d502944070e02b201c380ca8070e0386028d829d80a36087e028d81d380a36046a063680a5c05640297032300a5c2bdc0297004d00a5c0dd40297008900a5c01fc029703a300a5c00640297024b00a5c188c0297064700a5c2ed40297070100a5c11d40297020100a5c080c0297074b00a5c1f540297021300a5c085c08f100eb82dc803ae02b200eb8191803ae068600eb857b803ae009a00eb81ba803ae011200eb803f803ae074600eb800c803ae098a00eb80758052e0b4e014b84118052e0426014b810b8052e0e96014b80de8052e0402014b8101811da01d701590075c0c8c01d703a30075c006401d703a50075c02ac01d700e90075c03ac0297047500a5c29e40297020300a5c0de4029704eb00a5c06f402970a5500a5c052c0e31028b80ac80a2e0646028b81cb80a2e0d72028b81d980a2e0b8e0a548019c00640067004d0019c00dc0067078b0019c02ac1045000381d28000e0746000383a38000e072a000381248000e05c2000385f08000e15ee000380198000e043a000380298000e009a000380288000e149a000383fe8000e0e9a000381e28000e0726000381cb8000e0732000381f68000e0aa60003800180a2e0d1e028b801080a2e002e028b814680a2e0b0a028b839680a2e1016028b83ff80a2e0b66028b836c80a2e0c5a028b833680a2e0f4a028b82ce80a2e1636028b861580a2e1786028b82e980a2e00f2028b81f280a2e0406028b800680a2e09ee028b816f80a2e05160291814b80a460aba0291814f80a46162208668146c0e8c051b00170146c0e94051b02e10146c2bdc051b05b90146c0a3405230291014ac020c052b00b9024040a460e8e029181ca80a4615ee0291803c80a4605be029181f280a46012e050e8146c0e8c051b00170146c092c051b02490146c0b84051b0af70146c0894051b000d0146c0254051b06530146c2f0c051b0621024040636074a018d81d1806360492018d804180636163600b985cc82c2200070be10001c00cc0007074d0001c0e4c000707470001c0e54000707fd0001c2934000703230001c0d0c0007021d0001c0e940007024b0001c02e4000705b90001c000c031b090900c6c1ae4031b062300c6c18ec031b065300c6c2194031b085100c6c0ffc031b072300c6c204c031b084d00c6c171c031b018d0146c1c64051b01910146c0494051b031503a5402e617c200b983a6802e6072600b981cb802e6073200b981f6802e60aa600b983a3802e6072a00b983fe802e6149a00b98191802e6009a00b98029802e6043a00b981d2802e6074600b98170802e615ee00b982c2802e6101600b983ff802e60b6600b9836c802e60c9200b9831d802e60c5a00b98428802e6076a00b98391802e60172028d840080a3605b6028d803c80a360102028d804580a3601aa028d808580a36022a028d82f480a36153a028d840380a360caa028d861580a360536028d809c80a3615aa028d846880a3603d60ad6805cc1c8c017306d9005cc0fb401730553005cc16cc017302e1005cc2bdc01730129005cc131401730719005cc024c01730079005cc0b54017302d7005cc0b7c0173059b005cc0a7c017303b9005cc1a3401730133005cc05dc08890093836c8024e07da009382a98024e0b660093857b8024e0102009380858024e022a009382f48024e153a009381dc8024e02ee009380998125a00070be10001c1d34000703930001c1d1c000703950001c1ff400070a4d0001c0c8c000703430001c01340007021d0001c0e8c000704150001c092c000702490001c0b8400070af70001c16e4000700030049c2004012708150049c180c012702db0049c01e4012700810049c022c0127008d0049c03fc0127010b0049c0454012702450049c024c01730225005cc0d9c01730409005cc025401730653005cc0d3401730293005cc27ec017305d7005cc17a401730af1005cc0b6401730529005cc1f14178d0093806a8024e011a009381cb8024e074a00938049802e2048b035d0122c0d840c0d009381258024e0492009380478024e0126024582dc80916074a024581d180916082a0245818c809160766024581a6809160c3a0245814a809160272024580d482b320173008d005cc16e401730249005cc15840173032f005cc0a4c0173028d005cc100c017302c7005cc0ad401730379005cc06540173052f005cc0f2401730865005cc14ec0173030d01d34000e0e8e000381ca8000e17c2000383fe8000e149a000382dc8000e0e9a000381c98000e009a0003810e8000e074a000381258000e05c20003857b8000e000600b9803c802e605be00b9804b802e606ce00b98148802e60d1a00b980f4802e6168200b98410802e6035a00b98261802e602ee09d0804bc0c8c012f04c5004bc16e4012f03a5004bc092c012f0097005cc2954017300b90122c1c64048b05c70122c0a64048b034d0122c1a34048b01e90261402e6049600b98275802e6062200b982e480a62012f024b004bc0de4012f04d9004bc1d7c0531000380948000e0b72000381a18000e0746000381258000e0492000380408000e00fe0003806a8000e0216000380018025e044a009781b38025e0dae009780068025e016e0097804a8025e0ca6009781498025e0a96009782438025e0bd2009782eb8025e018a009781008025e0a52009781038025e08d60097824f80a3a000700d50001c04a4000703430001c0e8c0007024b0001c0924000702ad0001c023c00070003004bc0c7c012f0311004bc18ec012f046b004bc18740ad9) (ReplayFast.packedGroup 3 0xeb8311803ae0c9200eb831d803ae0b4e00eb8411803ae169600eb829a803ae0a6600eb83b3803ae007600eb801e803ae10b600eb8195803ae0b4603c68053c1d1c014f03950053c000c014f038b0053c0f14014f004d0053c0e8c014f00190053c2bdc014f03750053c01fc014f067b0053c0224014f00850053c020c014f00810053c0e3c014f03930053c0e94014f03910053c0e34014f02490053c03ac014f03c10053c165c014f06ff0053c1584014f04030053c14bc014f039f0053c0a34014f02f30053c0be4014f06f10053c096c014f00a7062140a360afe028d820180a360b06028d835580a36007a08228075c000c01d707470075c0e5401d703910075c0e8c01d703a50075c0e2c01d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x383a38000e072a0003820a8000e0492000381708000e15ee000380018029e071600a781c78029e078a00a781c98029e009a00a7800c8029e072e00a781ba8029e073200a7803f8029e011200a780798029e022a00a785cb8029e07da00a780f18029e12ce00a782a98029e014e00eb82c2803ae15fe00eb82d9803ae0db200eb8602803ae0d72) (ReplayFast.packedGroup 0 0x381d28000e0746))))
def a4 : List (Nat × Nat) := [(1,0x7141f80c0057026410004101f00ec03a011), (25,0x4b82200cf027810407c03b01780b403a011), (73,0x1b64d5e14107e03c019e0b704f825811c08b04001c00c8054027810407601d), (75,0x38a0fc078830016e0b005702b415209903c013005c011), (92,0xcba1c508f03c419e0b0056817c09e03e010007c03a00e), (165,0x1ac0cba1c507883201800b805682a410808002080f805e011), (198,0x1974aa81c50a083c41800b005680f807802000f807403400e), (225,0x3b585e01e20ee067833415a0a904001f40b0038), (290,0x7283141700b605802b81520a4), (325,0x6b032e87141e20b705682a411604c), (326,0xd6212e033019009e03e01d80c005e011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9185978024605c600918054802460156009184ba8024608060091833f80246188600918114802460272009182978024618c608b48047c2bdc011f02e10047c0dd4011f00810047c2fcc011f07470047c0e54011f03910047c00d4011f025b0047c0f0c011f09b30047c0924011f03a30047c029c011f038b0047c0f1c011f02cf0047c0b6c011f00590047c1c74011f03890047c01fc011f000b0047c147c011f00870047c20fc011f053d0047c139c011f04150047c0834011f04510047c21f4011f03a50047c000c011f01cb0047c0454011f038d0047c092c011f02150047c0d0c011f01550047c0a6c011f00170047c02c4011f00130047c02bc011f06870047c0f34011f04910047c088c011f008f0048c0244026b09ff009ac04d4055b04030156c19fc055b056d0156c14bc055b0c630156c04e4055b01a90156c1544055b0b2703d1404d6040a01358100804d60496013581a1804d602aa013584a4804d6072e013581cc804d6074a013580e5804d6022a01358040804d607460135831d804d61102013580bc804d6177a0135809c804d615c601358105804d6026a0a82814dc0e8c05370af7014dc19ec0537078b014dc1b1c05370647014dc2cbc05370403014dc0a6c0a5d025b81d28096e0006025b80e58096e15ee025b81ba8096e00fe025b81d18096e0496025b81248096e04b602ad809380ab601ce02ad860280ab60bd602ad815680b16080602c5807580b160a5e02c5805480b1612ea02c581cf80b16159e02c5809c80b16035202c581d080b16159a02c580bc80b1603da02c5821880b1611be042c8156c0924055b0af70156c0dd4055b007f0156c0e8c055b05eb0156c029c055b00030156c0d0c055900e7812d8039e072e00e781cc8039e15ee00e781ba8039e011a00e7820a8039e05c200e7807380b1614d202c5848280b16074202c5808180e7a055b01550156c1054055b020d0156c1144055b087d0156c2bdc055b03750156c01fc055b03a50156c0e8c055b07470156c0e54055b024b0156c0924055b0c050156c100c055b052f0156c0e7c055b02ad0162c0f1c058b050b0162c1e2c058b02270162c02a4058b09750162c2b3c058b05510162c0e84058b0b2705cd40ab600fe02ad81d180ab6180a02ad820180ab60a5e02ad80aa80ab6082a02ad843e80ab6074a02ad814f80ab612ea02ad814d80ab60aa20b26814fc01fc053f0af7014fc11d4053f000704a340a6e074a029b81d180a6e0496029b811380a6e0152029b805580a6e12ea029b85cd81aea014f0af70053c0dd4014f008d0053c0204014f00030053c0e94014f03a30053c1054014f024b0053c0924014f02e10053c0ce4014f00a7014dc0e4c0537038f014dc0e2c05370295014dc142c05370299014dc1a3c05370017014dc307c053707f5014dc1b0c053706cd014dc25ac05370be3062540a5607160295804380a5600fe0295804080a5600160295827380a5613660295841f80a560a3e0295834580a560402029581c480a5604220295838e80a560ad605088053c2bdc014f03750053c0454014f00830053c01fc014f00810053c000c014f03a50053c0e8c014f07470053c0e54014f03910053c0e34014f024b0053c0924014f03970053c0e64014f00a7014ac0a5405370151014dc0a5c053703c1014dc0a640537029b014fc005c053f00b1014fc17ac053f00af014fc1ce4053f0c43014fc320c053f05db014fc1ae4053f063b014fc2c740741029b81d280a6e0396029b808a80a6e0106029b803f80a6e0102029b81d180a6e0e8e029b81ca80a6e0722029b81c680a6e0496029b812480a6e05c2029b857b80a6e0cf6029b82cb80a6e0ac2029b820180a6e1886029b829780a6e183e029b864380a6e073e029b857680a6e044e029b805480a6e0156029b84ba80a6e0bb6029b831980a6e10da029b81d080a6e03da0c26814cc0544053301cb014cc049c05330173014cc26f40533037b014cc05240533014704d540a5e0672029781918314a052b00a7014ac0ce4052b0af7014ac0dd4052b0087014ac020c052b007f014ac0204052b0003014ac0e94052b03a3014ac1d1c052b0395014ac0e44052b038d014ac092c052b0249014ac0b84052b03c3014ac002c052b04e7014ac26cc052b083f014ac147c052b0201014ac0a54052f0211014bc0f04052f056b014bc310c052f071d014bc191c052f0a6f014bc0e24052f00170343408460396021180aa80846027e0211848d808460e960211838d8084604220297822180a5e042e048a814ac0e8c052b0af7014ac0dd4052b007f014ac1d1c052b0395014ac0e44052b03c3014ac002c052b051f014ac021c052b02e1014ac20fc052b0249014ac14f4052b0081014ac26cc052b00d5014ac0e94052b024b014ac05cc052b08a5014ac04e4052b0975014ac06fc052b078b014ac004c052b00af014ac0f2c052b06a5014ac0a44052b03c1014ac1854052b0005014ac0bd4052b02e3014ac1484052b0c49039d40a4602aa02548053c0e94014f00030053c072c014f025b0053c049c014f01730053c029c052309bd0148c0544052301490148c051c052309ab01bd4096e15ee025b81ba8096e011a025b80408096e074a025b81d18096e082a025b81248096e05c2025b81068096e0d1e025b80108096e183e025b83fa8096e0d86025b83628096e18760b828053c2bdc014f00030053c0dd4014f00830053c0ce4014f00a7012dc0e5c04b70399012dc045404b700d5012dc023404b7007f012dc020404b703a5012dc0e8c04b70249012dc0b8404b70173012dc229404b70139012dc25d404b700eb012dc02c404b705eb012dc02bc04b70905012dc039c04b70c3b012dc1a9416a900eb857b803ae06ea00eb803f803ae074600eb83a3803ae072a00eb81c8803ae0f1600eb8380803ae08ea00eb827d803ae000e00eb82b5803ae12120a6e8053c0e94014f03a30053c092c014f01550053c1064014f02550053c246c014f068f0053c2c74014f00170053c2e540b39) (ReplayFast.packedGroup 3 0x9180008024611d20091817a80246079600918048804d60c560135800b804d60d0e0135809a80a6e0cfe029b82c180a6e0836029b85628015a026b0249009ac1d1c026b0395009ac0e44026b03c3009ac002c026b0af7009ac0dd4026b0087009ac0b84026b03c1009ac1854026b02f5009ac1bdc026b08e9009ac0e8c026b007f009ac147c026b0005009ac0e5c026b0399009ac03fc026b0085009ac0e94026b039b009ac188c026b0561009ac0eac026b0521009ac3124026b073b009ac2584026b01390393402460492009181d18024615ee009181ba8024600fe0091829e80246022a00918041802460102009181d2802460e8e009181ca802460722009181c6802460cf6009183c5802460ac2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5804580016010e0005803f80016010200058001800160746000583a380016072a000581c880016071a000581248001605c20005812d800160716000581e180016078e000580058001609ce000584d9800160a7a0005841f8001605b600058167800160a3e0005802c800160e3a000581c480016011e000581e0800160dee0005830a80016000a) (ReplayFast.packedGroup 0 0x1617e60005801a80016014e0005857b8001606ea))))
def a5 : List (Nat × Nat) := [(2,0x65d0788300158099040010407c03b0180074030011), (83,0x1c507e03c41800b704c820008203e01d80c003a011), (115,0x1974ba05550e283f01e20c004c820008203e01d80c003a011), (117,0xcba5d00e283001580a8040014008203e018007402200e), (264,0x12c078833c18a0b805b82bc15208801e00c005a00c), (328,0x3c419e0c505b82bc15209f), (330,0x2fc05041e20cf06282e016e0af02780f0076030016808003a011), (331,0x33c18a0b705782b4152099), (332,0x7141e20cf05b82bc15a09f), (335,0x15502820b60280104076037018007402200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f80e58023e011a008f80458023e0106008f820a8023e011e01418073805060cee01418330805060a860141810b805060d1e0141810980506024e04428073c001401cf03930073c0e3c01cf038b0073c2e4401cf096b0073c2fcc01cf00350073c029c01cf05030073c0b3c01cf02db0073c2bdc01cf03750073c023401cf008b0073c022401cf03a50073c0e8c01cf04150073c092401cf02e10073c1c7401cf03890073c1a2c01cf02c90073c0b2c01cf05ad0073c1b1401cf0c650073c2be401cf00570073c17ec01cf00250073c0bbc01cf06710073c11b401cf03bf0073c0f5401cf00bb03564023e15ee008f81ba8023e00fe008f81248023e12ce008f80018023e05c2008f81d18023e014e008f81c58023e05b6008f80088023e0a16008f80a88023e074a008f80e58023e011a008f80458023e082a008f81258023e183e008f814f8023e17fe008f83478023e044e008f80548023e0176008f80558023e07da008f80938023e0c66008f80478039e080600e782b68039e0a5e00e7809c8039e035200e7835d8039e0e8600e785668039e03da0a308047c0e94011f01cb0047c0544011f024b0047c089c011f06330047c0e8c011f00ab0047c02ec011f00a90047c1054011f02e10047c004c011f05090047c023c01cf04eb0073c108c1585008f80938023e059e008f81708023e041a008f856e8023e1186008f80bc8023e0d76008f82978023e077e008f809c8023e0352008f82178023e0416008f83678023e00c2008f837e8023e042e008f84918110a002703a50009c0e8c002704150009c16e400270ac30009c13ac06310011816780046010e001180408004613660011841f8004600b20011838e800460d1603888002c2fcc000b00350002c029c000b03a50002c000c000b01cb0002c2bdc000b03750002c022c000b00850002c020c000b007f0002c0204000b03a30002c1d1c000b03950002c0e44000b038d0002c1054000b02490002c0014002301510008c023c00230a8d0008c0504002302050008c18ac002300170008c02c4002305eb0008c004c002300110073c02bc01cf00e7012dc0e2c04b703c1012dc0f1c04b702cf012dc096c05370403014dc15ec0537057d014dc310c0537052f014dc1aec05370179014dc0dec05370213014dc16540537080d014dc015c053703cf014dc0bbc08d9025b80a88096e074a025b81258096e15ee025b835c8096e0c76025b84618096e04b6029b839c80a6e08c6029b85c980a6e0d32029b8061812c204b7063b012dc0e9404b706b9012dc230c04b70397012dc0e6404b703ed012dc05e404b706bb012dc14bc04b70c5b012dc0efc04b70139056f405060e8e014181ca80506014e0141804780506151a014180018050602a2014181d28050603960141857b8050606ea014180858050601fe0141806a805060116014180418050600fe01418040805060746014181c880506071a014181258050604920141833d805060282025b80738096e0716025b81e08096e078e025b82cb8096e059e025b82b08096e165e025b82018096e1886025b82978096e073e025b82f48096e119a025b812d80a6e169e029b857a80a6e0ada029b831980a6e0272029b80d480a6e1726029b83a180a6e1502029b818680e9a04b703a5012dc0e8c04b7024b012dc089c04b700a9012dc02ac04b70975012dc18cc04b70b93035d4050615ee014181ba8050600fe014181d1805060cf601418047805060006014180a880506014e014181d2805060396014183a380506072a014181c8805060496014181248050605c20141860f80506180a014182b280506080601418297805060282025b83478096e0716025b81e08096e078e025b86438096e044e025b80548096e0156025b84ba8096e0c66025b835d8096e1726025b82758096e0846026a80a0c2bdc0283037500a0c01fc028303a300a0c30140283040300a0c14bc0283039f00a0c029c028303a500a0c000c028301cb00a0c1d1c0283039500a0c10540283024b00a0c09240283012700a0c050404b703c7012dc142404b70c87012dc089c04b700a9012dc25d404b70633012dc2b3c04b70139012dc06a404b703a1012dc1d0c04b70acd012dc07b41461014181d280506024e0141803f80506074601418602805060806014182978050603960141820a8050604960141814f80506044e01418054805060156014184ba805060c660141835d805060272014180d48050603da014180bc805060e86090e8047c000c011f01510047c029c011f03a50047c072c011f0af70047c0dd4011f00830047c01fc011f00810047c0e8c011f07470047c0e54011f03910047c0e34011f024b0047c0924011f05b90047c023c0283020500a0c02c4028305eb00a0c02bc028300e700a0c0e2c028303c700a0c04d40283040300a0c310c0283052f00a0c1aec0283017900a0c1c7c02830189054f404d60646013580a8804d6039601358125804d60d7201358311804d60c7601358329804d607fe01358409804d6109a013580a4804d60b8e01358221804d6028207188047c16e4011f00a70047c0e94011f00030047c072c011f0af70047c0dd4011f010b0047c03fc011f00d50047c022c011f007f0047c0204011f03a30047c1d1c011f03950047c092c011f02490047c19ec011f008f009ac039c026b038b009ac0f1c026b02db009ac0b3c026b0091009ac100c026b052f009ac0e7c026b05e9009ac2334026b01c3009ac2a9c026b09d3009ac1874026b0529009ac15b4026b05cf009ac1544074d009180a880246072e009181d2802460396009181d18024604960091835c802460c4600918323802460c76009181d98024607fe009185da8024608ea009184098024604060091842680246029207d48047c0e94011f01cb0047c03fc011f007f0047c0e8c011f02490047c2bdc011f0c050047c1594011f04030047c0eac011f052f0047c1434011f039f0047c14ac011f01950047c14ec011f02350047c0e9c011f02df0047c27841335) (ReplayFast.packedGroup 3 0x3ed0053c023c014f0c050053c0e4c014f038f0053c142c014f0c670053c1e2c014f06d90053c02ec077d008f82c28023e18a2056c8002c2bdc000b03750002c0234000b008b0002c01fc000b0bf30002c00d4000b00030002c0e94000b03a30002c1054000b02490002c0b84000b01cb0002c029c000b00050047c0e4c011f038f0047c140c011f038b0047c0b6c011f00110047c142c011f01510047c023c01cf02050073c17ac01cf00e700a0c19dc0283054300a0c085c0283021302214023e17e6008f801a8023e0006008f80028023e0726008f81c78023e15ee008f81708023e0492008f81d18023e06ea008f80538023e0a06008f81c58023e05b6008f80088023e0a16008f80a88023e074a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37500a0c01fc02830bf300a0c0e8c0283067b00a0c00140283003500a0c000c0283021b00a0c0e940283074700a0c0e540283039100a0c0924028302e100a0c307c0283056500a0c029c028300e700a0c1a3c0283056300a0c319c078500e780b98039e027208a48053c01fc014f0bf30053c0e8c014f0af70053c19ec014f05650053c157c014f) (ReplayFast.packedGroup 0 0xa0c2bdc0283))))
def a6 : List (Nat × Nat) := [(2,0x3c4180099040010407c03b0180074030011), (8,0x17402820b6027811407c03c01d80e006e030016808003a011), (9,0xd605540e284e81e20e406002b415209902880f807803b01b8074022004), (71,0x1ac4d5e5540e285041e00e0060026410004101d80b803a011), (72,0x1ac0cba1c508803c41900c005782b415204c018008002200e), (83,0x2aa05041e00e006002b013208002080ec06002e00e806002200e), (115,0x1c20c005b82bc13e099), (154,0xd6065d0e283c419e0c805782b415208e), (160,0xaa80c005b82b013208002080f807603000e806002200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc37014dc29040537010301d0402ae15ee00ab81ba802ae011a00ab803f802ae010200ab8001802ae074a00ab81d1802ae082a00ab8124802ae05c200ab84b3802ae0cf600ab805580a6e0726029b81c780a6e0716029b828480a6e12d6029b85c880a6e17c6029b853480a6e0b2e029b812180a6e0abe029b848280a6e073e029b808180a6e0742029b80b980a6e0d1e029b83618312a02e701cd00b9c05d402e700e700b9c06b4153500ab857b802ae06ea00ab8079802ae00fe00ab81d1802ae0e8e00ab81ca802ae072200ab8124802ae101600ab8055805ce078201738537805ce0806017382bf805ce0b0a01738297805ce0fc6017381cf805ce07de060c8055c2bdc015703750055c01fc015703a30055c202c015704750055c001c015703970055c0e64015703ed0055c19ec015702490055c259c015700f30055c0234015700030055c0e94015704150055c0b84015709090055c25ac01570b910055c2e34015709050055c1584015706b90055c188c015706490055c18ec0157062d0055c29bc01570c5d0055c0e7c015705fd0055c214c01570c4b0055c1d8c0157032b0300402a615ee00a981ba802a600fe00a98001802a6074a00a981d1802a6049200a98170802a6183e00a982b2802a60bd600a9833d802a60abe00a981f6802a6011e00a980b9802a6072600a98281802a605b600a9814f802a6017a00a98054802ae017600ab805580a6e0db2029b83fb80a6e144e029b859280a6e077e029b835d80a6e04b60bfc80b9c2bdc02e7037500b9c0b8402e7024900b9c0e9402e703a300b9c307c02e7008f00b9c01fc02e705eb00b9c03cc02e7074700b9c0e5402e7080b00b9c301402e7070100b9c321c02e7029f00b9c100c02e7057f00b9c161402e7020100b9c0f1c02e707e300b9c142402e703ef00b9c0d0c02e7014f00b9c11fc02e7023503184023e00fe008f81d18023e15ee008f81248023e0bd6008f833d8023e0aca008f810d8023e074a008f83a38023e072a008f81c88023e0496008f814b8023e011e01738073805ce0d1e017382b1805ce07820173805e8321a011f0af70047c0e8c011f007f0047c1594011f02490047c17ac011f067b0047c157c011f03ed0047c023c02e70c0500b9c0e4c02e7038f00b9c142402e70c8700b9c02f402e700bb00b9c1b64077d014180028050615ee014181ba8050600fe014185f980506006a0141800180506074a014181d1805060e8e014181ca80506072201418124805060282017380b980a6e002e029b805880a6e0bd6029b805780a6e053602ad81c580ab6078602ad81c780ab6078e02ad863380ab6072602ad836c80ab6186e02ad853380ab614da02ad83b380ab6186a02ad835d80ab604b60764814dc2fcc053703a5014dc0e8c05370173014dc02bc05370249014dc2bdc05370375014dc01fc053705eb014dc02c405370017014dc18ac05370141014dc001405370035014dc000c053702e1014dc1a3c0537029b0156c0e4c055b038f0156c140c055b050b0156c0b6c0021029b848480a6e01e6029b85f980a6e074a029b81d180a6e006a029b857b80a6e072e029b831180a6e0c76029b81cc80a6e120a029b85c680a6e16a6029b863380a6e16be029b834680a6e04b6072880b9c050402e7000500b9c2bdc02e7037500b9c01fc02e70bf300b9c0e8c02e7003500b9c1d1c02e7039500b9c0e4402e70173014dc0a6c055b038b0156c0f0c055b038f0156c1e2c055b080b01c940a6e15ee029b81ba80a6e0746029b812480a6e05c2029b814d80ab6072602ad81c780ab60a0602ad828580ab605b60010814dc2f8c05370b91014dc25ac05370909014dc2bdc05370375014dc01fc053703a3014dc19ec05370249014dc259c053700f3014dc03540537008d014dc022c05370003014dc0e9405370747014dc0e5405370415014dc0b8405370397014dc202c05370623014dc18ec0537062d014dc0e640537078b014dc1c6c05370c4b014dc2e340537050b014dc1a6c0537069f014dc0f1c05370851014dc0b6c05810173857b805ce06ea0173803f805ce17e6017381d1805ce0cf6017380a0805ce000a0173801a805ce00060173810d805ce074a017383a3805ce072a01738124805ce05c2017385f0805ce183e017382b2805ce014e017382af805ce02e6029b805e80a6e1022029b805480a6e0156029b83fb80a6e144e029b859280a6e0d76029b82b18096e0272025b80bc822d202e7007f00b9c1e2c02e7029f00b9c0f1c0a15014180028050615ee014181ba8050600fe014185f980506006a01418001805060746014183a380506072a014181c8805060492014180a0805ce002e017382f5805ce02e6025b81c58096e0786025b81c78096e18ce025b81c98096e0db2025b83b38096e186a025b807381d9202e70bf300b9c0e9402e703a300b9c050402e700af00b9c092402e70af700b9c0dd402e7007f00b9c17ac02e700b100b9c005c02e7062b00b9c001402e7003500b9c000c02e7068f00b9c039c02e7004500b9c0e4c02e7038f00b9c142c02e70c6700b9c290402e7076500b9c030c0961004580018011601ce004584848011615ee004581ba80116022a004581d180116072e00458324801160c5a00458022805ce073201738346805ce16c20a9c80a0c001402830af700a0c0dd40283007f00a0c2fcc028303a300a0c1d1c0283039500a0c0e440283014100b9c0e2c02e703c300b9c0e3c02e7078b00b9c202c0725014180a0805ce000a0173857b805ce06ea0173803f805ce17e6017381d1805ce006a017380b98096e0726025b81c78096e0a16025b86338096e0f16025b85c68197202e70be300b9c2e4402e7096b00b9c242402e70af700b9c0dd402e7007f00b9c0e8c02e7067b00b9c092402e7096700b9c035402e7000300b9c0e9402e7041500b9c0b8402e7039700b9c202c02e7056100b9c18b402e7039900b9c1e2c02e7070100b9c027c02e70c4b00b9c2e3402e7069b00b9c1f6c02e7069f00b9c05cc18e1) (ReplayFast.packedGroup 3 0x2490022c0a5c008b00ab0022c18ac008b00170022c02c4008b00af0022c01140583038b0160c0f040583038f0160c0e4c058300d70160c039c05830c430160c1ce4058307670160c2d9c0583060902b04035e072e00d781cc8035e15ee00d781ba8035e01e600d781d18035e055a00d7823e8035e08fe00d785bf8035e01ae02c1862d80b06186a02c185af80b06073e02c182bf815da055b06d90156c30d40ec9004581d2801160746004580558011601620045800b801160c560045857b8011606ea004580468011600060045820a8011605c200458534801160d1e0045812180116008a02ad80b980ab6072602ad834680ab6071e02ad828480ab6053602ad82f980ab6147a02ad808182fba0537))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6230160c18ec0583062d0160c0e64058308530160c24140583039f0160c040c058303a10160c02ac0583068f0160c005c189500ab842f802ae04b600ab80bc802ae0e0e00ab822e8210a008b00a90022c2bdc008b03750022c03cc008b00830022c0204008b00030022c0e94008b03a30022c1d1c008b03950022c0e44008b038d0022c092c008b) (ReplayFast.packedGroup 1 0x160c0234058304150160c29a4058302430160c2fa405830be30160c2e440583096b0160c2424058303a50160c0e8c058303970160c1ae40583))))
def a7 : List (Nat × Nat) := [(34,0x38a0fc078030016e0ad04c820008203e01d80c003a011), (71,0x2aa07142820f006002dc15e0ad04c820008203b018007803a011), (84,0xaa81c507e03c01800ad04c820008203e01d80c003a011), (85,0x7f83f01f40f0077035019e0c0057827c132084), (107,0x65d2aa87141f80f0070030010006e02f014008203e01800a403a011), (160,0x300158099040010407c03b0180074030011), (185,0x1fe0fc07d03c019e0c005b82bc13e099), (301,0x7f83841a80cf057827c132084), (333,0x2e815541fc0fc07801ec0e003b), (342,0x65d2aa87141e00e006002000e004101f00c003a011), (352,0x32e9740aaa1c50a083f01e00c0057826407c03c01d808003a011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5290173c14bc05cf02eb054040b0609e602c1846980b0605e202c182978201a032b02e100cac2bdc032b02db00cac01e4032b011500cac042c032b00ff00cac0204032b039700cac0e64032b03ed00cac154c032b0b4700cac14bc032b07d100cac100c032b064900cac18b4032b056100cac184c032b05c100cac1db4032b0bd900cac17a4173d0141816780506082a01418124805060c320141830f80506028201958201806560b06019582978065605ea0195817b80656073e019582e880e820283013900a0c0e5c0283039900a0c10540283064900a0c2b8c0283054700a0c082c0283039f00a0c0e84028301030279402a6059e00a98093802a602f200a981bd802a607ee00a98109802a6042e00a982f1802a600c200a98104802a604160496804ec0e8c013b0975004ec0b84013b0af7004ec0b6c013b0079004ec0354013b008d004ec022c013b0415004ec21f4013b0397004ec0e64013b03a5004ec072c013b024b004ec1a34013b045b004ec2c9c013b040f004ec21c4013b0045004ec0274015300a900a0c02b402830af500a0c15b40283062305d9402b60d6a07748054c0e64015303ed0054c0b8401530af70054c2d1c015309570054c14bc077d009d816780276072e009d81d2802760746009d820a802760c32009d8056802760c3e009d84ab81f3a008b01cb0022c065415d1000585f980016006a0005800180016074a000581d1800160e8e000581ca800160722000581c6800160496000581248001605c20005857b8001606ea00058040800160106000580798001602160005808a80016000a004580a08011604320045805480116008a009d804e80b06071602c181c780b06072602c181cb80b06101602c181cc80b06058202e7862180b9e0d7202e7831180b9e0c7602e7831680b9e05ca02e7817480b9e10be02e7817380be6002e02f9805880be6015e02f9839c80be608fe02f985ac80be616be02f985b380be6046a02f9862080be6076602f9848a80be6034202f980f580be6103602f9829380be603a208868173c0e9405cf038b0173c0e3c05cf03930173c18ec05cf071b0173c192405cf06230173c1ae405cf03a30173c202c05cf03970173c2bdc05cf03750173c035405cf007f0173c1d1c05cf03950173c0e4405cf024b0173c092405cf067b0173c1c0405cf0a6f0173c158405cf03b30173c080405cf03c10173c088c05cf05fd0173c2de405cf03430173c053c05cf03230173c0b9c05f30719017cc1a0405f30915045e40b960db202e583b380b960cda02e5800b81672058303a30160c0864058300a90160c01140583009d0160c0e2c0583038f0160c0e4c0583080b0160c1d1c058303950160c0f1c05830af70160c0dd4058301150160c042c058300f30160c02340583008b0160c000c058303a50160c0e44058304150160c092c058302e10160c049c058302c10172c0ba405cb01cd0172c05e405cb02f30172c0b9405f300b1017cc02bc05f3047f017cc035c05f30235017cc0f0405f30343017cc053c05f30545038f40bce02f202f3809380bce059e02f3809c80bce035202f3821880bce085a02f3810480bce041602f382f180bce00c202f3810980bce042e0a948174c0e8c05d302490174c1f8c05d303970174c0e6405d3068d0174c180405d30b690174c2d0c05d30b590174c0e7c05d30b5701d040b9615ee02e581d180b96071602e581c780b96072602e5840580b960e0202e581ba80b9600fe02e5833d80b96049202e5807980b960fc602e581d280b96024e02e5806a80b96043602e5817280ba602f202e9817380ba60bfa02e9863780ba60ac202e981cf80ba60ada02e9806180ba60d5a02e982c4812c205cf03a30173c038c05cf00e50173c31a40f9d02e5857b80b9606ea02e5803f80b96074602e5833d80b96072e02e581cc80b96101602e5807980b9601aa02e5812480b960d1a02e5855780b96145a02e585b480b96074e02e5835682eaa058303970160c0e6405830af70160c0dd4058301150160c000c058303a50160c0e8c058305850160c299c05830a6d0160c0ab4058306490160c18b40583025b054e4027615ee009d81ba802760102009d81d180276082a009d81248027605c2009d84b5802761722009d85f18027617d2009d804e80b060d1e02c1800b80b060d860c4a804ec0e8c013b02c5004ec2bdc013b02e1004ec000c013b0375004ec0b04013b0393004ec140c013b02cf004ec0b6c013b008d004ec1054013b0a69004ec090c013b0be3004ec2e44013b00f3004ec022c013b0089004ec086c013b03a5004ec0924013b0127004ec0b1c013b07e3004ec0b94013b00b1004ec02bc013b047d004ec11fc013b0305004ec027405cf0c650173c04e405cf01a90173c1a2c05cf0ba50173c0e2405cf00610173c1c7405cf04c10173c150c05cf02fd01ed402760746009d816280276074a009d804e80b9e039a02e780bc80b9e035a02e7838380b9e08ba0432804ec2bdc013b0375004ec0354013b03a5004ec0e8c013b0249004ec0b64013b06bb004ec28ec013b0c49004ec123c013b009d02af40b96074602e5812480b9615ee02e581ba80b9601e602e5800180b9605c202e5804680b96082a02e5853480b96058e02e583f180b96074a02e5809380b96058202e581c980b960a0602e5816780b9605b602e5812180b9617d202e585f180b96172202e5804580b96011202e5803f80b96043602e5833d80b9605ce02e5863280b96027202e580d480b960d1602e585d280b96071202e5803080b960e3a02e5818380b96098202e5817280ba6013202e981ed80ba60f2602e28173c0e9405cf02e70174c073405d301790174c06b405d307070174c1174086502e7857b80b9e06ea02e7803f80b9e074602e7833d80b9e01aa02e781d280b9e049202e7816c80b9e0abe02e782fe80b9e18be0794816cc241405b30a3f016cc0e7c05b304dd01d040b1e048602c781d280b1e14ce02c7853680b1e053602c780e6802aa058b065d0162c02f41719) (ReplayFast.packedGroup 3 0x2e783a380b9e072a02e7820a80b9e049602e7812480b9e05c202e7857b80b9e0b3a02e7858d80b9e00ca02e7803c80b9e07ca02e7820380b9e078e02e7810b80b9e123602e7809f80b9e0e360442804ec0e3c013b0393004ec0d0c013b03a5004ec000c013b01cb004ec1d1c013b0395004ec1054013b024b004ec0924013b02e1004ec2bdc013b0127004ec0a44013b087d004ec0f1c013b02db004ec0b3c013b0079004ec022c013b008d004ec03fc013b010b004ec02a4013b068d004ec027405cf0b270173c065c05cf01390173c06a405cf06330173c2b3405cf0ae10173c0d3405cf02250173c050405cf01950173c195405cf02c10173c082c05cf00250173c2b8c05cf08cd0173c201c05cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3950063c0e44018f04150063c092c018f020d0063c2f84018f07510063c1adc018f04510063c0f0c018f038f0063c0d0c018f03930063c0274018f068f0063c005c018f02e70063c08bc018f0b950063c031c05d70b090175c07b405d704d70175c2bd405d705510175c103c05d708ad0175c309c05d7087d059340b9e004202e781d280b9e0746) (ReplayFast.packedGroup 0 0x63c0e94018f00030063c072c018f004f0063c0874018f03a30063c1d1c018f))))
def a8 : List (Nat × Nat) := [(2,0x180099040010407c03b0180074030011), (34,0x4001e20e4067833415e0a9), (78,0x2fc87141f80f106002f01600a904f826410004101f00ec03a011), (84,0x4e826c0ff077033c1740b605802bc13e04101f00f0076037), (86,0x35783f81800bf030817c09e041), (99,0xaa81c507e03c41800ac04c820008203e01d80c403a011), (160,0xcba1c50be04e826c0fe07e03b81c20cf06402d813e09904202000de03e01e00ec070037), (202,0x197438a0fe07e03e0180080037017809804101f00ec06e01d), (352,0x197438a13a07f03f01f0080037017c0ac03e01e00ec06e01a), (354,0x1740aaa1c5078014409e011), (355,0x2e8155438a0fc078030015e09f04c81ec0e003b), (364,0xd5e5d02aa85801fc0fc070013c03a011), (370,0x6af2aa84781e009e038015009e03e01d808003a011), (371,0x5f92aa07141dc0c005c02c015e0a9040017808203e01d807c03a00e), (372,0x197438a17e0be05c01fc0fc06002000e203e01e00ec060011), (377,0x4e826c0ff070833c1740b6057827c13204101f00f0076037)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f80418063e0102018f81cb8063e0732018f80018063e074a018f81d18063e0492018f81708063e15ee018f80a38063e12ea018f80d78063e0d72018f831d8063e1186018f80bc8063e1882018f80928063e0ec6018f80108063e002e066a8092c18ec024b071b0092c16e40269009d806380276074a009d8001802760396009d802780276043a009d81d1802760e8e009d81ca802760722009d820a802760496009d817080276041a009d85f08027615ee009d83a8802760d6e009d8228802760786009d81c780276013a012584848049612d6012585c88049617c6012585f4804960d1e012581c9804960d7201258311804960c760125831680496002e012581ff80496115a01258625804960ebe0125803c8049605be0a4e8063c0144018f021d0063c000c018f03a50063c0e8c018f024b0063c0b84018f0be10063c2bdc018f00c70092c0494031f018f00dcc06e4039f039300e7c0e3c039f038b00e7c1fc4039f068f00e7c0a5c039f002100e7c140c039f03e500e7c0204039f008300e7c2f9c039f037300e7c1074039f05d900e7c08240bcd01b981d2806e6000601b980e5806e6049601b980cb806e60c6601b981d1806e60e8e01b981ca806e6072201b9820a806e605c201b9857b806e6072e01b981cc806e607da01b982a9806e6109201b980dc8073e00f201cf81688073e05be01cf80e7807f6078201fd8546807f60d1e01fd8010807f603fa028380f680a0e09ae028380d38309a03fb068d00fec0a0c03fb03a900fec129c03fb010300fec019400bd01cf82dc8073e0aa201cf81d38073e0a5e01cf82018073e0c7601cf838d804d2037303a300dcc06c4037303c100dcc1a3c0373002100dcc005c031901b181d2806c6039601b18125806c6032e01b18319806c6052e01b180e7806c603da01b1845b806c6156e01b180dc806c60362084c80e7c0e94039f03a300e7c1054039f024900e7c118c039f02eb00e7c18ec1185018f80928063e018e018f80018063e074a018f81d18063e0496018f81708063e041a018f85f08063e15ee018f821b8063e039e018f81c98063e071e018f81c58063e0fe2018f83478063e0686018f82dc8063e052e018f80108063e002e018f85728063e0a06018f81f28063e0102018f80418063e011a018f83fa8063e0cd6018f85b98063e1716018e80e7c0834039f0be100e7c0494039f043700e7c031c039f004f00e7c0144039f021d00e7c000c039f03a500e7c1d1c039f039500e7c092c039f02e100e7c2bdc039f014700e7c073c03fb007900fec087c03fb02db00fec07f405430ac10150c2a3405430b1d0150c108c054309d50150c0c7c054303110150c2bcc17ad01fd81d1807f612ea01fd81d2807f6039601fd810d807f6049601fd8124807f60b7201fd814b807f615ca01fd838d807f60e2e01fd809a807f60d1e01fd80d7807f6161207a480e7c0e5c039f039900e7c0e8c039f097500e7c0e94039f000300e7c072c039f021b00e7c1d1c039f039500e7c0e44039f024900e7c0b84039f0af700e7c020c039f008d00e7c0354039f01af00e7c18fc039f06b900e7c188c039f063b00e7c18b4039f054b00e7c1c6c039f0a7100e7c1a3c039f03c100e7c1c5c039f05b900c7406be080601af82b6806be0a5e01af8307806be073e01af82c4806be0186036a80a3c0e94028f01cb00a3c0e8c028f024b00a3c0924028f068d00a3c116c028f02f500a3c103c028f062300a3c18ec028f03ff00a3c21ec028f04ef00a3c2ed4028f01b900a3c06bc10990125806380496074a01258001804960396012580278049600a20125810e8049607460125820a804960496012581248049605c2012581068049617c20125857b80496053201258151804960d1a0125817a804960542012581c980496071e01258281804960fe20125816d804960686012582dc8049600f2012580408049600fe0125804580496011a012580928051e07020147822d8051e032e0147809c8051e0c66014785668051e028e01cf80c78073e062601cf85508073e0dba01cf80e7807f6167607d480c7c1054031f024b00c7c0c640699014780938051e05c20147857b8051e03fa014782718051e15b60147810582b1a024b0be10092c1fc4024b05b90092c0c8c024b03430092c0e94024b02990092c072c024b004f0092c0144024b021d0092c0e8c024b024b0092c103c024b00450092c2b0c024b09550092c152c024b012500a3c0c44028f031300a3c1b74028f04c700a3c2cec028f084d00a3c06e40cad01258125804960802012581a180496024e0125820a8049615ee0125838f8049615b6012581a68049606a2012581a980496156a0125838780496087a0125810080496024a014782438051e0e32014781018051e028e018f83eb8063e08a6018f80c782132054303a50150c0a64054302f1015040bd615ee02f5820180bd605d602f5829780bd600f202f5816f80e9a05e301390178c18ec15bd02eb808580bae080602eb829780bae073e02eb81d080bae159e02eb808180bae0942094c8151c0e94054701270151c0874054707470151c0e54054704150151c2bdc05470b230151c2c8405470a8d0151c0f1c054700790151c022c0547008d005440a86074602a184ba80a86072e02a181cc80a8607da02a182a980a86109202a181d280a86053202a1809380a86039602a183a380a86072a02a1812580a86049202a1817080a8615ee02a1834680a8608b602a1820780a8605e202a1803c80a8605aa02a1816b80a8605b602a1816f80a86151a02a1815180a86075202a1802280a8605d602a183db80a8205e3045b0178c0e5c05e303990178c0e8c05e302490178c035405e301150178c0bac05e302f1017ac15b405eb0ba7017ac183c0ee902f181cb80bc6073202f181d280bc6074602f1812580bc60c4602f1832480bc60c7602f185df80bc607fe02f185da822da05d703a50175c0e8c05d7024b0175c092405d705b90175c011405d701350175c274c05d7056d0175c1624174d) (ReplayFast.packedGroup 4 0x12c0014004b021d0012c2fcc004b00350012c000c004b03a50012c0e8c004b04150012c092c004b02e10012c0834004b0be10012c2bdc004b01cb0012c031c004b009d0012c063c004b03930012c0e3c004b038b0012c1fc4004b096b0012c2e44004b03430012c0a5c004b05030012c0b6c004b02cf0012c01e4004b008b0012c0234004b00d50012c0b0c004b071d0012c0e24004b068b0012c0b24004b02cb0012c1b14004b0af90012c015c004b09270012c082c004b00210012c00940363020900d8c0bbc0363012700d8c02a403630ac700d8c11b40363013900d8c0f54036302d903254063e013a018f80638063e00a2018f810e8063e0006018f81d28063e0e8e018f81ca8063e0722018f81708063e15ee018f81cb8063e0732018f80c7806c600f201b1816d806c605be01b180d8806e6078201b98546806e6121201b98482806e60d7201b9831d806e6074e01b9858e81a320363024b00d8c0a5c0363012500d8c0f1c0363038b04844063e013a018f80638063e074a018f80018063e0396018f80288063e043a018f83a38063e072a018f81c88063e082a018f81258063e05c2018f80468063e031e01b180cb806c60c6601b180d8806e6078201b9839f806e6121201b98534806e60c7601b98081806e6172605b080d8c0874036303a500d8c0e8c0363024900d8c0494036301b100dcc0bac0373012705914063e01aa))
def a9 : List (Nat × Nat) := [(18,0x1e20c004c820008203e01d8074030011), (146,0x6b032e87141e20cf05782b4152099), (163,0x32e87141fc0fc07883801800b005782b410004101f00f0076011), (215,0xd6216007e0380100050027811404001d), (337,0xe283fc1dc0c005b02bc15a09f040010407c03c01d80c4058028), (373,0xd6214107f03f010004f02280f807803b), (376,0x6b032e87141fc0e106782e816c0b005782b413e099), (378,0x35883f81f80f8060020009e04502080f807803b)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb816a807ae00d601eb857b807ae001601eb862b807ae18aa01eb82db807ae0e5601eb8057812a2000b03a50002c1054000b000500f5c07ac03fb092500fec2ce403fb02990594407ae000a01eb806a807ae00de01eb8110807ae074a01eb81d1807ae049601eb8170807ae15ee01eb8064807ae039601eb80a8807ae035601eb8201807ae0a5e01eb81cf807ae074201eb80e7807ae032e01eb80f6807ae034e01eb826b807ae0c6601eb855b807ae086601eb821a807ae125601eb83ef807ae046a01eb8121807ae047e01eb811c807ae05be066480e7c0924039f097500d7406ae0d7201ab831d8230a019303970064c0e64019300d50064c01fc019300810064c01ac019302210064c0e8c019307470064c0e54019304150064c0924019302e10064c2bdc019308250064c2cac019306390064c22940193038b0064c04e4019309750064c06bc01930c050064c0274019305b70064c16b4018d000580378001600d20005803680016074a000581d180016082a000581258001605c20005857b80016000a00c98064806ae072601ab859c806ae071e01ab819c806ae052a050a8064c0e94019301cb0064c01fc019302210064c1d1c0193024b0064c0834019300c900d5c065c035701a900d5c07b4035701a700d5c135c0357094500d5c309c035707e100d5c273c035706fd00d5c049c0357013900d5c1b3c085901a981d2806a6074601a981d0806a60a5e01a98201806a6180a01a98311806a60c7601a9834e806a610da01a9838d806a6027208d08064c0e5c019303990064c03540193007f0064c0204019303a50064c0e8c019307470064c0e54019303910064c0924019302e10064c2bdc019309750064c06bc01930c050064c1ae4019306230064c18ec0193071b0064c2204019300250064c0274019305ad0064c14bc0193039f0064c031c0193038b0064c2ebc01930af301e34031e147e00c783458031e018600c781c48031e1376071c804ec25d4013b0397004ec0e64013b03ed004ec031c077d002581f6800960aa600258346800960742002583b6800960d220025829782fda000b00870002c01fc000b00810002c0884000b03a30002c1d1c000b03950002c1054000b02490002c0b84000b0af70002c2094000b0b290002c2cac000b06390002c0e2c000b050b0002c2294000b000b0002c26cc000b083f0002c04e4000b068b0002c25d4000b03890002c1c740a91000385f98000e074a000381d18000e006a0003820a8000e0496000381248000e05c2000381068000e17c20003857b8000e00060005800280096043a002580298009600a20025802780096004a009d836c80276013a00c980d580326072600c981c780326071600c983f880326052e00c982818032605b600c981678032600f200c9804080326010600c9804680326035200c9841080326054600c98493803260d1e00c9816580326004200c9800b803260fea00c9836180326107200c98330803260d9a00c982ce8032606e600c9834580326083a00c9833580326019201cf81048073e071201cf86258073e0ce201cf838e8073e0bb201cf82f380efa035302e100d4c2bdc035302db00d4c01e40353011500d4c03540353008300d4c02040353024b00d4c0e940353000300d4c0a5c0353032300d4c0d0c0353024900d4c1a34035300c100d4c06a4039f042300e7c0624039f03110340406a60d1a01a9822c806a60db201a981d2806a6074601a9820a806a6049201a9857b806a6035201cf82318073e0d1e01cf84618073e002e01cf83618073e0362064280d4c1614035303a500d4c0e8c0353024b00d4c04e4035301a900e7c2b44039f066f00e7c28ac039f034d00e7c277c039f0a2900e7c268c153900c1834680306074600c181708030615ee00c180dc803060c9600c1832e80306168a00c183ee8030606d600c180608073e018601cf82af8073e0f0a02ae80dcc1b64037303ed00dcc1fdc037303bf00dcc0e7c037304dd01d0406ae000601ab804e806ae00a601ab836c806ae0b0a01ab810e806ae074a01ab83a3806ae072a01ab8125806ae05c201ab857b806ae072e01ab835c806ae0c4601ab83e5806ae0c7601ab8316806ae073201ab8429806ae073a01ab838d806ae118601ab81da806ae0b6601ab800f806ae00f201ab816a806ae05ae01ab816f806ae0b3601ab83b5806ae077201ab8346806ae035601b980ba806e6151a01b98191806e6147201b982ac806e60e3201b98329806e6170e08bc800fc014c003f06d9000fc0e5c003f0399000fc14cc003f0863000fc0ec4003f02b1000fc1614003f06b9000fc1f2c003f039d000fc16cc003f07f7000fc0fb4003f021d000fc0274003f03a5000fc18ec003f08c3000fc1c6c003f0853000fc18b4003f0649000fc18fc003f03a3000fc202c003f004f000fc0144003f02e1000fc2bdc003f0081000fc020c003f008b000fc0354003f00ff000fc042c003f0115000fc17a4003f0a9d000fc201c003f0175000fc0a8c003f02e5000fc152c003f00c7000fc0efc003f01b1000fc0994003f001f0134406c60cda059c800fc0e74003f02db000fc0b3c003f018f000fc1dac003f0a39000fc07ac003f0387000fc007c160d018f818681f12018f03970063c0e64018f062d0063c148c1855009d8029802760b0a009d802780276043a009d81d2802760746009d83a380276072a009d81c88027605c2009d85f08027615ee009d83a8802760d6e009d81c7802760726009d835c802760f96009d831d8027610a6009d81ce802760e36009d843880276013a00c7803c8031e05b600c7816f8031e050e00c783b58031e163a068c804ec0e5c013b0399004ec094c013b0747004ec0e54013b0391004ec0f0c013b027d004ec1a2c013b0389004ec1c74013b0585004ec18b4013b0649004ec18fc013b0289004ec1b64013b0af7004ec0204013b0083004ec022c013b010b004ec0454013b05e9004ec2a74013b0807004ec05d4013b0179004ec0a1c013b0267004ec19540f8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x26580e780996120a0265835c80996179203a68129c246c15f901fd81cb807f6073201fd816e807f605aa01fd8036807f6044201fd81d2807f6074601fd83a3807f6072a01fd81c8807f6049201fd857b807f6078201fd827d807f6001601fd862b807f618aa01fd8638807f60e7e01fd8057812a2012f02e1004bc2bdc012f0005004bc01dc012f02dd004bc0b7c012f02d5004bc01ac012f0221004bc0e94012f03a3004bc1d1c012f0395004bc1054012f024b004bc0924012f0825004bc2cac012f0639004bc2294012f0509004bc04e4012f0975004bc07ac012f050b004bc0564012f05b9004bc025c03fb022500fec0d9c03fb000d00fec025403fb065300fec0a4c03fb028f00fec16240951) (ReplayFast.packedGroup 2 0x26581d280996012e026580e580996072e026581cc8099605c20265857b80996000a0265803b8099605be0265810f8099600de026581108099607460265820a809960e8e02658125809960492026584ba8099603fa026580aa8099604a6026585e380996139e026585178099610a2026581c5809960a16026584e38099618ae))))
def a10 : List (Nat × Nat) := [(1,0xc004c820008203e01d8074030011), (2,0x1c50a083f01e20c004c820008203f01d80c003a011), (15,0xcba1c50a083f01e00c0057820008203e01d80c403a011), (18,0xd5e5550b003f81f80e006002000fc04f022810403a011), (75,0xcba1c507e03c41800ae04c820008203f01d80c003a011), (78,0x1c08d6065d0e285801c0080027808003a011), (96,0x1c50b003f81f80f0070030010007002080dc03a011), (99,0xd5e5d02aa84701c007d01e008804001d), (100,0xcba1c50a083f01800ae04c820008203f01d80c003a011), (199,0x5e026c0b604001f40f205701f00e006e032), (212,0x197438a11007f03841800be05782640fc041018007803a011), (213,0x358197438a0cf05f02c015e0ad), (216,0x1c08d5e11e02a013c07c03b010007c03a00e), (220,0xd5e16007f03f01e00e0038013c03a011), (231,0x1ac4cba1c50b003f01c0080027808003a011), (245,0x7e038019e0ae040014009e04502080fc07603901800b403a011), (254,0x32e87141f80c005602a0132080028010407e03b01c80c003a011), (297,0x67831417c0b805b82c015e0a9), (306,0x197438a0fc07883801800ac04c820008203f01d80c003a011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14d801a80536000a014d84058053600da014d811080536074a014d81248053605c2014d857b805360016014d80a68058600ee0161816a8058618ae0161862a8058618e20161848280586015e0161825480e7a029b000b00a6c2fcc029b03a300a6c0924029b0af700a6c01fc029b0c6700a6c2e340a91005d81cb801760732005d85f9801760746005d801a801760006005d8002801761016005d80648017600de005d8036801760442005d81d2801760e8e005d81ca801760722005d81c6801760496005d81248017605c2005d857b8017602c2005d814b8017600ba014d8347805360782014d816e80536160a014d803b8053601e6014d8047805360ece014d834e805361906014d839c805360fc6014d80a68077e02c601df82018077e0afe01df81f78183202c702e100b1c2bdc02c702dd00b1c01dc02c700f300b1c01fc02c703a500b1c0e8c02c7062300b1c29bc02c708a300b1c02c416a5014d839c8053605c2014d857b8053605ba014d803b8053601aa014d803f80536074a014d81d1805360d32014d80e7805360186014d853780536015e0bec802ec0ce400bb0397002ec0e6400bb03ed002ec154c00bb03a3002ec001400bb080b002ec032400bb006f002ec01a400bb006d002ec088400bb03a5002ec105400bb0249002ec0b8400bb020d002ec2bdc00bb0127002ec039c00bb0129002ec07ac00bb0077002ec0b5400bb02d7002ec0b7c00bb005d00a6c07a4029b06b900a6c188c029b01ab00a6c05cc029b049700a6c1c84029b014d00b1c077c02c704b700b1c0d6c02c7016300fec0d8c03fb04b500fec0c9403fb032700fec0c5c085101eb8094807ae01ce01eb81d2807ae024e01eb819c807ae072e01eb81cc807ae074601eb820a807ae049201eb8106807ae15ee01eb806a807ae011e01eb80e7807ae004a01eb835c807ae0c4601eb80d5807ae02e601eb824b807ae0e4201eb80a6807ae03be01eb825b807ae06b601eb80b1807ae06c601eb825a807ae064a01eb8193807ae062e042880b0c2fcc02c303a300b0c00d402c3000300b0c001402c3080b00b0c01b402c303a500b0c1d1c02c3039500b0c0e4402c3024900b0c0b8402c30af700b0c058403d7068f00f5c0f0c03d7000b00f5c07ac03fb007700fec0b4c03fb02d500fec315c03fb0c5500fec31ac03fb076700fec1ce403fb00b100fec037408f901eb8005807ae17e601eb801a807ae000601eb8002807ae00da01eb81d1807ae049201eb857b807ae00fe01eb8633807ae0ece054880b0c0ce402c3039700b0c0e6402c303ed00b0c154c02c303a300b0c001402c3080b00b0c032402c3006f00b0c01a402c3022100b0c0e9402c3024b00b0c092402c302e100b0c2bdc02c300e700b0c058403d7007700f5c0b5403d702d700f5c0b7c03d701fd00f5c017403d701e900f5c050c04a50161807380586072e016181cc80586074a016181d1805860492016185f08058615ee0161803f8058601aa016180e7805860d720161831d80586180a016183f680586004a016180a18113a019300050064c01bc019300690064c0884019303a50064c0e8c019307470064c0e54019304150064c0924019302e10064c2bdc019308250064c2ca401930b2b0064c18e4019300c900b0c0e5c02c3080b00b0c229402c3012900b0c01dc02c3039900b0c04e402c302d500b0c0b5c02c302df00b0c0b7402c303ed00b0c07ac02c3050900b0c154c02c3050b00b0c0c8c02c301e900b0c06b402c3005d00b0c1ae402c3062300b0c18ec02c3014300b0c216c02c3072100b0c1c8c02c304c500b0c2a6c02c3045d00b0c111402c3071900b0c12dc02c3055900b0c171c0ca5005d820180176035e005d82b6801760a5e005d806680176021a005d81cf801760186005d83c78017600ba049280a1c0e94028701ad00a1c22940287013900a1c04a40287033900a1c1ae40287062300a1c18ec0287085b00a1c1c840287072300a1c2a6c0287045d00a1c1114028701df00a1c0d6c0287061b00a1c05840287088500a1c050c101101e9834681db2000b006f0002c01a4000b02210002c0e94000b07470002c0e54000b04150002c001403d3021d00f4c014403d3004f00f4c30c403d30bf900f4c07a404d301270134c099404d302990134c06ac04d303c70134c100c04d30b210134c0e840a5d026583a380996072a026581c8809960496026585f0809960ea20265835b80996052203c680f4c105403d3000500f4c0e9403d3005100f4c30c403d30bf900f4c087403d3006f00f4c088403d303a300f4c1d1c03d3039500f4c092c03d3024900f4c2f8403d30af700f4c18e403d30a4d00f4c1ff403d3033900f4c229403d3012900f4c0c8c03d305b900f4c04e403d304c500f4c025c03d3040300f4c073c03d3052f00f4c033403d3010d00f4c0e7c03d303a100f4c17a403d301e90132c13ac04cb09d50132c0c7c04cb03110132c274c04cb043d0132c172404cb05110223407a60e4601e9838c807a6092e01e9818b807a6063a01bc804bc0c8c012f06b9004bc18ec012f0653004bc294c012f05c7038c40016074a0005820a800160496000581708001615ee000580028025e00ee0097816e8025e012e01e981c9807a6124a01e9859c807a6165201e981c7807a605220508804bc0b84012f0af7004bc0014012f0077004bc0b74012f02df004bc01bc012f0221004bc0e94012f0415004bc1d1c012f024b004bc025c03d301cb00f4c099403d3021900f4c054403d301ab00f4c100c03d3052f00f4c0e8403d303a700f4c07a404d30c590134c273c04d30a2f0134c049c163d0265804b8099605c20265857b80996000a0265803b8099605ba0265816f80996043e026580378099600da0265811080996074a026583a380996072a026581c880996082a0265812580996041a026582288099604ca02698133809a610fa026984e7809a6151a0269809c809a60aa2026985e3809a6164e08b48133c039c04cf068f0133c0f0404cf01550133c246c15f9) (ReplayFast.packedGroup 3 0x415002ec0b8400bb0af7002ec0e5c00bb080b002ec0e6400bb03ed002ec154c00bb005d00a6c273c029b03c700a6c049c029b014d00a7c142c029f01a900a7c01dc029f02df00a7c0b74029f0a8d00a7c07a4029f014f00efc0734163d01a98285806a6071601a981cb806a6073201a981d2806a6074601a98124806a615ee01a9803f806a602c201a98118806a6035201df86388077e039a01df86438077e0a1201df80a782c7a02c300d500b0c01fc02c3008100b0c0e5c02c3039900b0c0b8402c30af700b0c073c02c3009d00b0c301402c305ad00b0c14bc02c300c701cf4053617e6014d83a380536072a014d80018053600d2014d802e80536078e014d81c580536072e014d81cc805360746))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa780648029e082a00a7859c8029e124a00a780738029e000a00a780358029e074600a781248029e05c200a7857b8029e0a1600a784d98029e107e00a783458029e071200a7838e8029e0bd600a6802ec2fcc00bb0035002ec000c00bb00c9002ec001400bb006f002ec01a400bb006d002ec088400bb03a5002ec0e8c00bb0747002ec0e5400bb) (ReplayFast.packedGroup 1 0xa780438029e00fe00a780408029e00ba00a781c98029e071e00a781c58029e17e600a7801a8029e0006))))
def a11 : List (Nat × Nat) := [(2,0x7141f80f1060026410004101f80ec03a011), (46,0xcba0c004c820008203b0180074030011), (75,0x1ac0cba1c507883201700b705802b4152086), (83,0x5041800ac04c820008203b0180074030011), (100,0xe283f01800ae04c820008203f01d80c003a011), (161,0xd6065d0e283fc1f80f006002f816e0b1054827c132036), (176,0x32e974038a14107e038010004f02080c003a011), (177,0xed66b032e87141fe0fc07203841800be04001c40a004101800a403a011), (244,0x1cfc1fc0fc06001f80f0011), (306,0x38a0f106782bc15809f02080d8062011), (307,0x5fa078838419e0c506002f81700b7057826405001e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x581248001605c20005857b8001606ea000580418001601160005804680016000a005d81e38017605b6005d802e8027e078a009f80e58027e011e009f81e18027e02a2009f804f80326014200c98054803260b7a00c9800b803260172059c8050c1a5c0143038b0050c0e3c014303930050c0e5c014303990050c1d1c014303950050c0e440143038d0050c28540143039f0050c0e94014303a30050c09240143068d0050c1a4c014302eb0050c2b64074d009f80468027e0116009f803f8027e0e8e009f81ca8027e0722009f81c68027e082a009f81248027e05c2009f857b8027e12ba009f860f8027e180a009f83438027e015202ea8047c0b3c011f00870047c0204011f0259002c4017617e6005d83a380176072a005d8001801760d2e005d81c580176000a005d81e38017615ee005d81ba801760112005d803f80176071e005d81c980176072e005d81cc80176074a005d81d1801760722005d81c6801760496005d8124801760032005d8379801760066005d833d8017612ce005d8344801760786005d81dd8017600ba008f80cb8023e011e009f850a8027e03ba009f85528027e0e3a009f80ac8027e09d6009f80c28027e0af6009f857382eca011f00190047c2bdc011f03750047c0b84011f0031014f401760006005d85f9801760e8e005d81ca801760722005d81c68017615ee005d81ba801760112005d81d1801760032005d8379801760d12005d81dd801760d2e005d81d28017600fe005d8019801760786005d833d801760716005d800280176078e005d816d8017601fe005d806a80176071e005d81c980176072e005d81cc80176006a005d8125801760492005d84ba80176039e005d83808017614de005d814f801760d72005d8311801760c76005d82b0801760766005d81e080176142a005d838e8017610ca005d81ff801760142005d804f801760a76005d81cf801760c6e02508002c2bdc000b03750002c020c000b00810002c000c000b06970002c0e2c000b038f0002c0e4c000b03970002c0e64000b0bf30002c0e94000b03a30002c1d1c000b03950002c0e44000b038d0002c092c000b02490002c0b84000b0005002ec16f400bb0021002ec005c00bb0b97002ec307c00bb06c3002ec1e8400bb066b002ec0f1400bb01dd002ec25bc00bb0693002ec2bd400bb0337002ec055400bb091b05cd4001615ee000581ba80016010e0005803f80016010200058001800160d2e000581c58001617e6000581d2800160746000583a380016072a000581c880016071a000581258001605c20005800280176078a005d814c801760522005d81e1801760782005d80058017604b2005d8273801760ad6051e8002c2bdc000b03750002c0224000b007f0002c000c000b06970002c0e2c000b038f0002c0e4c000b0bf30002c0e94000b03a30002c00d4000b07470002c0e54000b03910002c0e34000b02490002c0b84000b00190002c1bcc000b00330002c19ec000b09670002c1a24000b03c30002c0eec000b0005002ec0174011f063b0047c3014011f05610047c0774011f02230047c0cdc0295005d804480176074a005d81d1801760496005d8124801760806005d82bd801760afe005d8175801760e3a005d80968017602ee005d80f68017609ae005d811981c82000b0af70002c0dd4000b007f0002c0e8c000b00190002c19ec000b00d50002c0e2c000b038f0002c0e4c000b07470002c0e54000b03910002c25d4000b01cf0002c29bc000b063b0002c1584000b03c10002c088c000b033700a54000e17e6000381d28000e006a000383a38000e072a0003820a8000e04960003857b8000e0006000581108001600d60005803780016000a005d802e8023e043a008f80298023e00a2008f80278023e1862008f804780326167200c9859480326185e00c9819c8032604a602808047c1b64011f05850047c0e94011f03a30047c0e5c011f063f0047c1ae4011f06230047c1f2c011f063b0047c18b4011f03990047c2144011f03b50047c0e74011f07230047c2344011f03ed0047c16cc011f05bf0047c2304011f012f0047c04e4011f03bf0047c030c011f04970047c2e34011f009d0047c082c011f00cd0047c0434011f062f0047c17a4011f00070047c0ee4011f013301d64017617e6005d801a801760006005d8002801760442005d81d2801760746005d820a801760496005d81248017605c2005d857b801760192005d802e8023e0726008f84928023e1672008f81c78023e024e008f80738023e0252008f80478053600ee014d816a8053605ba014d828480536052e014d809f805360a16014d800580536014e014d862b8053618aa014d805780536029a014f83218053e0cb6014f84448053e10a2014f810b8053e088a014f810581e5a029b039300a6c0e3c029b038b00a6c2bdc029b0c6d00a6c2414029b04a901cf4029e0cba00a7805e8029e017600a781f68029e0db203be8047c0174011f03930047c0e3c011f038b0047c2fcc011f04150047c000c011f0b390047c0ce4011f09250047c04a4011f00350047c0324011f00e70047c0e94011f01270047c0014011f006f0047c01a4011f006d0047c0884011f03a30047c092c011f020d0047c2f84011f00810047c0214011f00d50047c03cc011f010b0047c029c011f02970047c023c029b050900a6c0b14029b014d00a7c0734029f017300a7c06b4029f049700a7c12dc029f035b00a7c0d7c029f014900a7c12d4029f0a9500a7c0c3c029f014f00d4c196c035309d100d4c213c0353045d00d4c18f40353058700d4c0674035304d104044053e0726014f81c78053e0716014f820a8053e0492014f81708053e15ee014f86368053e120a014f83078053e073e014f80638053e0bd2014f80618053e0b5a014f824f813e2029b02dd00a6c2fa4029b0be300a6c25ac029b03a300a6c0b14029b068d00a6c0e84029b0bef00a6c0b64029b069100a6c30dc029b00d900a6c1e34029b083b00a6c144c029b058100a6c038c11fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d8002801761016005d83a380176072a005d81c880176071a005d8106801760032005d80f1801760cf6005d823a801760d0a005d82c2801760e62005d82b080176000e054c8002c000c000b06970002c0e2c000b0bf30002c0e94000b03a30002c1d1c000b03950002c0e44000b038d0002c1054000b024b0002c0b84000b0af70002c001400bb0069002ec2cc400bb0b2b002ec0f1c00bb0299002ec0a4400bb03c3002ec279c00bb03c1002ec002c00bb0077002ec020400bb007f002ec021c00bb04e7002ec147c00bb025902b54001600060005834b800160716000581c7800160726000581fe8001617e6000581d28001607460005801a800160e8e000581ca800160722000581c680016082a) (ReplayFast.packedGroup 2 0x326074a00c981d180326041a00c985f08032615ee00c9822f80326039e00c98311803260c760892804fc01fc013f038d004fc2574013f0c1f004fc06fc0d0d005d857b8017606ea005d8079801760112005d803f8017617e6005d81d1801760006005d834b801760716005d81c7801760726))))
def a12 : List (Nat × Nat) := [(1,0x60026410004101d8074030011), (2,0xf1060020008203b0180074030011), (46,0x18008002080f80760300178074030011), (71,0x5d20a082d813004f02280f807803b01c00dc06002d0100074030011), (79,0x17e8ba25a72aa050419e0c505b82bc0a004f02280f807803b018008003a011), (80,0x155438a14107f03f0180098040010407c03c01d80dc030011), (83,0x38a0f0070014409e011), (100,0xcba1c50b003f01c00c005f02dc13e098040010403a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5180018014604920051812580146049a005185118014614220051820b80146006a0051820a8014605c2005181068014617c20051857b8014601020051803f8014601060051804280146010e0051804480146011a00518028801e60726007981c7801e60a02007984c8801e6071600798347801e600420079800a801e6120e00798366801e60fea00798361801e6107a00798478801e60b3a0079823d801e60d16007984b9801e6184600798176801e60712007981ea801e60e3a0079825d801e6005e00798000801e60c16007985288159a00a3008d0028c092400a3024b0028c093400a30a230028c284400a307470028c0e5400a304150028c0b8400a30af70028c014400f303c5003cc0e2c00f3068f003cc008400f306c5003cc1a2c00f30389003cc01dc00f301ff038e401de15ee00778124801de010200778361801de0fea00778010801de072e007781cc801de01060077820a801de184a00778210801de0a5e007782ce801de08f6007781cf801de184600778176801de0a52007782b0801de018a07e88028c092400a3024b0028c093400a30a230028c284400a300050028c014400ef0733003bc0dc400ef0183003bc2aac00ef0a03003bc1a6400ef01fb044840146010e0051857b8014600a20077801b801de0b8600778504801de0a8209928028c092400a3024b0028c093400a30a110028c288c00a300050028c1a3c00a3010b0028c020400a3023d0028c1d1c00a303950028c0e4400a304150028c0b8400a30af70028c25dc00a303c30028c0b7400a3015b0028c0d1c00a309430028c013400a304030028c15fc00a3067f0028c107c00a3052f0028c0e7c00a305e90028c013c00a308690028c0e8400a304d90028c1bec00a308c70028c2e4c00a3099f0028c1da400a302290028c00f400a3040d04cd4013e022a004f80858013e0ef6004f80818013e0c4e004f83848013e094205288026c042c009b007f0026c0204009b0a230026c2844009b024b0026c0924009b039b0026c1ae4009b06230026c1584009b0bf50026c0eac009b08650026c0ffc009b054f0026c24fc009b07ad0026c07ec04e9000580418001601020005820a8001604920005857b8001600420005800a800160d86000582ce8001608f6000586118001605da00058403800160a5200058297800160ac2000581cf80016018a07e88001c2fcc000707470001c0e54000703910001c10540007024b0001c0e94000700030002c1a5c000b038b0002c0014009b021d0026c0134009f00510027c0f14009f03c10027c013c00ef0069003bc2cc400ef025501e34013e17e6004f83a38013e072a004f80018013e0d2e004f81c58013e000a004f80268013e078a004f80298013e043a004f81c78013e0726004f81d28013e006a004f81708013e15ee004f8027801de0b0a0077800f801de0d720077831d801de00f20077816f801de0b220077812e801de163a068c8027c000c009f06970027c2fcc009f07470027c0e54009f03910027c0014009f004f003bc0f0c00ef0051003bc0f0400ef038b003bc013400ef03c5003bc087400ef038f003bc0e4c00ef03a5003bc0e8c00ef0035003bc0e3400ef024b003bc0b8400ef0af7003bc072c00ef005d003bc0f1c00ef02db003bc01e400ef0083003bc027c00ef05bd003bc0a8c00ef00a1003b4027e002e009f805c8167200ef02e1003bc2bdc00ef02db003bc01e400ef008d003bc01fc00ef024b003bc0e9400ef021d003bc017400ef01cb003bc0c8c00ef004f003bc014400ef0397003bc0e8c00ef0415003bc092400ef0127003bc0a8c00ef0147003bc0bac00ef0197003bc18fc00ef06b9003bc18ec00ef0647003bc04d400ef054b003bc0c6400ef01b5003bc0ecc00ef0651003bc003400ef084d003bc121c00ef02010320401760396005d819180176066e005d809f801760832005d848d8017614a6005d838d80176029204428002c000c000b06970002c0e2c000b038f0002c0e4c000b03970002c0e64000b0bf30002c0e94000b03a30002c00d4000b07470002c0e54000b03910002c0e34000b04150002c0b84000b020d0002c2f84000b0af70002c001400bb080b002ec017400ef0221003bc01a400ef006b003bc01bc00ef0b31003bc2cac00ef01f3003bc0f1c00ef0693003bc049c00ef0a15003bc1cc400ef0133003bc1ae400ef0623003bc18ec00ef0893003bc117c00ef00cd003bc228c00ef0c67003bc0e9c00ef02df003b4017617e6005d81d1801760006005d834b801760716005d81c7801760726005d8002801761016005d81cb801760732005d801a801760e8e005d81ca801760722005d81c6801760492005d81708017615ee005d81ba801760102005d8041801760116005d80858017600ba009f81e28027e013e00b181e3802c605b600b18047802c6019200b1850a802c60e6200b18050802c6026600b181cf802c60bd200b18057802c602f200b182de802c6002e00b18330802c6160200b1838e802c60d1203ba8057c1d1c015f03950057c0e2c015f03c50057c0e94015f038f0057c0e4c015f063b0057c1c6c015f06b90057c2bdc015f03750057c01fc015f03a30057c202c015f08c10057c0334015f0a6f0057c02c4015f00af006b4032600fe00c9857b803260bd6029e804fc2fcc013f0747004fc0e54013f0003004fc1a5c013f038b004fc0174013f03c5004fc2bdc013f0375004fc0454013f010b004fc03cc013f00d5004fc021c013f007f004fc0204013f03a3004fc0e3c013f0393004fc0014013f080b004fc0e5c013f0399004fc0ff4013f03a5004fc00d4013f0391004fc0e34013f024b004fc0924013f02e1004fc027c01930a150064c1cc4019302590064c0ba4019301750064c04cc019306b90064c18ec0193071b0064c2304019300cd0064c29bc019300c900a6c005c0b79013382bd804ce0afa0133838e804ce0d1203ba8066c0e2c019b038f0066c0e4c019b03a50066c1d1c019b03950066c1ae4019b063b0066c058c1181) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x26f0058c0104016300670058c107c016307530058c060c016304990058c0db41871009f84ae8027e05ba009f816f8027e05ae009f816a8027e0492009f81258027e049a009f85118027e1422009f83a38027e072a009f81c88027e082a009f81068027e17c2009f857b8027e0d1e009f83458027e0042009f800a8027e11e2009f855c8027e00f2009f82018027e0a5e009f81cf8027e106a009f82b68027e161e009f8061819ca00f3068f003cc0e5c00f30399003cc0fb400f30553003cc212400f3024b003cc092400f3020d003cc0e6c00f3063f003cc1ae400f30623003cc18ec00f30561003cc0eac00f30865003cc0ffc00f3000d003cc320400f300a5003cc248400f3084701d44014617e6) (ReplayFast.packedGroup 2 0x58c0e5c016303990058c0fb4016305530058c2124016302490058c092c0163024d0058c288c01630a110058c1d1c016303950058c0e44016304150058c2bdc016309770058c0f040163000b0058c23bc016300370058c287c016300210058c128c016307690058c0ea40163))))
def a13 : List (Nat × Nat) := [(1,0x30010004101d8074030011), (2,0xcba1c50a083f010004802080f8076030017807c03a011), (38,0x3581974aa81c50a083f01e20cf06082b410808002700f805e029010007803a011), (39,0x1ac428208003f81f40b404501f00f007602f), (40,0x2820f106782dc15c099040010407c03b0180074030011), (46,0x78833c18a0b705802bc15a0a9), (59,0xcba5540e285041f8080024010407c03b018007c03a011), (60,0x6b032e9740aa81c507e03c419e0c1058027810007803a01200760300100074028011), (79,0x65d2e8155038a0fc078833c18208002080f807603901800bc03a011), (87,0x1dacd605d12aa87141fe0fc078030017c080038810407c03001700b003a011), (88,0x32e974438a0fc078833c18209903c010407c03b01900c005e0280120074028011), (100,0x2aa050416c050027811408203b01b80c003a011), (153,0x6b12e91554130018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a10058c14bc077d00518028802c6000600b1801a802c617e600b18170802c617c200b1857b802c6016200d7803e8035e05a600d7816a8035e05be00d7816e8035e01ae01518479805460222015180aa805460716015184e680546002e015080aac2fcc02ab003500aac000c02ab005100aac0b8402ab0af700aac02c402ab007d00aac0b7c02ab011100aac2f8402ab02d300aac0b5402ab02dd00aac035c02ab08f300aac105c02ab074700aac0e5402ab039100aac092c02ab03c500aac006402ab015100aac25dc02ab000b00aac17c402ab023b00aac235c02ab08e500aac0e9c02ab01ef00aac05ac02ab04c300aac2d0402ab097f044a40546072e015181cc8054600060151801a8054617e6015181708054615ee015184e68054600420151801480546121201518482805460c8e015181cf80546074e015182fa805460766015180a780546033208ae80a7c0e5c029f039900a7c2c24029f0a89051f400a6072e002981cc800a6066a00298125800a615ee0029863e800a60a5e002981cf800a6074e002980fc800a60052014f80a68053e027a014f80d08053e148a014f82648053e029e0151852b80546033208ae80a7c130c0efd014d8584805360f4a01ce8014c0e5c005303990014c2bdc0053062d0014c191c00530c050014c17d40053002900a6c0ecc029b096f00a6c0664115d011181cb80446077a011186068044617a20111820180446044a01118501804460a5e011182b6804460bfe03a6806bc0e5c01af0399006bc000c01af0335006bc2fcc01af0417006bc00d401af024b006bc092401af02e1006bc2bdc01af020f006bc284401af0137006bc04a401af098d006bc2ad401af0205006bc035c0223038b0088c25cc02230c790088c002c0223022f0088c2284022308cf0088c25d40223078b0088c271c022300270088c0444029b06a500a6c073c029b009d00a6c1ae4029b064900a6c14bc029b039f00a6c0e84029b049905dd4035e17e600d780018035e026e00d784c68035e040a00d781258035e066a00d780948035e156a00d782748035e082e00d783a38035e072a00d781c88035e078a00d7806b8053612ee014d81e0805360016014d82f8805361402014d842e8239201af0bf3006bc000c01af0137006bc263401af0205006bc092c01af0335006bc04a401af0ab5006bc13a401af0a11006bc083c01af0397006bc0e6401af0417006bc00d401af0c79006bc08bc01af08a1006bc233c01af00d700a6c2414029b02d900a6c28fc029b039f00a6c0e84029b011703be4035e12ea00d784728035e049200d7857b8035e138a00d7852d8035e039e00d7804e8035e0c7e00d7835c8035e0c9200d786028035e0a5e00d782d48035e022200d781cf8035e0eb603a08058c0144016300030058c00d401630bf30058c1d1c016303950058c1054016302490058c0b8401630af70058c02040163007f0058c020c0163008d0058c035c016303c50058c0e2c016300b100a6c1a3c029b002100a6c1b0c029b06c500a6c1a2c029b038900a6c0524029b001700a6c1674029b066100a6c1884029b071d0602405260e8e014981ca80526078a014981c58052614460149827a8052612120076806bc020c01af007f006bc020401af0003006bc00d401af0bf3006bc1d1c01af0395006bc0e4401af038d006bc092401af0af7006bc035c0293012700a4c02540293001900a4c04fc02930c4300a4c191c02930a6f00a4c1e2c12ed013f803f804fe15ee013f8124804fe0032013f84b3804fe0cf6013f806a804fe0112013f8170804fe180a013f82b2804fe00ee013f8201804fe0afe013f8175804fe039e013f8576804fe025a013f80f7804fe02d6013f843c804fe0466013f843082742012b010b004ac0204012b0397004ac092c012b0249004ac2bdc012b0a23004ac0ef4012b0c0d004ac2f44012b0913004ac0014012b0095009fc280c027f0273009fc0edc027f0271009fc17a4027f0505009fc04f4027f0571009fc27bc027f019f009fc0d5c10ed0127803f8049e01020127820a8049e0492012781708049e15ee012783478049e002a012780028049e0fea012783618049e1446012782b28049e0a72012785f18049e17220c4a806bc022401af0087006bc01fc01af0081006bc2fcc01af0417006bc000c01af0035006bc092401af02e1006bc2bdc01af0a11006bc05a401af0019006bc2e8c01af0967006bc02c401af00cd006bc002c01af0037006bc14dc01af04e7006bc12f401af09b3006bc264c01af0823006bc0bfc01af03d1025f4033600fe00cd857b803360cf600cd806a803360e8e00cd81ca80336072200cd84bb80336078600cd82cb8033602b600cd81a3803360ac200cd81be8073a0163024b0058c0cd4016301290058c04dc01630ab50058c2844016304170058c0584016308cf063c4019e00fe0067857b8019e0492006785088019e0032006784b38019e02d2006780448019e05c2006786028019e0806006782bf8019e05d6006780968019e04660bac8028c000c00a300350028c2fcc00a304150028c092c00a302490028c0b8400a3020d0028c2bdc00a3024d0028c284400a300510033c01f400cf02d10033c0b7400cf009f0033c0e4c00cf038f0033c140400cf09910033c25cc00cf00670058c00dc124d009f816e8027e05be009f816b8027e05aa009f81248027e0496009f81268027e1446009f85088027e0e8e009f81ca8027e15ee009f81cb8027e0732009f804f802c6078a00b183f5802c6071600b18284802c6143e00b181d3802c60a5e00b18482802c608060078804fc0e5c013f0399004fc0b74013f02df004fc0b54013f02d3004fc0b44013f0249004fc092c013f024d004fc288c013f0a11004fc1d1c013f0395004fc0e44013f0415004fc0834013f0be1004fc2bdc013f00b1004fc1a3c013f009f0066c0084019b09090066c2414019b08f10066c0e6c019b06b90066c188c019b063b0066c0e9c019b0ab90066c0eac019b08650066c0ffc1241) (ReplayFast.packedGroup 4 0x30bf30000c105c000300030000c1054000302490000c0b840003020d0000c2f8400030af70000c0144000303930000c0e3c000305010000c0e2c0003004b0000c1a3c000300210000c0054000308f10000c25cc000302dd0000c01f4000300810000c01fc000300830000c0214000300890000c0234000307f50000c1b0c000309070000c16740003082b0000c1bcc000306cd0000c308c000302ed0000c1a2c000303d50000c0e24000304bb0000c1c740003002f0000c000401370773004dc182c01370575004dc29440137009b02b34012e071e004b81c58012e0a02004b80018012e066a004b85f98012e082e004b801a8012e0496004b81708012e15ee004b81078012e1422004b809b8012e0252004b800c8012e156a004b863c8012e1142004b84678012e009600d180588034600fa00d1816e80346132200d184b980346007e00d180688035e0f1600d7816c819720163038b0058c2bdc0163007f0058c03540163067b0058c0b640163065d0058c157c0163078b0058c17b412e5004b82808012e0032004b81c78012e0492004b81708012e15ee004b80588012e00fa004b816a8012e05ba004b84c88012e12e6004b80208012e007e004b80258035e001600d7829b8035e0bb200d784b38035e17ca03f28058c156c016300190058c09240163020d0058c2bdc0163007f0058c022401630a7d0058c259c01630c090058c3054016303ed0058c02ec0163))
def a14 : List (Nat × Nat) := [(0,0x7882dc15c099040010407c03b0180074030011), (20,0x65d2aa07141f80f106082dc13c09904001e009e04101f00ec06001f00e805002200e), (37,0x63405b82b813e099040010407c03b0180074030011), (51,0xcba5540e285041f80f106a030416e09f040010407c03b01800bc03a011), (74,0xcba1c50a083f01e20ce0608278132080027010407c03b01800bc03a011), (79,0x32e87141f80f1067830415c099040010407c03b01c80c003a011), (88,0xbf05550e285041fc0fc070030409e041018007402200e), (102,0x65d2e887142820fc078830417c099040013c082030016007402200e), (136,0x32e87141f80ce06082640f004e02080f803a011), (147,0xcba5d00e285041f809e040010407c03b01800bc03a011), (159,0xcba5540e285041f80f106082dc13c080027810407c03b01800bc03a011), (164,0x32e87142820fc06702b810004e02080f8076030017007c03a011), (166,0xd6265d2aa07141f80e0040013c07c03b010007c03a011), (167,0x1974ba05550e2838010007d028013c07802000f8074034014)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd785ea8035e0d0600d784678035e162a00d7858b8265a00cf00010033c1a5c00cf038b0033c0e3c00cf03930033c000c00cf00350033c2fcc00cf07470033c0e5400cf03910033c0e3400cf04150033c0b8400cf0af70033c00a400cf00190033c019c01af05bd006bc008401af08ef006bc25dc01af0215006bc0b7401af01dd006bc04fc00f9006780008019e00520067800c8019e0006006785f98019e0492006781258019e049a0067834b8019e0716006781c78019e0726006783a38019e072a006781c88019e05c20067857b8019e02d2006780338035e00fa00d781698035e05be00d7816e8035e13ce00d784bb8035e161a00d780058035e0be200d7846b8035e11ca00d781d38035e03de00d785a082eb200cf00010033c00a400cf00190033c1a5c00cf00030033c00d400cf0bf30033c1d1c00cf03950033c0e4400cf038d0033c0b8400cf0af70033c020400cf00870033c022400cf0ba30033c1a2400cf03bb0033c019c01af01dd006bc1c7401af0259006bc205c049d0067806a8019e00fe006781c58019e071e006781c98019e15ee006780338035e152600d783418073a005306970014c0e2c0053038f0014c0e4c005300030014c00d400530bf30014c1d1c005303950014c0e440053038d0014c1054005302e10014c2bdc00530a110014c288c005305bd0014c0084005300050014c23bc0053007d0014c0b7412ed0001800180006006a000185f980006082a000181708000615ee00018000800a6005e002980148035e072600d781c78035e071600d783478035e004200d780a78035e05ba00d7803e8035e00fe00d780418035e011a00d783628035e0d1600d781c48035e01ae0151800b805460b2e01518330805460e3a00d0806bc0b8401af0af7006bc2fcc01af0415006bc000c01af0001006bc00d401af0029006bc0e4c01af038f006bc00bc01af038b006bc1a3c01af0021006bc053c01af02dd006bc01f401af0167006bc288c01af00d700684053e02ce014f857b8053e12e6014f82848053e0016014f83de8053e042e08aa806bc008401af038b006bc105401af0081006bc020c01af008d006bc1b1401af068b006bc0e2401af071d006bc0afc01af0661006bc26cc01af0677006bc1bd401af0205006bc142c01af0217006bc26f418e900d181c980346071e00d181c5803460d1e00d185f980346082e00d180018034605c200d1857b8034600a200d1803e8034605aa00d1816e8034612e600d1863f8142200a3055b0028c0e4c00a3038f0028c000c00a30bf30028c105400a302490028c0b8400a30af70028c020400a3007f0028c020c00a300850028c023400a307f50028c1b0c00a306cd0028c108400a3059d0028c20ac00a30c230028c0bb400a303d50028c0f4c00a304bb0028c20bc00a302bb0028c003400a3000b0028c0b8c00a309730028c0b740c1500298017800a602ce002983a3800a6072a002981c8800a6082a00298170800a615ee00298028800a601a20029806b800a600420029800b800a60052014f80a78054600fa0151816e8054612ee015181e0805460016015183de80546042e08aa80a7c1d1c029f039500a7c0e44029f038d00a7c0924029f0af700a7c0204029f007f00a7c020c029f00cd00a7c19ec029f0c4300a7c1b1c0ac100d780178035e00a200d780688035e02ce00d783a38035e072a00d781c88035e071a00d781248035e05c200d7857b8035e029e00d7803e8035e010200d7803f8035e010600d7806b8054618860151835c805460c76015183238054613d201518102805460f1600cc80a7c0e5c029f039900a7c0fb4029f055300a7c2124029f016700a7c055c029f033500a7c1d1c029f039500a7c0e44029f02e100a7c2bdc029f02d300a7c0b7c029f02dd00a7c20dc029f097700a7c0f04029f083300a7c002c029f0a1700a7c0fec029f08ab00a7c21cc029f020500a7c1354029f021700a7c1da4029f03a900a7c17dc029f041f00a7c19a4029f040302b04035e02ae00d781258035e049200d781708035e15ee00d7803f8035e01aa00d786028035e0aca00d782f58035e039e00d781758035e0cf600d780fd8035e17aa00d785768035e10f20c268068c0e5c01a303990068c105401a302e10068c2bdc01a3068f0068c008401a300170068c00a401a30be90068c242401a3096b0068c2f8c01a30b910068c241401a3062d0068c191c01a30c4b0068c0e7c01a3007d0068c0b5401a302df0068c17d401a3014f0068c0e9c01a303b30068c0664115d0029800b800a605c20029857b800a6014a0029803e800a605aa0029816f800a2014b02490052c0b84014b0af70052c01fc014b0c1b06024014602ce005180ab80146066a005183a380146072a005181c8801460496005181708014615ee0051851180146152e0051829780146073e0051802880296014a00d1812980346111e00d1804d8034601a200d781e08035e075600d7816e8035e0a1a00d7803e8035e001a00d780628035e010205dc8052c2a5c014b052f0052c0e7c014b02490052c0b84014b0af70052c3034014b0bd10052c1f9c014b01110052c0314014b04230052c2ea4014b02410052c254c014b02050052c029412a100d1851180346005e00d180b38034602ae00d1819a803460e8e00d181ca80346072200d181258034605c200d1857b8034604a600d1844780346078200d1816e8034600fa00d1804380346013600d1813580346001a00d18501803460a4200d1813680346068e00d1809e8262201370377004dc108c12c5005180ab8014600f2005184848014200f30397003cc1ae400f3063b003cc258c077900518017801460d1e0051801080146152e005182d6801460d160051829780146073e005185118014602ce005180ab8014605c2005185f08014615ee0051803b8014600fa0051816a8014605ae0051816f801460222005181d380146111e0051803c80146106a005182b680146161e0051854582a22005f024b0017c04dc005f0c770017c0c440c49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13f81c6804fe05c2013f857b804fe1446013f803c804fe0266013f803b804fe03ce007c806bc2fcc01af0747006bc0e5401af0001006bc1a5c01af038b006bc019c01af03c5006bc0e3c01af0393006bc000c01af0391006bc0e3401af0a11006bc079401af00d7009fc04cc027f01dd009fc1ae4027f063b009fc0814175100d781708035e15ee00d785f98035e000200d7834b8035e071600d780018035e0e8e00d781ca8035e00ce00d781e28035e03c200d7803e8035e01aa00d7803f8035e072200d780f28035e078200d785088035e02ce00d780ab8035e071e00d781c98035e006a00d781258035e049200d782b28035e180a00d786438035e05d600d780e78035e016e00d780f78035e0392) (ReplayFast.packedGroup 2 0xa7c005c029f069700a7c0e2c029f038f00a7c0e4c029f000300a7c2fcc029f074700a7c0e54029f039100a7c0e34029f02e100a7c2bdc029f008100a7c021c029f00a500a7c0774029f025900a7c085412ed013f834b804fe0716013f81c7804fe0726013f8001804fe006a013f85f9804fe0e8e013f81ca804fe0722))))
def a15 : List (Nat × Nat) := [(0,0x3c416e099040010407c03b0180074030011), (20,0x26010004e02080f80760300178074030011), (23,0x38a0c105b82bc13e099), (40,0xcb85540a0820009004101f00ec06c03000f8074030011), (51,0x3c416e08002080f80760300178074030011), (60,0x358197438a0c105b82c015e04e), (77,0x71419e0c906082dc1600af), (82,0x32e955038a141027810407c03b018007c03a011), (104,0x65c2aa02dc13c080024010407c03b0180074030011), (107,0x3c416e09f040010407c03b0180074030011), (159,0x16e0b0057826010004e02080f807603000f8074030011), (167,0xa0826010004f02080f807603000f8074030011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24b0026c0924009b0af70026c0254009b004d0074c100c01d3052f0074c0e7c01d305e90074c233401d300c30074c15b401d301fb0074c04f401d30a1d0074c15c401d3064f0074c2f6c123100c38061812320013036f0004c002408dd004d81cb801360496004d835c801360c46004d831d80136077a004d81ff80132013f0747004fc0e54013f038b004fc0f1c013f008b004fc01fc013f0415004fc21f4013f0391004fc0924013f0af7004fc259c013f029f004fc0254013f03c3004fc002c013f04e7004fc11dc013f03f3004fc25b4013f02b902f140256044e00958085802560102009585118025614220095819f8025602ae00958125802560492009585f08025615ee009580268025608060095829780256073e009583d680256181a009585768025603960095831980256012a009f80bd8027e02fa009f85728027e125a009f849f80d32012b0227004ac055c012b024b004ac072c012b0633004ac0d1c012b033f004ac0df4012b088b004ac15b4012b04eb004ac2a2c164d004d81cb801361446004d80ab801360496004d81cd801360d72004d831d80136077a004d81d58013610e6004d85128013602fa093e801bc0204006f0397001bc0e64006f0a23001bc2844006f0af7001bc1a3c006f0077001bc2424006f0905001bc1584006f039f001bc03140fd1002d8000800b60006002d801a800b617e6002d83a3800b6072a002d81c8800b6071a002d8124800b605c2002d857b800b6006e002d834b800b60716002d81c7800b6078e002d81e2800b60726002d816d800b60052002d800c800b600fa002d8047800b600fe002d8042800b60112002d84bb800b601ae002d82f7800b6005a004d837f8013601d2004d83058160a006f0747001bc0e54006f0415001bc0b84006f0af7001bc04fc006f003b001bc0134006f0095001bc01f4006f02d5001bc0b6c006f02dd001bc0f1c006f050f001bc25cc006f038b001bc002c006f0037004fc20140d1d0095801d802560e8e009581ca802560722009581c68025604920095857b8025601020095803f802560106009580428025601120095804a8027e0716009f81e38027e078a009f816d8027e059e009f800c8027e01ae009f84b38027e0806009f82bf8027e1886009f80968027e00b2009f83df825da012b0083004ac0204012b003b004ac1d1c012b0395004ac1054012b0249004ac0b84012b0af7004ac049c012b068f004ac143c012b0021004ac0294012b0017004ac1fd4012b06c3004ac1074012b0be3004ac2e441895003b820a800ee0492003b8170800ee041a003b857b800ee0726003b81c7800ee0a02003b8281800ee0716003b816d800ee059e003b8347800ee00fa003b8494800ee0042003b800a800ee0102003b8041800ee0116003b8046800ee00760095820e8025609c6009583ac802560cc2009583618025618460095832a81f92009b02e10026c2bdc009b004d004ac01f4012b02df004ac027c0221004d851180136027e004d83a380136072a004d8125801360492004d80a4801360716004d81e280136000a004d804a80136009a015183998054606e2015180c180546155601518501805460d32015180fd82242009b07470026c0e54009b038b0026c0f1c009b02db0026c0f14009b00850026c0e44009b02490026c2bdc009b004d00a8c150402a3036f00a8c284c02a302b500a8c1ba412ed004d83a380136072a004d81c580136078a004d803f801360492004d857b8013612ce004d80268054609ce015184c980fca009b0a230026c1d1c009b03950026c0e2c009b03c50026c0014009b03c70026c0b3c009b02db0026c0234009b008b0026c0224009b00850026c0e44009b04150026c092c009b02e10026c2bdc009b09770026c0f0c009b09f30026c1efc009b015b0026c0d1c009b06190026c187c009b05830026c250c0099014980468052614460149820a8052605c20149857b80526024e01498347805260292015180108054600ee015180ff805460d8a0151838e805460d160388809fc08f4027f0249009fc0b84027f0af7009fc2844027f013f00a8c0e4c02a3038f00a8c140402a3050300a8c0e2c02a3001900a8c0b6c02a302cf00a8c01f402a3001100a8c01fc02a3008500a8c022402a3008b00a8c042c02a3097300a8c259c02a3067b00a8c2e8c02a305ef00a8c00b402a3059700a8c1bfc02a3055f00a8c03a402a3005700a8c182c02a3030900a8c151c02a303df00a8c0f7402a303eb00a8c0e7c02a305cb0171404fe0492013f8125804fe1422013f8126804fe041e013f819f804fe0e8e013f81ca804fe05c2013f857b804fe027e0151803e8054605a60151816d8054605be0151816e80546151a015181e3805460a1e015184b98054602ba015181c580546003201518005805460be20151811d8054611ae015184728054611b6015181d38054603de015180b880546178e0151830281ec2027f0a11009fc1d1c027f0395009fc0924027f02e1009fc2bdc027f007f009fc021c027f0089009fc019c027f038b009fc0f1c027f03c5009fc0064027f0967009fc035c027f0403009fc15ec027f057f009fc19fc027f02eb009fc14bc027f0171009fc0e7c027f00cd009fc0864027f0037009fc1714159500d783a38035e072a00d781c88035e15ee00d783238035e0f1600d78537825da00cf01370033c284400cf01610033c07ec00cf08cf0033c27bc00cf0067006bc242401af0653006bc06641565006784678019e13de006783418019e00fe0067809b8019e1422006781248019e05c20067857b8019e0aca006786028019e0bd6006781d58019e05d60067833d8019e0a1a006780cc82e12000300030000c2fcc000307470000c0e54000303910000c0e34000304150000c0b8400030af70000c000400cf06970033c0e2c00cf0067006bc0f1401af0157006bc059c01af00d7009fc16f4027f0021009fc04fc02a3014f00a8c01f402a302dd00a8c279c02a3097700a8c22ac02a3000b00a8c085c0f79) (ReplayFast.packedGroup 3 0x9f804f803a6040a00e98026803a6078600e9804a803a6080600e98297803a6073e00e982f4803a6119a00e98093803a60f5a00e98606803a6039600e88093c002c024f02cf0093c01fc024f0af70093c0024141500e98085803a601aa00e98040803a6144600e98508803a6049600e98124803a615ee00e98113803a60f5a00e98319803a615da00e980748049e113a0127845c809aa01d3022f0074c21b401d306eb02b640256072e009585118025602ae009581258025607360095835c802560c460095831d80256077a009581d58025607fe009585128025602fa098e8026c0b3c009b02db0026c042c009b00d50026c022c009b00810026c288c009b0a110026c055c009b04150026c21f4009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c70026c042c009b00810026c288c009b0a110026c0e44009b0af70026c013401c307390070c1ccc01c303c30070c0dc401c3000b0070c2aac01c300e103d54027e0e8e009f81ca8027e006e009f81c58027e078e009f81678027e05b6009f80858027e0116009f80408027e1446009f80ab8027e0722009f820a8027e0492009f857b8027e00ee) (ReplayFast.packedGroup 0 0x26c1d1c009b03950026c0e2c009b))))
def a16 : List (Nat × Nat) := [(0,0x1e20b7040010407c03b0180074030011), (4,0x110060814006002000e804401e005), (22,0x1e20ae040010407c03b0180074030011), (27,0x65d2e807142820fc040013808203e01d80c003a011), (29,0x32e071416c0ae04f020008203e01d80c003a011), (38,0x1974ba25550e285041f80f106082d815e099040013808203e01d807803a011), (51,0x32e974038a14107e03c418209f04c820008203e01d80c003a011), (74,0x6b032e87141e20c1057823809c041), (79,0xcba5540e285041f80f106082d815e099040013808203e01d80c003a011), (97,0xb002000fa06102c014004001d), (107,0x3581974ba21c5088030409e041018007402200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaed001cc013c0073013d001cc2d740741002d81cb800b60732002d81f6800b60aa6002d8085800b600fe002d8040800b60492002d8170800b615ee002d831f800b6140e002d82b0800b60a82002d816a800b6001a002d84d4800b6070a002d83d6816ca000300030000c00d400030bf30000c1d1c000303950000c0e440003038d0000c0924000302e10000c2bdc000300010016c00b4007300390026c1a5c009b038b0026c0e3c009b03c70026c0e4c009b02db0026c01f4009b00810026c021c009b00d50026c042c009b01150026c013400ab008f002ac053c00ab0977002ac085400ab0055005bc04cc016f01dd005bc081401990055800180156005a0055801c8015617e6005583a380156072a005581c880156071a005581708015615ee00558000801560d2e005581c580156078e0055816d8015600fa0055802680156029e005582de8015602da0055803f80156071e005581c980156006a00558124801560192005582b280156180a0055805d80156016e005584ba8015605d60055847680156162a0055809d80156039209ae8026c0b84009b0af70026c2fcc009b07470026c0e54009b00010026c00e4009b06970026c0e2c009b03c70026c0b6c009b007d0026c0e3c009b03930026c00b4009b00030026c00d4009b03910026c0e34009b0a110026c288c009b00950026c16f4009b0133003b400e6005a003985f9800e6082a00398000800e610fa00398001800e6006a00398124800e605c20039857b800e6067e00398026800e60072005581c980156071e005582818015607160055816d8015600fa005580088015601020055806a801560a160055802a8038617d200e184b58038617c600e185c88038601c200e9800b803a60d860c4a8070c0d1c01c3068f0070c1cdc01c30a590070c306401c301f90070c07bc01c30b270070c0b6401c306430070c21cc1579005580018015617e60055801a80156000200558016801560072005581c980156071e0055857b8015605c20055812480156009a005582818015605b60055803e80156071600558008801560a16005581a380156022a0055803f8015601020055819f8015602ae005581068015617fe00558064801560bd6005581f6801560176005584b38015600aa00e1810780386004200e1858d803860d8600e185be8038612e200e180b780df200ab068f002ac1cdc00ab0a59002ac306400ab03bf002ac07e400ab01ef002ac107c00ab052f002ac0e8400ab0a99002ac0e7c00ab01030376400e6009a0039819f800e60e8e003981ca800e6082a00398124800e605c20039857b800e600aa0039803e800e605aa0039816d800e605be0039816e800e6151a003981e3800e612e6003981c5800e6001600398045800e60d1e00398010800e6002e00398402800e60b4a00398239800e60a2e0039801c803860c8e00e180158038606e600e18484825b2011701570045c092c0117016d0045c019c011704030045c14bc011703a70045c07e4011701b30045c2a84011708a90045c103c13f9006780b68019e0d720067831d8019e10e609fc802ac013400ab0747002ac0e5400ab0391002ac0e3400ab02e1002ac2bdc00ab0081002ac021c00ab00d5002ac042c00ab0115002ac015400cf00670045c022c01c302050070c038401d3001700664038601aa00e1804180386010200e180ab80386082a00e1812580386049200e186218038605d600e180e78038602da00e180f780386039200e185ea803860d0600e18467803860f32090e8066c0e5c019b03990066c055c019b07470066c0e54019b03910066c0e34019b024b0066c0b84019b0af70066c1ae4019b06230066c1924019b063b0066c18b4019b08730066c028c019b07390066c17a4019b00cd0070c0f0c01c309b30070c20fc01c3071d0070c1a1c071100cd84398033602ae00cd844d8033602de00cd80be803360d3a00cd848c8033609ba0bb88051c1f4c01470abd0051c1b94014703c10051c0f0c01470217035e4022e00aa008b806a8022e0106008b803f8022e0102008b80ab8022e0e8e008b81ca8022e0722008b81c68022e0492008b81708022e15ee008b833d8022e01ae008b86218022e05d6008b80e78022e026e008b80b68022e0392008b84678022e019a008b83d18022e0d8e0b2e8033c1d1c00cf03950033c013400cf00550033c0e2c00cf03c70033c0b3c00cf02db0033c01fc00cf02490033c0b8400cf0af70033c301400cf05eb0033c016400cf02eb0033c05bc01990055804080156082a005581248015605c20055857b8015600ce0055834780156014a0055800b801560fea005583618015612d6005585f18015617220c4a8026c086c009b023d0026c1054009b02490026c0b84009b020d0026c2bdc009b0a110026c013400ab0393002ac0e3c00ab0503002ac0e2c00ab02db002ac0b3c00ab068f002ac01f400ab0929002ac008400ab0081002ac020c00ab0085002ac022c00ab008d002ac0b2c00ab04e3002ac1b3400ab0791002ac1a2c00ab0389002ac027c00ab0be3002ac1c7400ab0abb002ac150c00ab0661002ac26cc00ab094b002ac0154014709730051c13040147001b0051c0c0c014709ed01ed4027e15ee009f81248027e05c2009f816d8027e00fa009f80408027e0d86009f80418027e0042009f820e8027e09c6009f803f8027e1446009f820a8027e0ab6009f85f38027e17d6009f82108027e0d92009f847e8027e0eb2009f814f8027e0bba009f800e8027e1846009f80518027e07ae04948026c1d1c009b03950026c092c009b02e10026c2bdc009b00950026c100c009b052f0026c0134013f007d004fc0b7c013f0a8d004fc0444013f0a1f01d340136012a004d8201801360a5e004d81cf801360e8e004d81ca801360492004d857b801360102004d8041801360116004d808580136006e004d81c580136078e004d804f80136009a00e18361803860bd200e18294803860caa00e1800e8146a012b0397004ac18ec012b03bd004ac1c6c0129) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x907001cc20f40073059d001cc20ac007303cf001cc0bb4097500058511800161422000580858001615ee0005839e800160e8e000581ca800160722000581c680016072e0005801b800160732000581c580016078a00058002800e60072004d83b3801360e66004d839c801361906004d81b880136074e004d855580136061a004d806281e0200730a23001cc001400730a11001cc042c007300f3001cc02240073007f001cc020400730af7001cc1cf400730747001cc0e5400730391001cc0e3400730249001cc0b840073095d001cc1a1c00730389001cc00b400730403001cc15fc00730585001cc107c0073052f001cc1da40073039f001cc2814007307fb001cc17a400730227001cc28340073) (ReplayFast.packedGroup 2 0x580008001600060005801a8001617e6000583a380016072a0005800a80016006e00058002800a607160029801480f12002b0bf3000ac288c002b0a11000ac0224002b0083000ac2bdc002b0393000ac00ec002b038f000ac1404002b0417000ac0344002b038b000ac2fa4002b096b000ac2f8c002b068f000ac00540073))))
def a17 : List (Nat × Nat) := [(0,0xf1040010407c03b0180074030011), (2,0x50415c080027010407c03b0180074030011), (22,0x3581974afc5540e285041f80f0040012008203e01800bc03a011), (51,0x358197438a0f106082bc15209f), (69,0xcba1c507883041700b605782a413e078), (74,0x358197438a0f106082bc09c041), (79,0x155038a0b604001c80e004e02080f8076037018007c03a011), (81,0xbf45d109603b81c80c105802bc13e08e042010403a011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b839e8006e026e001b84d88006e11c2001b84678006e16de0a9c8007c2fcc001f00070007c0004001f080b0007c03cc001f007f0007c0014001f0af70007c000c001f00350007c1cf4001f07470007c0e54001f03910007c0924001f02e10007c0294001f0c050007c17ac001f0c870007c100c001f057f0007c1614001f02eb0007c1e2c001f052f0007c1f8c001f09770007c0e9c001f03ef0007c1a5c001f068f0007c1cdc001f0aeb0007c2d0c001f072504704001e000a0007810d8001e15ee000780018001e006a000780008001e0e7a000785f98001e0496000781708001e1422000785118001e001e000781c98001e071e000781c58001e0d2e0007819f8001e000e001b803e8006e05b6001b816f8006e05ba001b83268006e0a06001b81d38006e0a12001b80688006e120a001b80a98006e04a605068003c2fcc000f0a110003c003c000f03930003c0e3c000f038b0003c1a3c000f00210003c288c000f00050003c086c000f00030003c1054000f02490003c0b84000f0af70003c0204000f00830003c0214000f008d0003c1fd4000f06c30003c1b14000f068b0003c0e24000f0007000dc2f8c00370a69000dc1c74003702bf000dc1984003709b3000dc252c00370677000dc1bd400370973000dc006c003b0307000ec0b74003b09ed000ec1304003b009901714001e17e6000785088001e001e000781c98001e071e000781c58001e0d1e000781708001e082a000780468001e0d9a0007857b8001e0492000780408001e0d86000783fa8001e01060007803f8001e0042000780018001e0d2e0007819f8001e1446000780288001e01a2000785f38001e17d6000782108001e013e000780038007611fa001d82ec8007608ee001d823a800760eb2001d810480076003a002381038008e0402002385078008e184600238235814fa001f0bf30007c288c001f0af70007c000c001f00350007c0004001f073d0007c0b84001f000f0011c01f4004702d50011c0b5c004702df000a4003e15ee000f80018003e006a000f80008003e0e7a000f85f98003e0492000f80858003e001e002382018008e0b0a002382978008e073e002381d38008e05be002381868008e007a002382728242a001f0bf30007c00d4001f00030007c0004001f00050007c008c001f00370007c0e2c001f010b0007c03fc001f008d0007c0214001f007f0007c0204001f03970007c0e64001f03ed0007c154c001f0a230007c2844001f0af70007c1cf4001f07470007c0e54001f04150007c0924001f02e10007c18fc001f06490007c18ec001f05610007c0ef4001f071b0007c0034001f003b0007c00e4001f094b0007c11d4001f046f0007c0f1c001f02b70007c0104001f00210007c1e44001f07e90007c003c009706c50025c0314009703cd0025c25840921004183b3801060e720041806d81eaa0047010b0011c288c00470a110011c2bdc0047073d0011c0924004700770011c008c008304030020c16140083041f0020c14bc008307690020c0e7c0083030d0020c13940083090b0020c0b7c007b00ff001ec278413350023801b8008e0716002380468008e00fe002381cb8008e0732002381f68008e0aa6002385118008e15ee0023839e8008e0e8e002381ca8008e07220023820a8008e0492002381708008e18020023831f8008e0ac2002380068008e0072002381e38008e059e0023801d8008e14160023823a8008e08de002384bb8008e0ad600238011800f6057a0060801dc042c00770081001dc02fc007707ad02d9400e6072e003981de800e60c760039835c800e60e8e003981ca800e6072200398170800e6152e003980b3800e6142e00398297800e611160bae8002c0004000b00030002c00d4000b0bf30002c1054000b02e10002c0834000b0af70002c00140073007d001cc0b4c007302db001cc0b7c007302dd001cc00e40077003b001ec0e4c007b038f001ec140c007b038b001ec25cc007b0697001ec0864007b000b001ec012c1339003b857b800ee0e7a003b81d3800ee0a5e003b8201800ee0e8e003b81ca800ee0722003b81cb800ee0d72003b83e5800ee0732003b81ce800ee0fee003b8424800ee16d2003b81d4800ee01da003b8078800ee180a003b8482800ee0716003b84bb800ee0af203c4801cc0b8400730af7001cc00140073007d001cc0b74007302df001cc0b5c007302d5001cc000c00730035001cc00040073073d001cc2fcc00730415001cc1d1c0073020d001cc284400730a23001cc005400730393001cc00ec0073038f001cc2644007300d1001cc0e2c00730973001cc01040073068f001cc002c00730959055640056074e00158297800560806001581cb800560d72001583e5800560ac2001581cc80056073a001583fb800561092001581d48005601b607448002c0004000b00030002c00d4000b0bf30002c1054000b02e10002c2bdc000b00810002c01fc000b00870002c0224000b008d0002c03cc000b00ff0002c042c000b0005000ac005400730393001cc0e3c00730501001cc26440073038b001cc006400730ba3001cc1a5c0073067b001cc1a2c00730389001cc00e4007b02c5001ec1c74007b078b001ec19dc007b0973001ec00f404bd0039857b800e600320039833d800e60492003984b3800e6049600398106800e617fe003982b2800e618120039860a800e607da00398113800e6017a00398053800e60aa600398513800e6027a003982df800e603e2003985ee800e6170a09d6800ac2bdc002b073d000ac1d1c002b0395000ac005400730029001cc0e2c007303c5001cc078c00730019001cc161401ad002981cb800a607320029820a800a605c20029857b800a61212002985c8800a614d200298482800a6171a002981cf800a6074e002985a9800a60bd200298082800a605be00298186800a601ca002983c1800a60f9a0029832f826e2002b080b000ac1d1c002b0395000ac0924002b020d000ac2bdc002b0c05000ac3024002b0585000ac078c0789) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xff0006c042c001b00070006c003c001b00290006c0e5c001b03990006c020c001b007f0006c0014001b021b0006c1d1c001b03950006c0e44001b038d0006c1ae4001b06490006c18ec001b062d0006c035c001b02050006c005c001b000d000ec1584003b0223000ec0074004702e50011c1ce400470c830011c2d4c004707930011c0e9c004700e30011c1804004707cd0011c0b7c004706bf0011c2b240047016f0011c07c4004709990011c163c1205001d85f9800760006001d80038007600fe001d801a800760002001d857b800760e7a001d804080076011a001d80798007601fe001d808580076001e001d80148007601ae001d8102800760c5a001d831d800760c92001d8311800760d72001d81cb800760732001d804380076000a001d810d800760e8e001d81ca800760722001d81c68007605c2001d80b6800760036001d850a800760e62001d812c8007616a6001d848180076047600a28006c001c001b0bf30006c000c001b007f0006c00d4001b00010006c2bdc001b073d0006c0204001b008d0006c03cc001b00ff0006c042c001b000f0006c00a4001b00d70006c005c001b02050006c18b4001b063b0006c1924001b06230006c1ae4001b03970006c0e64001b00870006c0014001b07470006c0e54001b03910006c0e34001b02e10006c0034003b0041000ec05b4003b001b000ec2854003b0731000ec0964003b039f000ec2d9412ed001b81cb8006e0732001b808a8006e15ee) (ReplayFast.packedGroup 1 0x6c2fcc001b00350006c0004001b0af70006c000c001b073d0006c0204001b008d0006c03cc001b))))
def a18 : List (Nat × Nat) := [(2,0xae040010407c03b0180074030011), (3,0x80027010407c03b0180074030011), (6,0x1ac0cba141040010407c03b0180074030011), (7,0x1974aa8141040010407c03b0180074030011), (10,0x65d0e283f01f00f004001e00e80480100074028011), (13,0x65d0e285041f80f007203501820be04f826411c08404001900a804f02080f8076030), (20,0x1974ba05550e285f02f017009d04701f80f8078020009e04101f00ec06001d), (29,0x1cfc2820fc07802000a204d022808003a011), (30,0x1ac428208003e81e40d004501d80e004001d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34f0026c0d44009b03210026c0614009b01830026c0d4c009b0aa30026c260c009b06c10026c0f8c009b013d0026c13b4009b09bf0026c0eb4009b031b04554012e121a004b80ea821320083068f0020c0e2c008308730020c055c008307470020c0e54008306230020c035c0083003f0020c032c008300f90020c041c008300410025c0e7c009703a10025c07bc009709850021c188c008708730021c0e9c008709870021c0c34008704490021c08fc008704890021c1384008702350021c1584008704410021c08e40ccd00418311801060d1e004184398010602ae004181cb801060732004183a380106072a004181c880106071a004181258010615ee004182978010619060041804e8010603f6004184bd801061232004181e0801060dee004181e1801060d7a004180058010611ee0041810b801060ad6098a801bc2f84006f020d001bc00e4006f09d9001bc1d1c006f0395001bc1c94006f00370020c2ea4008303c701c5400e602ae00398125800e617aa09e4801bc2764006f0725001bc0884006f0249001bc0b84006f020d001bc2bdc006f0697001bc1cdc006f09cd001bc3214006f0029001bc25d4006f0037001cc2424007301cf001cc032c181100378392800de0052003784ba800de04920037835c800de0c4600378439800de136200378470800de157a00378117800de054a003781d0800de055600378285800de0a5e003784e381eea005306830014c233c1361001d8003800760002001d80378007600d6001d80348007600da001d80018007617e6001d83a380076072a001d820a800760496001d8412800761652001d8595800760c72001d81cb800760716001d819a800760732001d834b800760e6e001d809480076156a001d863c800761142001d8467800760b6a001d81d080076053a001d82978300a000f00030003c0004000f00710003c01bc000f006b0003c01b4000f02210003c00d4000f0bf30003c1d1c000f03950003c0e44000f04150003c0b84000f0af70003c2844000f0b310003c2094000f09cf0003c2494000f068f0003c0cfc000f09d90003c003c000f073d0003c001c003b001d0014c100c0053067f0014c107c0053052f0014c1da40053039f0014c0c34005300230014c08640053000b0014c0374005309ad0014c1b8400530c0d0014c242c0053071b0014c285c005303c10014c1bdc005306150014c1ee4005308e30014c03c4005300430014c03f40053049d0014c172c005306170014c15ec1509002381868008e0e8e002381ca8008e0722002381708008e041a002385f08008e12ee002384818008e07860023806c8008e004600298606800a6017e0029806d800a6018a0a868011c222c0047088f0530400761422001d849280076072e001d81cc8007607da001d82a9800760e8e001d81ca80076104a001d84ec80076139e001d8511800760442001d81c8800760736001d81de8007600f2001d835c800760c46001d82b080076001a001d81d580076112e001d80bf800761206001d84638007601be001d8078800761122001d81e0800761666001d83bc81db2001f09d90007c2844001f00710007c0884001f024b0007c08f4001f01570007c0254001f00050007c25a4001f04030007c1a84001f00f90007c14bc001f03a10007c1bec001f01c90007c2f54001f09990007c309c001f0a1b0007c0814001f08790007c3034001f0787013840036072e000d851180036077a000d803c800360d72000d82b080036112e000d8481800361202000d806f8155a000f0af70003c1cf4000f0a110003c1a3c000f0a230003c1d1c000f03950003c1614000f02790003c09dc000f05630003c01e4000f09ad04814001604960005812480016047a000580ab80016012a000584b480016080600058350800160a5e000581d0800160df6000580e48001617aa000584c382602000300030000c00d400030bf30000c0b8400030af70000c0004000b00050003c001c001b000d0007c01f4001f02d50007c0b5c001f02db0007c0b7c001f02dd0007c003c003b0393000ec0e3c003b0503000ec0e2c003b0973000ec1424003b000b000ec0794003b0a17000ec1a3c003b0c7f000ec0814003b0021000ec0b140b49000f857b8003e0e7a000f81d38003e0a5e000f82018003e072e000f863d8003e0d72000f83248003e0f96000f83168003e0732000f81ce8003e076a000f83fb8003e0fa2000f84248003e16d2000f81d48003e01de000f808c8003e01ea000f80878003e0bd2000f82aa8003e013a000f82728003e0772000f83b68003e075e000f80d28003e02de000f80f88003e10ea000f80ed810ca001b00070006c0014001b00010006c000c001b00350006c2fcc001b04150006c0924001b02e10006c2bdc001b00810006c0034001f03930007c0e3c001f038b0007c1a5c001f000f000ec2fa4003b096b000ec2f8c003b0b91000ec00740047068f0011c005c004706c3062540076067e001d81c7800760716001d810d8007615ee001d839e80076082a001d8125800760492001d81708007617c2001d80b680076026e001d80178007610fa001d82818007605b6001d80088007612e6001d82b7800760a16001d810a80076068e001d8593800760302001d839280076003a002381908008e0306002381a98164a003b0137000ec26c4003b08e1000ec233c08ad000f81c58003e00fe000f81248003e041a000f857b8003e0aca000f82f58003e1812000f833d8003e017a000f80538003e0cba000f836c8003e164a000f85138003e184a000f83478003e02da000f84678003e0e4a09b08006c042c001b00ff0006c03cc001b008d0006c020c001b00810006c001c001b00050006c2bdc001b00030006c00d4001b00010006c1cf4001b0bf30006c1d1c001b03950006c0e44001b038d0006c0924001b02e10006c003c001b00290006c0e2c001b000d000ec100c003b0585000ec04cc003b0c43000ec14bc003b07e3000ec00bc003b039f000ec0e9c003b03c7000ec0b7c1469) (ReplayFast.packedGroup 3 0x9d9001bc001c006f0071001bc01bc006f0069001bc01b4006f0221001bc00d4006f0bf3001bc1d1c006f0395001bc0e44006f038d001bc1054006f020d001bc2f84006f023d001bc055c006f0039001bc21cc006f00370020c2cc4008309cf0020c1a3c00830bb10020c0cfc0083038b0020c0814008300410027c100c009f057d0027c1a84009f052f0027c1a1c009f03a10027c0e24009f004b0027c013c00a304c304c24013e0af6004f838e8013e0806004f82978013e067e004f84398013e02ae004f81248013e0496004f81268013e17c2004f857b8013e009a004f86138013e130e004f843c8013e1302004f84ba8013e020201ae8026c0cfc009b08730026c055c009b024b0026c0924009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38d0020c09240083020d0020c2f84008309cd0020c00bc008301e50020c07d4008303c10020c0104009f04030027c04cc009f052f0027c321c009f00ed0027c2d8c03ed0041801780106072e004181cc801060d7200418311801060c92004184f5801060c02004183498010604c60041833a8010601da0c04801bc000c006f0001001bc0074006f) (ReplayFast.packedGroup 0 0x20c1c940083080b0020c2bdc0083073d0020c1d1c008303950020c0e440083))))
def a19 : List (Nat × Nat) := [(0,0x40010407c03b0180074030011), (2,0xcba1c50bc03c41820be05c02dc15e08003f0138082038), (3,0x40013808203b0180074030011), (6,0x6b032e98d8ba21c5096030417c0b705782100e204e01e00c005c011), (7,0x65d0e283f01e20c105c02dc15e08003f013808203f018007803a011), (14,0x57020008203b0180074030011), (17,0x1974ba21c506082f816e0af04202000fa079038813808203001700b003a011), (20,0x3841820be04f826411c084), (27,0x65d078820008203b0180074030011), (28,0x1c507883941820af04e02400fc03f), (32,0x65d0e283f01e00c105f02dc15e09f04202000fc04f02080d806002e00f0074030011), (33,0x3b59ac0cba1c50be05e02000ff07c03c41c80be05c02dc1600af04001f407001d), (37,0x10007f83f01dc0ea07202f81740b7), (38,0x65d2bf155038a10007f83e01e20eb072035419c0c105f02dc15e09e04c824011e084)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b10020c027400830a9d0020c201c00830c2d0020c07c40083016f0020c21d4008308790020c1f7c00830c270020c20b4078d002b848f800ae0e8e002b81ca800ae0722002b85f0800ae000e002b84db800ae002e002b8488800ae071e002b81c9800ae02be002b848e800ae00e6002b810e800ae0496002b8170800ae15ee002b801580106078e004180208014608060051848480146029a0051829780146073e005180278014602de005180268014606fa005181a38245a009f00210027c2e54009f03a10027c1674009f01030027c019409e5004d81be80136065a004d850e80136027a004d80fd80136067e004d80e48013617aa004d844c8013612f6004d81f480136069e004d825982ad2008307470020c0e5400830be10020c2444008303c70020c0b3c0083091f0020c005c008300210020c0e3c008303930020c0e5c008303990020c09240083024b0020c0934008300750020c01cc008304150020c0b8400830af70020c19240083062d0020c191c0083063b0020c007400830b090020c29c40083005b0020c0194008300b50020c033c008307910020c13cc008300610020c02740083030b0020c218c008306d30020c1864008300b30020c1aa400830301002b400ae0e8e002b81ca800ae0722002b85f0800ae000e002b84db800ae1222002b81c7800ae0726002b819f800ae0492002b8125800ae123e002b8126800ae02be002b848e800ae00e6002b810e800ae15ee002b81fc800ae00560041831d8010612360041848480106029a0041848b80106068e037c8015c09240057024b0015c247c0057024d0015c2f840057091d0015c0fe4005707470015c0e54005703910015c001c005709b70015c24440057038f0015c0e4c0057033f0015c057c005700730015c087400570af70015c00ac0083057d0020c24240083014d0020c1a2c008301fb0020c0df40083013d0020c0e240083032d0020c0d1c008306b70020c285c00830aa90020c0fec0083097b0020c2954008308730020c13540083004d03bf400ae0492002b8125800ae123e002b8126800ae17c2002b848e800ae07f2002b800b800ae0042002b8488800ae071e002b81c9800ae072e002b81cc800ae0e8e002b81ca800ae0722002b80af800ae00ea002b8039800ae043a002b820a800ae05c2002b857b800ae0c5a002b8323800ae003a002b8584800ae14e2002b80158010600ca004180678010601f6004180848010602260041836280106013a0041829780106073e00418063801060ab60041801b8010607420041826e801060a5a0c32801bc0e3c006f0393001bc1ae4006f0873001bc188c006f0417001bc07bc006f098500214007617c2001d848880076071e001d81c9800760c46001d835c80076123a001d810e800760e8e001d81ca800760722001d81258007603f6001d848c8007612f606b68003c2f84000f09110003c0e3c000f03930003c0e5c000f03990003c0924000f024b0003c247c000f024d0003c2474000f00730003c014c000f021d0003c1d1c000f03950003c05b4000f0abf0003c00bc000f03c70003c0b3c000f0007000ec1614003b06b9000ec18ec003b09fd000ec1c94003b023b000ec21d4003b0029000ec2d2c003b011700dc4001e026e000780178001e067e000781258001e0492000780458001e00ce000782018001e0a5e000781cf8001e061a000780038007609d6001d82118007613aa001d82748007611ce001d8550800760dba001d84e9800760412001d827e80076046a001d81098007601ee05f88003c019c000f04030003c14bc000f039f0003c0cfc000f002f0003c022c000f016d0003c092c000f02490003c0b84000f0af70003c1c94000f00290003c2204000f09750003c06bc000f056d0003c1fbc000f0bd50003c0404000f010d0003c26540741000180018000617e60001820a800060002000780368001e003a000784ec8001e000e003781c9800de124a0037859c800de071e00378392800de071609cc8003c000c000f00010003c0074000f09d90003c001c006f0071001bc01bc006f006b001bc01a4006f006d001bc0884006f0035001bc2fcc006f0747001bc0e54006f0391001bc0e34006f0415001bc0924006f0af7001bc00dc0083073d0020c202c008300410027c273c009f068f0027c013c00a304030028c15ec00a3057d0028c161400a3041f0028c14bc00a306870028c1da400a3039f0028c0e2400a3030d0028c1c7400a30051002ac25dc00ab000b002ac1b8400ab0549002ac242c00ab00ed02c74014601b20051864380146004e0051807c80146020e005182f4801460cbe005184f0814a2009f068f0027c2bdc009f073d0027c1054009f004f0028c081400a300d70028c009c00a300cb0028c03b400a300f90028c041c00a30051002ac2da400ab0b59002ac0e7c00ab03a7002ac038c00ab00e5002ac0c3400ab05e9002ac1e0c00ab07cd002ac132c00ab065f04dc401460c460051835c801460db20051813d80146013a005180f88014610f20c268027c1ae4009f068f0027c202c009f0af70027c1cf4009f03970027c0e64009f07470027c0e54009f03910027c0b84009f0a170027c0f04009f004f0028c014400ab0b35002ac21d400ab017f002ac240c00ab0901002ac012c00ab000b002ac08dc00ab059f002ac158400ab07f9002ac1ea400ab00e5047d401460d3a005181d080146180a0051807682da2009f06230027c1ae4009f03970027c0e64009f03ed0027c1b64009f07670027c09ec009f0c030027c2cd4009f03bf0027c05fc009f087906134010613b20041812480106049600418126801060442004183a380106072a004181068010617c200418392801060082004f81e38013e0716004f834b8013e0e6e004f8027801460642005180c380146030a005180c18014606a6005184ee8014613b60051843a8014602a608708027c00a4009f0af70027c1cf4009f09b10027c2384009f022f0027c0a9c009f02a50027c0aa4009f02ab0027c1c0c1711) (ReplayFast.packedGroup 4 0x703970001c0e6400070bf30001c0e94000700010001c250400070a650001c091c000707470001c0e54000703910001c092c000702e10001c2bdc0007063f0001c1ae4000706230001c1924000706470001c18ec000708650001c0ffc00070c8b0001c0e84000702b30001c26d4000700030003c0e2c000f03c50003c0064000f06af0003c30f4000f07b50003c01fc000f00470003c0f0c000f007b0003c1ac4000f01c10003c0b74000f040b02d84000e072e000381cc8000e0002000385328000e17e6000381d28000e0d72000384328000e1916000381d08000e0566000384da8000e0496000383118000e0c76000381ff8000e0c920003831f8000e07da000384a08000e048e000381708000e15ee0003834b8000e120a000385fd8000e180a0003849b8000e00fe000380238000e179a0003803d8000e0d62000380d98000e05ba027e8000c2fcc000307470000c0e54000303910000c2f8400030af70000c00d4000300030000c0004000f00530003c247c000f00730003c01d4000f091d0003c057c000f09110003c1a5c000f038f0003c0e4c000f03970003c0e64000f03ed0003c154c000f00070015c26dc005700170015c00ac008305850020c1b64008307f70020c16cc008306b90020c188c008306490020c18b4008305330020c06c40083066d0020c218c0083005b0020c033c008301130020c174c0083))
def a20 : List (Nat × Nat) := [(0,0x10004101d8074030011), (1,0x1ac0cba0fd078830016e0ae04f810407c03b0180074030011), (14,0x6b00e283c41c20c10420104062011), (27,0x1dacd606362fc87142f817807f83c41820be05c02dc1600af04001f407001d), (38,0x7f83c41c20c506082f816c0b005782a413c099), (39,0xed665d0e283f80fa04f01f00f0076037010007c03a00e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5581cc8015607da005581d2801560002005584a080156048e005583a380156072a005581258015605c20055857b801560d2e0055802a801be073e006f849d801be023a006f8037801c6077e0071851f801c60ec200718602801c610c60071803f801c6008e0071832c801c611ea050e8037c04e4146d006180bb82742006b068d049e4000e17e6000380008000e1282000385328000e048e000383a38000e072a000381c88000e071a0003820a8000e0492000381708000e15ee00038001800d6006a006182338018600c2006f8201801be0afe006f8037801c60716007181e2801c6078e0071800c801c60cb200718040801c600fe00718041801c6010a00718044801c612ce00718621801c608220071846e804b200df0bf30037c0e9400df00010037c299400df04030037c14bc00df03a10037c071c00df09410037c091c00df07470037c0e5400df024b0037c0b8400df0af70037c1a5c00df09090037c1a3c00df00a50037c01ec00df021f0037c0b7c00df0a8d0037c0e9c00df0bc70037c016c00df01d9042140186072e006181cc80186074a006183a380186072a0061820a8018605c20061857b801860c92006186228018607420061802a801860716006181c780186078a006181e3801860032006185ce801860cb20061804482362006b0003001ac2fcc006b03a5001ac0004006b0941001ac1d1c006b0395001ac0e44006b038d001ac092c006b02e1001ac2bdc006b00350030c100c00c3057f0030c018400df038b0037c0f1400df03c70037c006400df06590037c01fc00df00850037c022400df067b0037c00cc00df03c30037c0d2c00df01c10037c01b400df01330037c159400df0b150208401b614ca006d8201801b60a5e006d81d0801b6048e006d85fd801b61266006d81b2801b60da2005a8030c2fcc00c303a50030c000400c30a650030c00d400c304030030c14bc00c303a10030c06b400c301c70030c15fc00c300030030c08f400c309410030c091c00c3024b0030c092400c302e10030c2bdc00c306970030c242400c30bfb0030c304400c309750030c24cc00c303650030c0d1400c306790030c016c00c301d90030c1e7400c308b10030c08cc00c303790030c06ec00c301890030c1fbc00c3037f0030c2a8c00c304250030c1c2c00c3022b0030c08b400c303690030c032c00c300d30030c271c00c305650030c23d40509005b81a28016e06ca005b84428016e0cfa005b821d8016e03a2005b843f8016e109e005b80db8016e03ae005b81aa81092006b0003001ac2fcc006b0001001ac2504006b0247001ac1d1c006b0395001ac0b84006b0af7001ac1ae4006b0647001ac00d400b7038b002dc0f1400b703c7002dc006400b70659002dc01fc1879003585f9800d6082a00358000800d600060035801a8016e0c76005b83118016e0d72005b81cb8016e0732005b81d28016e1282005b81238016e0496005b81708016e15ee005b834b8016e17f6005b802a8016e00ae005b81d38016e05be005b80908016e00f6005b851f8016e00fe0c04802bc29cc00af079d0442401560c920055831f80156072e005581cc801560e8e005581ca8015605c20055857b8015605660055848280156136a005586028015600fe00558023801560cb2005583588143a006b0649001ac0e5c006b0399001ac2504006b0a65001ac1d1c006b0395001ac0b84006b0af7001ac1194006b03a1001ac009c006b038b001ac0e3c006b03c5001ac0f1c006b0019001ac2e74006b0659001ac022411b1002785328009e0742002782978009e0c76002781258009e074a0027835c8009e0c46002781ff8009e10ca002784628009e0e46002781cb8009e0732002783168009e076a002784288009e07da002784a08009e048e002781708009e15ee0027834b8009e120a002785fd8009e025e002786028009e126e002781df8009e088a00278013800d600fe0035853a800d604160035803d800d605aa04708001c2fcc000703a50001c0004000709410001c2994000707470001c0e54000703910001c0b8400070af70001c000c006b0035002ac100c00ab057b002ac15f400ab052f002ac0e8400ab0041002ac0e2c00ab03c5002ac015400af0b97002bc01ec00af02df002bc0b7400af03a7002bc0f0400af01d303a740156000200558532801560742005585f980156074a00558123801560e8e005581ca801560722005581c68015605c20055857b801560b7a005583438015607120055838e8015600a6005581d38015605be0055809080156183a007a8029c071c00a7076f0029c130c00a7085f03604014614ca00518201801460a5e005181d080146048e0051812580146188e0051862c80146034e09328020c2fcc008303a50020c000400830a650020c100c0083052f0020c0e84008301c70020c2504008302470020c0b8400830af70020c1a5c008309090020c1a3c008300a50020c01ec008302df0020c0e9c0083076f0020c130c0083085f0360400d60006003585f9800d6074a00358000800d6128200358123800d60e8e003581ca800d6072200358125800d605c20035857b800d60d7200358311800d60c8e0035831d800d610ca003581ff800d6006a004181c580106078a0041800c80106187a0041803f80106007e0041803d8010611920041816e801060782004185d9801060816004180ac801060472004182f080f0a006b0bf3001ac0e94006b06b9001ac2194006b063b001ac0004006b0941001ac191c006b062d001ac1f2c006b0649001ac188c006b063f001ac0e5c006b0a65001ac091c006b02e1001ac0834006b0af7001ac1a5c006b068f001ac29dc006b002b001ac0e84006b085f001ac1b04006b01d7001ac1dbc006b01d9001ac2134006b03a7001ac213c006b02df001ac062c006b012b001ac1c54006b007b001ac066c1701002b81cb800ae0732002b8297800ae120a0c7c8001c2fcc000703a50001c000400070a650001c000c005704030015c14bc005703a10003c071c1915) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4130038c2f2c00e300610038c01bc00e306970038c04cc00e3038b0038c0f1400e303c70038c0b6c00e306590038c023c00e300890038c032400e303c30038c1f6400e304d30038c06cc0ae5006f809c81d0a00ab0bf3002ac0e9400ab0001002ac0e5c00ab0399002ac0fb400ab0553002ac000c00ab0035002ac06b400ab01c7002ac250400ab0247002ac1d1c00ab0395002ac0e4400ab024b002ac0b8400ab0af7002ac1ae400ab0623002ac191c00ab063b002ac018400ab00550037c0e2c00df03c50037c0f1c00df00190037c196400df007f0037c022400df00330037c29bc00df03c30037c0f0400df015905194015617e60055831d801560c9200558311801560d720055831f80156072e) (ReplayFast.packedGroup 2 0xab0bf3002ac0e9400ab0001002ac0e5c00ab0399002ac0fb400ab0553002ac000c00ab0035002ac071c00ab0941002ac299400ab0247002ac1d1c00ab0395002ac0e4400ab038d002ac092c00ab0249002ac0b8400ab0af7002ac06b400ab00550038c100c00e3052f0038c0e7c00e3093b0038c047400e3056d0038c2bd400e3))))
def a21 : List (Nat × Nat) := [(1,0x32e83f41e20c0057010407c03b0180074030011), (3,0x7141fe0fd078833c16e09f), (19,0x6b032e974038a0fe07e83c41800be04f820408203e0180074030011), (21,0x3b51974ba01c5027810407c03b018007c03a011), (26,0x1cfc1fc0fc0600204082011), (32,0x1ac4cba5d007e83c41800b704f010407c03b0180074030011), (40,0xd621c507e83b819e0be05b8264102041), (41,0x8003fc1fa0f9078833c16e099), (42,0x32e83c41800ae04f810407c03b0180074030011), (43,0x8003fc1fa0f907883901a80c506002d8132084), (45,0x8003fc1fa0f9078836818a099), (48,0x8003fc1dc0e406f035016e09f), (54,0x1ac41fa0f1076033c18a0bc04f8264102041), (55,0x3e41e20e106f034013e099)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b0023c11ac008f0145036d400860806002182c2800860a5e0021808d80e7a00330bf3000cc0e9400330001000cc0e5c00330399000cc0fb400330553000cc005c00330035000cc000c00330a7b000cc069c00330941000cc202c00330247000cc1d1c00330395000cc0e440033038d000cc105400330249000cc0b8400330af7000cc1ae400330623000cc01540033085b000cc1a5c00330061000cc0e2c003303c7000cc0e3c003303c5000cc196400330aff000cc0064004300890010c0324004308d90010c1cc40043011b01cf4005e17e6001780008005e1282001780018005e1016001781d28005e14ca001781238005e0e8e001781ca8005e0722001781c68005e082a001781258005e05c2001781068005e17c20017857b8005e00ca001780238005e0806001782bf8005e0b0a001782978005e02460017808f8005e0742001782b68005e074e001780d38005e103a0017840f8005e10b6001780358005e0d2e001782de8005e02660017821c8005e0716001780108005e002e0049833780126111a004981e2801260b420049851b80126129e0049857f801260eba0049802482e8200d703650035c0d1400d701a10035c145400d7051d0035c15a400d7084b0035c119c00d701d702194011e00ca004780018011e072e004781cc8011e07da004785f98011e074a004780008011e1282004781238011e0e8e004781ca8011e07220047820a8011e0496004781068011e17c20047835c8011e0c460047831d8011e00d6004781c58011e078a0047800c8011e00c6004781e08011e008e00718622801c610b60071842f801c608ce007180b2801c60d82007180eb801c6109a00718589801c60b9a0071848a801c60ca600718523801c6087207488023c2fcc008f00010023c2504008f0aff0023c188c008f03970023c0e64008f03ed0023c154c008f02470023c24e4008f092f0023c011c00e308b30038c0d9400e30a7f0329401ae17e6006b8311801ae0d72006b8032801ae074a006b8000801ae1282006b8532801ae048e006b820a801ae05c2006b857b801ae0d2e006b8347801ae0056006b81d0801ae188a006b842d801ae10be006b8233801ae0d82006b8121801ae03ae006b80ec801ae00e2006b8426801ae109e006b803d801ae0316006b8095801ae0e2a006b816f801ae033a03a68032c2fcc00cb00010032c250400cb00030032c202c00cb03a50032c299400cb02470032c1d1c00cb03950032c0e4400cb024b0032c2bdc00cb00650035c100c00d705850035c2bec00d7052f0035c048c00d7011f0035c0e8400d7056d0035c0e9c00d701ad0035c207400d703650035c216c00d7081f0035c01a400d706970035c0e2c00d703c10035c0f1400d707af0035c2bfc00d700190035c215c00d707b50035c0f0c00d7034b0035c11a400d709c10035c100414c50069809c801a60342006981a2801a6099200698337828da00cb0bf30032c000400cb09410032c000c00cb080b0032c0e9400cb02470032c1d1c00cb03950032c0e4400cb02490032c0b8400cb0af70032c1ae400cb06230032c214400cb00550032c1a5c00cb038b0032c0f1400cb0aff0032c006400cb07b50032c018c00cb03c30032c0f0400cb034b0032c0c8c00cb00470032c216c00cb079b0032c05dc00cb03c70032c196400cb007f0032c022400cb00c90032c19ec00cb04750032c208c00cb0aa50032c080c00cb02170032c07140851004785f98011e0002004784a08011e0032004783248011e0c7e004781cb8011e0732004785328011e0742004783498011e04c2004783658011e008e0c04802ac188c00ab06b9002ac0e5c00ab0399002ac0fb400ab03a5002ac091c00ab003f002ac2dd400ab0b7b0329400fe0c46003f8428800fe02720ad48001c0e5c000703990001c0fb4000705530001c2fcc000703a50001c0004000702470001c1d1c000703950001c10540007024b0001c000c007f0221001fc01a4007f006b001fc2094007f0b2b001fc18e4007f0501001fc0e2c007f0697001fc2294007f0139001fc00fc00ab0035002ac316400ab093b002ac14bc179d003f819c800fe0e8e003f81ca800fe104a003f8110800fe072e003f81cc800fe07da003f8532800fe048e003f8125800fe000e003f84fc800fe167a003f849b800fe0e46003f8432800fe06ca003f85e9800fe00a2003f833c800fe10a2003f81ff800fe0ca6003f84e1800fe1196003f80c8800fe1262084e8001c0e5c000703990001c0fb4000705530001c2fcc000703a50001c000400070a650001c091c000704150001c092c0007020d0001c2f8400070003001fc00d4007f01c7001fc0154007f003f0032c100c00cb052f0032c0e7c00cb093b0032c047400cb056d0032c2bd400cb04130032c069c00cb0bcb0032c1e6400cb04670032c059400cb04170032c1b0400cb005f0032c10e400cb05190032c118400cb0359042a4017e0676005f80d08017e0a4e005f840d8017e06b2005f80d98227a007f0055001fc2fcc007f03a5001fc0004007f0397001fc0e64007f03ed001fc154c007f0003001fc00d4007f01c7001fc2504007f0247001fc1054007f024b001fc1ae4007f0623001fc18b4007f063b001fc217c007f03ff001fc002c007f005f001fc090c007f0843001fc1b0408cd000b81258002e0c46000b81d28002e0d72000b831d8002e07fe000b83238002e0e8e000b81ca8002e0722000b81c58002e078a000b800c8002e00c6000b81e08002e1766000b82058002e02b2000b811c8002e0786000b8005800fe0f16003f801f8268200c706470031c0b8400c70af70031c0b7400c70a6f0031c01fc00f5005f81cb8017e0732005f85f98017e0002005f84a08017e048e005f820a8017e05c2005f857b8017e0d2e005f83478017e0042005f800b8017e0056005f849d8017e00e2005f803d8017e05a2005f816a8017e00be006380318019600ca0073826d801ce12de007381168149a00e304150038c0b8400e3008d0038c29a40149) (ReplayFast.packedGroup 3 0xe0e8e000381ca8000e082a000381068000e00060017800b800660442001984128006616560019831c80066165a001981c5800660d2e0019809c82292002f0003000bc0e5c002f0399000bc0fb4002f0553000bc2fcc002f03a5000bc0004002f0247000bc1054002f024b000bc0834002f0be1000bc005c00330a7b000cc00d400330819000cc069c00330021000cc1ae400330623000cc18ec003300190023c2ac4008f085b0023c228c008f09150023c10e4008f01310023c119c008f01650023c149c008f03450023c206c008f04170023c1b04008f06a30023c0d64008f03330023c0ca4008f084f0023c227c008f))
def a22 : List (Nat × Nat) := [(1,0x32e871419e0c0057020408203b0180074030011), (5,0x3581974ba21c508003c41dc0c0057013c08203e01d80c003a011), (16,0x6b107e03c0102041), (31,0x358197438a100070833c13e099), (42,0x6b032e87141e00c004f8264102041), (47,0x10007d83e41ec0f107083781a80d005b82b8132036), (49,0x358197438a0c0027810407c030014807402200e), (52,0x10007c83901c20cf062827c13204f), (53,0x4001fe0fd07c83c01dc0e407083781900c005d02b813c099)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1608 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1608 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1608 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1608 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1608 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1608 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1608 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1608 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1608 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1608 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1608 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1608 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1608 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1608 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1608 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1608 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1608 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1608 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1608 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1608 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1608 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1608 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1608 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1608 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1608 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1608 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1608 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1608 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1608 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1608 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1608 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1608 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1608 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1608 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1608 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1608 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1608 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1608 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1608 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1608 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1608 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1608 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1608 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1608 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1608 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1608 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1608 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1608 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1608 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1608 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1608 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1608 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1608 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1608 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1608 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1608 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1608 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1608 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1608 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1608 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1608 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1608 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1608 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1608 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1608 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1608 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1608 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1608 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1608 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1608 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1608 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1608 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1608 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1608 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1608 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1608 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1608 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1608 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1608 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1608 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1608 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1608 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1608 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1608 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1608 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1608 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1608 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1608 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1608 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1608 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1608 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1608 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1608 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1608 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1608 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1608 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1608 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1608 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1608 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1608 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1608 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1608 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1608 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1608 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1608 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1608 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1608 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1608 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1608 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1608 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1608 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1608 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1608 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1608 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1608 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1608 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1608 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1608 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1608 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1608 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1608 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1608 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1608 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1608 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1608 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1608 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1608 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1608 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1608 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1608 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1608 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1608 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1608 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1608 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1608 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1608 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1608 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1608 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1608 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1608 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1608 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1608 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1608 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1608 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1608 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1608 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1608 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1608 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1608 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1608 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1608 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1608 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1608 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1608 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1608 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1608 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1608 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1608 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1608 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1608 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1608 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1608 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1608 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1608 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1608 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1608 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1608 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1608 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1608 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1608 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1608 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1608 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1608 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 60, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1608 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11132) : outRef i%2≠0 → outRef i/2<1608 ∧ newAt (outRef i/2)=i := by
  by_cases he0_87 : i<5568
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
    · by_cases he43_65 : i<4160
      · by_cases he43_54 : i<3456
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
          · by_cases he48_51 : i<3264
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
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · by_cases he52_53 : i<3392
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
        · by_cases he54_59 : i<3776
          · by_cases he54_56 : i<3584
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
            · by_cases he56_57 : i<3648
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
          · by_cases he59_62 : i<3968
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · by_cases he60_61 : i<3904
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
      · by_cases he65_76 : i<4864
        · by_cases he65_70 : i<4480
          · by_cases he65_67 : i<4288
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
        · by_cases he76_81 : i<5184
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
              · by_cases he79_80 : i<5120
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
          · by_cases he81_84 : i<5376
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
  · by_cases he87_130 : i<8320
    · by_cases he87_108 : i<6912
      · by_cases he87_97 : i<6208
        · by_cases he87_92 : i<5888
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
        · by_cases he97_102 : i<6528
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
          · by_cases he102_105 : i<6720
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
      · by_cases he108_119 : i<7616
        · by_cases he108_113 : i<7232
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · by_cases he111_112 : i<7168
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
          · by_cases he113_116 : i<7424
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
        · by_cases he119_124 : i<7936
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
            · by_cases he121_122 : i<7808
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
          · by_cases he124_127 : i<8128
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
    · by_cases he130_152 : i<9728
      · by_cases he130_141 : i<9024
        · by_cases he130_135 : i<8640
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · by_cases he133_134 : i<8576
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
          · by_cases he135_138 : i<8832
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
        · by_cases he141_146 : i<9344
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
          · by_cases he146_149 : i<9536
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
      · by_cases he152_163 : i<10432
        · by_cases he152_157 : i<10048
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
          · by_cases he157_160 : i<10240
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
        · by_cases he163_168 : i<10752
          · by_cases he163_165 : i<10560
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
          · by_cases he168_171 : i<10944
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
            · by_cases he171_172 : i<11008
              · have h := routePg171 ⟨i-10944,by omega⟩
                rw [show 10944+(i-10944)=i by omega] at h
                exact h
              · by_cases he172_173 : i<11072
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11132 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11132 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11132 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11132 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11132 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11132 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11132 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11132 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11132 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11132 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11132 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11132 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11132 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11132 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11132 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11132 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11132 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11132 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11132 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11132 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11132 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11132 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11132 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11132 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11132 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 8, newAt (1600+i.val)<11132 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1608) : newAt i<11132 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
