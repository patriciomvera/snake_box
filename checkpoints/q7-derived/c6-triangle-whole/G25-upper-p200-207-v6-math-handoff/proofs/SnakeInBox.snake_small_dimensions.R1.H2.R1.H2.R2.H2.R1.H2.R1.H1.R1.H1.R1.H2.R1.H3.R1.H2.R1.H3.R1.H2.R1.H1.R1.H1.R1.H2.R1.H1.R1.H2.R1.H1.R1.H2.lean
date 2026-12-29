import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x47e17d343a10f943d177d668678f37d18de6400b5162ec82620548142060817206881920584055e302d09e1a7809dda76c9d7e74e9d067319c7cbbe266c3f844a02c40b0cfb42ed090a260c1d70aa43de0a8851414104fb13e81b70c3c3e9046c11a0c002ff0ad02ae044010f04381a7 else (if page < 2 then 0x524d48b523e32e7b9a3308f2de6b7791de28f1e32572f1cba8c99edf7982058797de63815e19b774619c772e198752dd478151d4a8225d498149ca68251ca2822dca07b81db37995bd57691da27685d4c6f31bca6f25c7a71e1c779e4e792559d57551e547d9e412ba4af11ec47ed7d5 else 0x9be26c69c126bc952654895626aa936a4d9939a454904641e994e3a78ece6218a4222c88d6229991e23c88ae23988aa64a85a6165986660f9991ecb5ffd80997ea5fb79ce62b977e62777b5deb77a9d5b7565cc27305c3770d65dd976a183561d58c561158f561607552354915229490)) else (if page < 4 then 0x2844a0f2838a0928089fd27cc9ee27749d226fc9bd26f09ba26e49b826bc9ae26b4896223488a21e887921e087721d886d21ada616951a3a68d9a1968519d367199b566459676491911641d8f663918c862717824b151fd44fd0fd3f38f742f14b5d268c92114a84060d602d105b66c5 else (if page < 5 then 0x3520d41341ccfa33d4cf433c0cee3164c583158c4f3134c4c311cc463100c3c30ecc3930e0c3730d8c353050c123044c103038c0d3010c022ffcbfb2fe4bf82fd8bf52fd0bf32fc8bf12fb4bec2fa4be82f98bd22f44bd02f38bc82f1ca61296ca532938a232884a1e2858a152850a13 else 0x5f797dd5f717a85e697535cc924d4925247491524348c923048b922c48ad190462d18a4621185461118245ed178453d14e453514b4529148417905a416105641550534149051414104e412904841190164055014404100e3fbcfee3fb0fea3fa4fe83f9cfe63f58f113bc0eef3554d4f))) else (if page < 9 then (if page < 7 then 0x9a056e8947e20a90124ad8522396810a063816a05d708a3028bfa0596fe20556fde053768dda0766dc8b7219c7b71e5c766fe5bd46f21c7c6315a1044f579566e59a02f058fc22948a362e54253dcc91405581553d84ee704f08690bf41140ca81af9fe67e9676d93e64f593b64cd932 else (if page < 8 then 0x63e97ba67e576468c5a2868ce51c54ba4aa507da5f693e7e89f9e7e69f927e39f8a7e19f827df9f7a7db9f5e7d69f567d39f380376990b857aee65a8f89c454d8206f71ae6899b7e6de8c265ef9b7630897ba6da9b626db9b5e63098ba1af98b60a097fe09f97fa694818a6829a5e685 else 0x7160254ac649e12e562565ba7ec5c74c6729ec9ca8c3dec47ae1a8f00c063e786a3140609e2c70453745f6e12e4ac87e25e9533f515d96f3b298542124ef53b363a19fa8ec87055d8f9899d8e97cc851004c01121608f95e115984e99376497519d41a995863618d960a0c6629e9997)) else (if page < 10 then 0x22d024593da556953204e80d5e0490aa080093def17c3a59d967a42d7bcdf07740dd0c8bd9e47792a5ce7641f067c29d207921e469406191963256c964e60886ea6357a3deb68c55d227399a677bf258d963e5917a2da6871b1d017c3df0d78c9e2e8ba1a90098d54c9fcd478973003a else (if page < 11 then 0x497976560a57bb5ef119f41b182a63ed25f5d998a82724ffc3ff579e0998265364221162858d062a923e8f115a4096157404e14b639a9cb73bad4d178f26be72b5ebe7179d859aadd746c7d87f3d1e1782328e6f0709c6d7a3817653255fe56b84b839d0e7209d94d257d93620d9024b else 0x569559e3a2155c3f14fc444e59561bc240c62b597584c5e0c56dc7e522ade9a6670af81f8c68906180283c60f089fc42441a4429b023996c899473918ec08c6275d9388a0f160c8c12722b27f41dedc2c37ed96862898ae93d583e63ace547bd15f819d536e628d8ab64a1959467906b)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x441874942a8774412de193ca4f28371d4b522f556423211e35f35c0c37a482e72addd74184286744da4b8e8d9ec351c9e63184bde272cd0048d99e5418a22d3c6800e35f44c74b50bba3cc02220c9c4e305e90d10c98f442ced47b613dc0d099d2b767d4f9165b4f378c8e7ed3d0599d else (if page < 14 then 0x73d9691d2a44785fa04d7a482b676dcdfa39b8e7c8a1659b3059d4804dc9a93189199357905c2f74a7c28919490000c682110edd3b79a7365da2f3682e179114844710720449afcabc12c9dc810f83ca4ab50c765d02643c7c7881e9d1d10b7826d435cc4146ec7211c5c1fb4420916 else 0x5ab91f572d475d42b11b264e5a30677a0778998c5a64e193c3a7817b759d0b024f4b0b1fa475277625626dca67b0161068651501a6b2cd6c0158c0329b0a06494524b4639ad46b55d2f75f9c4b21a1ad769adcf596150f63dd496a649c7586a111f286247941dae3b901019f77028e76)) else (if page < 16 then 0x72d93b49fddeb1727656f9601b6822b8db61c0dba356855cd3f75b498d821f68ee8afb812c9c68df050877d26fb74e078e859e1e555bcf8f947650e0751e8d6a59e98863899d51da1ff64a59f667d01fa81323af668a7eb3954372063418436492795a8470d0dcca12315478b0c7e23b else (if page < 17 then 0x13f18d57714e505158de78985ef92f8c49318d04a72d6e7d80df01cc00b50f337dd4bd80fd97765e0e946b627066d8e567832e11a83ecd7521060f7650de4465ae2367884e8b790e0309b461e4009e1755fee10d809e67d8689a02680665e8a4e28c99e8b9a4008139936ce1081c8684 else 0x5aa12d30f5553255ba034736dd7d1fa0e595de0c4529624c109c2143850a04a113d9411fb1b6c5561ae61ed8e0e62487405d442d29878db5465d954689d9556500a78776933d7a51d96682863587f220c3cc43cf461d9f8265450237b81f96f7c73b091d0ae406d7600a2cf15941dc97))) else (if page < 21 then (if page < 19 then 0x8fe4e0542a4e8284060b850bde9d84b0e1f0a30fdc1d6e32b6df5a2f1e4880154c4f9e1914a08002d2376cb04e005cc35a5b74ae84c5dcec120510c5ab633e56c52ca4b39a082e44ae72c88b1e2ca4b9c382caf75dd526049ada492d0cd1336cc95e67c52c84c2d1e43a9d2cc422e282 else (if page < 20 then 0x20bd46541cd1529b29c1e204531f54fc43b71bde1c47406a242f470704d87111ce20e61bc868e1d707ff4c4466e1d85b2281220d65acc79800cd26d1f5530c19f84fe10d86a41e547b8468477f1e5c79902b4ccc89212f320e80894d08e861a7e7da9f719f31f5c1774bc5b2b023514c else 0x135420f0b7d1e243356b13e0804b13591d30b9877a65851ce1e898b12af56b42d08b3708951d54b752f21c287411dde1045afe10347940b1560c6ae19b076449883bb55747d21fd876792ed59a57f03221d414774a796a274090e10840db24049a488965d1272bc12b0ca15658608ee6)) else (if page < 22 then 0x1a606f92cd61801a3c7121a74e32839c6eb1f64c531ff46fa4c420ea319479f1f347ca11347c51f187c989746a6484870b0b7479e2ca87c71e3cb281a8cb271b9c79d11387c41c387d1279c853881529c1f20e3f0dd06f31de463138056e51a407d801411ac1a847623cc91af5644224 else (if page < 23 then 0x20148041aa87b71fec70c20248071f6880a090480320206e91ba880634747fe203c8001f316af6b9c8103830e114c3930d6d492cd18c080e54ec7dc08d8a0719487861ec89eb1a5dc1b1e1469e1e0c75a1e10f0620087b33fac71f1f8041e1e047064b7070836347fc1c786a91ed0782 else 0x27fa1d447cb)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x6f427619d867619d867619d8676148c5c9d62da7614fda7619d853a09d867611efe7619d85b031e5a7619d867619d867619d867619d867619d867612ae0a92000563e4fb07982b1e2e6672216382be16777a5a9658fc62e00007be3e2c71e48c9fb458f079c49dc7971e6c79a1ba8799 else (if page < 2 then 0x9d867619d867619d867619d860489d867619d867619d867619d867619d847a11f2e761857a3af9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d85b709d8676185567619d867619d867618e7cab99d867619d867619d86761 else 0x9d867619d8501e9d8612c9d85a7b9d867619d867619d867614b327619d867619d867619d867619d867619d867619d84ea19d8616f9d867619d84f7b9d867619d867619d867619d867619d867619d867619d867619d867611bc67619d867619d867619d85ab19d867619d867619d85273)) else (if page < 4 then 0x9d867619d8676140f470a9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d8676137ee7619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else (if page < 5 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761690a7619d867619d867619d867619d867619d867619d8600572727619d8560f9d867619d867619d861788e467619d867619d86761 else 0x9d867619d86761558a7619d867619d867619d867619d867619d867619d867619d867619d8676181627619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761))) else (if page < 9 then (if page < 7 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867611f2a7619d867619d867619d867619d867619d867619d867619d867619d867619d861139d867619d867619d867619d867619d867619d86761 else (if page < 8 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761)) else (if page < 10 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else (if page < 11 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x9d867619d867619d861339d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else (if page < 14 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761)) else (if page < 16 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else (if page < 17 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761))) else (if page < 21 then (if page < 19 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else (if page < 20 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761)) else (if page < 22 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else (if page < 23 then 0x9d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d867619d86761 else 0x9d867619d86761)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x7103681ac05bc40da06b026f10348124053e40e2069014f1034819c053c40d2067024f903881a40cf610a0ff030817c03ffc0c205f02bff030817c0b7e40b205500cf903081640abc40c2051008f10288124023840a2049008f10288134023840a204d008f1028813c023840a204f008d10278134023b40ba04d006ed02e8134097a40b2049004d042774109bd0425f41096d042534108fd0423b4108cd042237607b01d806edc0ee03700bed016809401bd80bc05a02bd20290128026901380940139c06e029013db01d807c0376403201700ad701b806402fb806402e007a201100780268804401e00d8803c01a009be04f00f803e780bc02200f9e01f008803ef00f804401f7804401e007bc02200f005cd016804401b3402200d002da01100680166804401a00bb402200d005c90148044013480640220099201100480169008802400b9008802400b48044012007,0xa830a550a2709f909cb099d096f0941092b08fd08cf08a108730845081707e907bb078d075f0731070306d506a70679064b0635061f060905f305dd05c705b1059b05850556052704f904cc049e04710443041503e703b9038c035e0330030402d602a8027a024d022001f301c50197016a013c010f00e100b400860059002d0000) else (if page < 2 then (0xf705c82dc06f720b704b80dee416e0a701bf782bc1560a7ef05882bc11fde0b1057829fbc1620af055d882b415608dbb05782ac117760ad055822eec15e0ad055d882bc1520a7b7057829c10f6e0a9053821edc15e0a9053ef828413e08fdd04e825411bba0a104e82568413a095046ee827413608ddd04e826c12bba0a104e826f6c17609b045ed82ec13a09bbb04e826c1177609f04e826f64142099044ec826412a089d9050826412bb209904b82276414209904bd0826412e089d904c825c12bae0b704b821f5c16e09f04bdb827c12e087d705b826412f6e09904b821f3c15e09f047d7827c11e08bcd056827411b5a09d04682173415a08d045e6827411a08bad04e8234117920a904c822724152089042e48264112085a904c822410b920a9044821f24132089043d48264112087bf8506fa141fa07b02d80efe81ec0d603bf207703380dff81e40ee037b88507881bc0ce02fe206f03580bf881b409a02dfa07103680b7e81c40da04d,0xb6c0b3d0b0e0adf0ab00a810a520a2309f409c5099609670938090908da08ab087c084d081e07ef07c0079107620733070406d506a606770648061905ea05bb058c055d052e04ff04d004a104720443041403e503b603870358032902fa02cb029c026d023e020f01e001ca01b401860158012a00fc00e600b8008a005c002e0000) else (0x7f83ec1ee0ef8083fc1ee0df8083fc1f60f78083f41f60ddff07d836c177fa0fb06d82effc1fa0fb05dc041f20f706cff83dc1ae0b7f907b835c16ffe0f907b82dffc1de0cf057f6839419a0adfd076839415bfa0ed0728337a41ca0c9054fc83a41ca0a9f90748394193fe0df067827ff41ba0cd04efe83741aa09ddd06a833413bfa0dd06a8337f41c20dd04ef0837419a09dfd06e836c13bba0db0668277f41ba0db066fc8364192099d906a8324133f20d906b8327841a20cd064ff83bc1be0cfee06f034019e0ca063023b781a00cf065031811c04eee06f034019e0ca047013bbc19e0cb063f7834419e0c7dd068833411bda0dd066832f7419a0cb062e8833c19a0cbdb067832c117b60cd065822f3c19a0cb045ec8344192089d90648314113ae0c9063821f3c1920c7043f2833418a085e5064831410bca0d506483179419a0c9062fd02f81780bb05902a8135f60bb04d80efec1760ab01ddd82ac13603bfb05f82ec0777a0bb04d80efd817c0b805b82c814c096f705b825c06fee0b705380dedc14e09701bdf82dc14e037,0xc870c580c280bf80bc80b990b6a0b3b0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106d206a30674061e05c805720543051404e504b604870458042903fa03cb039c036d033e030f02e002b10282025301fd01ce019f01700141011200bc008d005e002f0000))) else (if page < 4 then (0xe005602600c002c00c6602b013004c01600632015809802400b00315c0ac04c00b8058018a804c01cc050018cc054026009802800c5602a013002c0140062b013002c0118063c013c09803800780315809e04c00b003c018fc04e02600f801c00c4e02600e601c00c78027013007000e00638013809803000700319809c04c0130038018c804e026009001c00c56027013002c00e0062a01380980140070031380980118070031c00ae03000b8027e00a803800a0027580a801600a0027f809c03e0070027c009c03000700275c09c01700700275809c01600700275009c01400700275809801600600273809800e0060027fe07ffd03efd81efe40f3ee077f503af781bfb40dbd2069e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e48126bc05f5a02dab015d480a69c04f4a0259b00dcc80665c02f2a0158f007c680362c0171200985002ff83ec1ee0df,0xa880a3f09f609ad0964092808df0896085a081107c8077f074306fa06b10668061f05d6058d0551051504d9049d0461042503e903ad0371033502f902e402cf02ba02a50290027b02660251023c0227021201fd01e801d301be01a90194017f016a01550140012b0116010100ec00d700c200ad00980083006e00590044002f0000) else (if page < 5 then (0x70033013c060026007b8019009e030012003dc00ac04f018005801ef805402780f002800f6602a013c04c014007b2015009e02400a003d5c0a804f00b805001eac054027805802800f7f03c013807e0380073f01e009c03e01c0039e009c03981c0039f80e004e01f00c001ce004e01cc0c001cf007002700e006000e78033813807002700738019c09c0300138039c00cc04e018009801cfe06402700fc04800e7e032013807c0240073201380730240073c019009c0380120039c00c804e018009001cce064027009c04800e66032013804c0240073f015c09c03e00b80395c09c03980b8039e00ae04e01c005c01ce005702700c002e00e6602b813804c01700732015c09c02400b8039e00ac04e01c005801ce005602700c002c00e6402b01380480160072b815809c01700b0039fc0a804e01f805001cfc05402700f802800e5402700e602800e7802a013807001400738015009c03000a00399c0a804e013805001ccc054027009802800e6402a01380480140072b815009c01700a0039580a804e00b005001ce004e018004601cae04e00b804601ca804e00a004601cf004f02700e001e00e70027813806000f00733813c09c02700780399009e04e012003c01cac04f027005801e00e54027813802800f0073c01c00980380180031e00ce04c01c009c018e006602600c004c00c7803201300700240063f815c09803f00b8031f00ae04c01e005c018e005702600c002e00c7e02b013007c0160063e015809803c00b00315809803980b0031e00ac04c01c0058018,0x11cb1182113910f010a7105e10150fcc0f830f3a0ef10eb50e6c0e300de70d9e0d550d0c0cc30c7a0c3e0bf50bac0b630b1a0ad10a950a4c0a0309ba0971092808df0896084d080407bb077f073606ed06a4065b061205c905800544050804cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce008500490000) else (0x7e038019c07c030013be01c00ce03c018009de00e006701c00c004ef807003300f00600267c03381980780270133c01c00c80380180091c00cc0640180098048f807802b80f00700177e038015c07c03000bbe01c00ae03c018005dc00ae039818005de00e005701c00c002ef806602b80f004c01770033015c06002600bbf01900ae03e012005de00c805701c009002ee006402b80c00480177c03c015807803800b3f01c00ac03e0180059f00e005601e00c002cf007002b00e00600167c033815807802700b33815807302700b38019c0ac0300138059c00cc056018009802cf806402b00f00480167e02b815807c01700b3e015c0ac03c00b80595c0ac03980b8059e00ae05601c005c02ce005702b00c002e0166402b815804801700b3f01e00a803e01c0051f80e005401f00c0028f807002a00f00600147002a00e606001478038015007003000a3f019c0a803e0138051f00ce05401e009c028f006702a00e004e01470033815006002700a3f01980a803e0130051c00cc0540180098028fc06402a00f804801478032015007002400a3f015c0a803e00b8051f00ae05401e005c028ae05401cc05c028e005702a00c002e0146602b815004c01700a3f01580a803e00b0051f00ac05401e0058028ac05401cc058028f005602a00e002c0147002b015006001600a3381580a802700b0051980ac0540130058028c805602a009002c0145702b015002e01600a3f01f007c03c008f8015c060017008f2015c048017008fc01c009e038018003dc00ce04f018009c01e,0x11cb1182113910f010a7105e10150fcc0f830f3a0ef10eb50e6c0e230dda0d910d480cff0cb60c6d0c240bdb0b920b560b0d0ac40a7b0a3209e909ad0964091b08d20889084007f707bb0772072906e00697064e060505bc0573052a04e10498045c041303ca0381033802fc02b3026a022101d8018f0146010a00ce009200490000)))) else (if page < 9 then (if page < 7 then (0x6b8357501980c80628210089fa0bd05dde82ec13b7a0bb056fc82e416f720b704cdc82dc153e80bc05c02c8148094f504ad28256e412bca0a5042f282b414bca0a9052ea827412b3a095042ea826412b32095042ce826412b5608d045cd82341171e08d045d3823c10f2e08f043e3822410f4e089043cb822410f8a095042ca823410b2a089042c5821fc81d40abf40f2075de06b015ed035812f781b40d7bc0d2067ba05b00ddf02e816ed804ea804eb8156080e406fd404b28056d012801690128016d0148096b011e402a005a804fc01a00b940120059802ec00fda8eafb08d5ff80f807801f00f0070fe07c03800fc0780307e03e01c007c03c0183f01c007c0398183f01e00e003e01c00c1f00f007001e00e0060,0x8b708a208590837081507f307d107af078d0744072f071a070506e306c1069f067d065b0639061705f505d305b1058f056d054b0529050704e504c304a1047f046a04490428040703e603c503a403830362034e033a0326030502f102de02be029e027e026b024c023a021c01fc01ea01d901c101a90160011700ce009200490000) else (if page < 8 then (0x1c08db20da02d6b03438330099d58e820f003868832e8320091da41fc0f803f01e3b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807cd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57f9d44c398449b93445f8bc437fd879f55010c08400300127584001013a03d00f807803b015006bb817c0b0057829811dfc0f007783a81cc0cefc07803b41d40cc05667027812008f045021ae008003881b00d00500186f02f814009f04d025b981ac0ce063821bd41ca0d5fd07a8397e41ea0e5ed0728297b41ca0c5f50768397a41ca0a5e90728317d41d20e5ed0748397ac1cbce0e5fb06d832f7c1b60cbdd06d826f741b60cbdf06b825f7c1ae0c7d906b825f641ae0c7df06c835f741aa095dd06c83576c1afb60d5,0x9650933090108cf089d085e081f07fa07e407ce07b807a2077d075807400728071006f806e006c806b0069806800668065006380620060805f005d9059a0575051e04d5048c044303fa03a3035a031e02fc02da02b80296027402520230020e01ec01ca01b501a0017e015c013a011800f600d400b20090006e004c002a00150000) else (0x47807c037010007c034011003ec02e014009904b0253a01bb40e206f03200bf880b39700f806e03001780a805200ee2010407fd00dda06a0330193811ac7880c5022da604e0072d302600316a013809800e0063b41ca0b805802a414ddc0be05802bc15408eee05f02bc1540a604766027012008d0450212aa002800c0048c018409203800c8050023b80bc050027413408ccf05f02c015e0aa053554042802800d780b005682a814808cdc05e028013a09a042f803a01800b805702b01520a605200c38019c06a03301900c004efd06a82f01700b20520267ab1c0c0e206f03200bee008003881b80d604d01800478019806a03301900c004cb802000e206e03401340617e04001fc0f407103380f806fd58e0606a0330193f01c80de06a033019009c02e01175638181c40de064027f203001740b405602a01300380129701b807c030017808ff01f00f606a03301900b4022f407603941920c4054eec357f803901a80d20660320120050022dc06682f013a09a042f5036819c0cb04575036819c0cc065f503681980cb04573035819c0c8063f203501980c805a02b0150044012e406a03301900440120050018009c80b405602a008802400a00300121e07202d01580a8012a081d007803801900900290d87ee0d00650140095e70e8c17c0bc01f00f3a21bb82e01640380196ec34d05800c31b17e415c02ebf45d105600b2fd1744150028e046ed07001836d1ac41ac056db06c306b015b581a1c19c04eb5057f04e0072d415fc130018e8071507503980d4066,0x11b3114f110610ba10a41040101d0fde0fc60fa30f7e0f590f1a0ed10e880e3f0df60dc40d6d0d240cdb0ca90c600c170b9a0b440aee0aa20a3e09e80991092d08ee087f083307c4077a071806cf06b7064805ff05c30587054b050f04a0043103c20378032102d5028a023f020e01dc01aa01780146011400e200b0007e004c0000))) else (if page < 10 then (0x23005801c008003201600a46007002000c8058028008f907b03941b00c905c4001fa0fa07a03b01770007e83d01d80dc05dfa03701b00d50620253701780a004e8268129b80bc04e826812808cf007783a81cc0ce0577b03781b00d7063025a30058010006402c008e006002841380980487803801a20ce0640242020fc07c03c01c00c08083f81f00f00700303f81e00ef075039815dc00c00508278130090f006002c415c0a80487402e01520a60520223a01700b00548290111e80ec07403941880a4ec06803341940c40467603701a00cd0620233b01b80d00668328189940aa04d023811808bf006002c41580a80487803001620ae0560243601a00c90630310111d80dc066832818808cdc06803341940c40467c83d81e80e806c02e3e81bc0dc06d8328135fe0fa07b03b81bc0befd07d03d01d80dc05e4001fe0fa07b03b817df00e006c83581a80c8e006e83681a80cc04e7e03801ba0da06a03337817c09f04d025811d7c0b005782a814c08eee05f02c015e0aa0537403601920c606202236017009904b025011190098048022410c084e0060028413c09c0484001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817d7c0a004f826812c08ec8054024011208604263029812c08e044021ee01600a90530290111e00e00688338198090f007003441980c80487602f01600ad0520233b01780ad0550290119d80bc05802b41540a4cc056024011a08a0424600c205701b8080032008bf02000fe076030816c07c03be80703bc02000f2074038819c06fd00d8068032418c0c49401c80d406401b80c005a0290090028010004,0x12ba1263120c11c31179112f10e6109d1054100b0fc20f780f2f0ee60e9c0e520e090dc00d770d2e0ce50c9c0c530c0a0bc10b780b2f0ae60a9d0a540a0b09c20979093008e7089d0854080b07c20779073006e7069e0655060c05c30579052f04e5049c0453040a03c10378032f02e6029d0254020b01b40150013800e100980000) else (if page < 11 then (0x5fb05700bb2f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce0276db06d016b1a02b805da18190048d620d606a01580a95fc13809800e0062e882b015002c0145fa05602a0058028d600ce0660138099bb023006102d00dc04001900470235784600c205a01b8080032008e205f823c08003f815c04001f8003f41e80db05d8277811abc0b405602a70236183540b4056e046af06b81680a9ac019c0ae02700bb2c15c0ac055df010007d03601840aa03c8c016006e02000f80640117c04001f40e807103580ee5803c01800b4054011002de010007903b01d0092038b001fc0e206102c013c041d00b805802a41480879601b0078030016808ef008003c81cc0d0038e506682f015a0aa0467101fe0fa07c83b81bd6e0b00548290132087ee05f02bc1540a90477302b81500a70437502b81580ab0457f03f01f60ea06d6d027813809b0456a027013009504271019e04fa082ec10007d03a01b00760300168093341960c505e028013a09a8c01840ae03701000640296004001840b80570280082300370100064028011003e7832414c096047022010ffe0cf05f027c13409604743809c02e00f003c014006bc02000f207603a01600717e04001fc0f407603700faf808003e81e80e805c01e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840b805802800825003801800a404c0240045e010007903b01d00d0038bf02000fe07a037017807d7004001c40dc06802800c220050018008002200e0064600b00380100064028008,0x11cf11aa11851160113b111610f110cc10a71082105d10380ff90fba0f7b0f3c0efd0e970e240dc00d760d370cf80cb90c7a0c4b0bf40b9d0b460aef0a980a4109f809ae0964091b08d10888083f080307c7078b074f071306f00672061c05c5056e051704c1046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0xbe02000fa07a03081540797c04001f40d805502680f38807f03e8082f808003e81c40b604d01de3405702a006e027c6c5d105702a006e027c680ae05600ec057ac41c0060aa8110028012406002d010007c023f20e5066832415bc08d5e07f030817c0a9d58e0607f03881bc0c9c407c835c17c0a604ced833417609d04a0232f808003e81cc0d803cb802000fa0710370134060011aa8013de05d82dc13e09a04c823bb51abc0fa071036819ac008003081540a004d0100066e008003f81c40d604d0180046aa044009e04d0180080032011aa804d008803400dd000e405a02b015002400a0030013a01bb4047da80b405602a008f9f1bb63003801000640260088c015409203801000640235500920110050026aa013c02200f00276a35781a80cc064e203b819e0b005782a813f6004001f40c205802680800231802c012407002000c805002355005e01100780135783800c005a02b0152ec14009d04a0230117f20d5066832413bda8d5e02388014009e030016808002200b880140060020008803800bc08d5e013ed470394019c09203701800a4023d80c505e02b4154085a082000c205e02a80f00700320120083b51abc0e406a03301935881680ac054d6207f030817c0a9f20f607403541920b8e046af030817c0a804fe046af03c81840b4059b002000fa06102a81400920208003841bc0d8068030013c0980485f810007f039817807dc408f016c05e01f00c80475705c019c0c805702000e20680186ec02d01580a9ac41ae05a02a74007001a80cc0640307140700182e982b005974c150028,0x123011d91182115210fb10bc10701031100c0f990f5d0f110ec50e7b0e320de80d840d6c0d160cca0c660c020b9c0b5d0aea0ac50a860a6e0a2409cd098e094f091008b9085507f107b20766071d06e106bc0658060105dc05c4056d052404a6045a042803e903a00354030802a4023301e90192011f00ed00bb006f004a00250000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x17c09601f40f407102080b40552803881240700290120046e0080038819c0a002f014ca00e204901b80bc052011cc05401a80cc06402600a3b015a0aa050027413408c9401a006e03001780a40492802480dc06002f0148092fc07f03b01c40b603b00fde00f207403881840920388c016006e02000f80640297c04001f40e806102d80ee3005802b80dc04001900a5c00fa071034014008202dbe01f40f40710308137d01780b2054826410babc1c007f02f815003fc00ce06401c40a2011d806482dc140099043dd82c015a0a404e822efd169c1e00a803800a25003701780b4052008f907282a414c088e7e0fe07e01f80f9fa0e50668324153cfc1fc0f003f01c2d3832013c04800f5d204f026003c018afe0fc04e01f003974813c09c00f0072e9027013001c00c5a7054027805001eb4e0cc057013005dcfc1f80f003e01c3a083c01500700144001fa0e5066827781808e5807203881a80cc03c01800b4054022009002800c004bf04781760b704001fc0e204f01d80dc04001fc004001b808203e01e00e006002f015003b0010007103701b00a004101f00f0070030be04b017608003e81c4076030016806e000fa07903380dc0600290124400e2061018008002200e0044b807c03b01800bc04c011005cb80e206b01f00ec06002f00772035019805a025009002800d7804001f40f206701b80a65803b01800b4048011005cb00e206b01d80c005a024bc02000fa07902b80dc0337804001fc0f207403400dfa003800e206f032018009fe80bc05c02c815a099042c600c205501c0080032008e806ed03f81bc0c802fd620f00384b80e206b01f00ec06002f0136b103501980c928038819c08203701480931c15c0a8053f57358cb00fa07101d80bc05a024eac70303e81c40da066,0x146d140913b2135b130412ae1258120111aa115310fc10a5104e0ff70fa00f560f0d0ec10e780e2f0de60d9a0d500d140cd50c990c5a0c1b0bdc0b9d0b5e0b1f0ae00aa10a620a2309e609ce091c088407fa077006f2068f062b05c70563050104aa045303fc03a5034e02f5029f024801fc01d70173014100ea00bb00a3004c0000) else (if page < 14 then (0x1c4097010405e02d008801f8181c80d40660324b00d803c01680a8048011e202fc15fc406b82e01620af050027c135fa0ed07282f01700b204a7101bc09f04d025811da181ae0b704c8250052011004f101f40be05e023c1174104001840aa05001e00e006402401058010006102f01540a0020b003f41f40f907b03b01d00bc05c02000c205001071017e09fe203fc17f8d01bc0cf05f027c12c02e00e6b0278130097044cb007802f01680a8022005ba40b704e025c03c01c00c55507f02700fc01caaa0fc05601f00595541c009e030007aaa838015006001455504f027003c01cba009800c555057026005c018aaa0fe07001f80c174013c01eba009c00e7f03f01f20c0008dd02d3808ae916a40457609f04d8218109fc0ce05701c40de064d906a82f01700b20526b1039e8833418a0bc05002741351e01f008003e0130075e028013a09a04a02000c205e02800c00400110074400e205001480800320110077a02f016e0b205682a4129c408003fc1f40ee06f4600f205501b808003e0199700f807603001780b404c00ee203e81780af04d022e2007102680bc05a020008803a5806c01e00c005a02900674007001c40de06403000bfab1c0c2e008003e81c40dc05001800a7b51abc0fe0710378192f011805b82000f205801b8080032008c004001a008203e01e00c005202601276a35785c010007f0388134052011be04b010007d030813406002d008f56381871028208003e819806002daa812801c00c00520260120044015c40bc04601000790308080032008c003c81c40dc05002080f8078029d0e0cc04e01a80cc0640260072f812c04001f40d603b01800b6aa044009e04901800b4040011aa8110028013c05a0290100046aa04600b003701000640140089701c40ce03e01b80c005e02aa082ec0fa07102080ec05a015,0x150114aa146b141413f1138d133712ed1287123d11bf116810c310a0107d10170fdb0f840f2b0eec0ead0e6e0e2f0df00dcb0d8c0d4d0d280d030cc70ca20c7d0c410bf80baf0b970b410af70a5309ef0999094f08f80894084a07e6078f073606b6066a05ec056f04fc048b041803a5033402c4025e01fa0194012e00c800640000) else (0x2f807d03c81b00b6041d5e0fc03881b40cc02de203d81700a904f821f8814101780b4052011e204b80e206b01780a78812e038819c05e02de820f007001c00c1cfc1fc0f803f01e2aa83e01e00780387101ec0af054825b880fd06d82a813f5541e009c0380072aa83c01c00700306af07001cc0c1dac3880fe07e0082e800b404a012005001bb81d40b005782b014c08e0455e025008003c819c06e030014dd02aa84e823c05b01f00f007602000f805b8817808c02000f206803080800337004001c40d806803080c002355025812801d80e005a0290130047880fa05e02bc13a08bfd07d03941b80cd05e7101dc0b0057827c109f60df06b0352e8026006e02200b80280095541f80a803e00a2aa83f01c007c03055505702a005c028e203b81600af0470212aa83f013c07c00f57e01b806402e00a0025602700d406603200b0039748aaa0f004c01c003155415009801400631b15541e00ae03800baaa838015c06001755507002b00c002caf04f823c1099e09f04782132415208a044f283341920b805482741159a0ad046821abf15540259e0af04782122810c084d8050026412c0888003fc1ec0ee06b035017dd00dda07103501a40537e8ba20ac054009788136034819c07c03800b6af07001a80cc0640304b80dc03e01780a804c011e806402e01600a404c0240112084ed46af03901c40da066016f101f40af056826bc01c00c805601440580119601c409a03c01680a4023ca0c505e02c015a0aaaa811002800c00400170088020009c0c1e0070f507402a414c099042eb10b003e010006102f01680a0020,0x125e121411c8117e113410ea10a0106110220fe30fa60f690f2a0eeb0eb90e7a0e2e0dcb0d670cda0c690c050b920b480aff0ab50a860a2d09ee09af0970092608e7089b084507f907ba076e072f06f006c106920663060d05de05b9058a0568052c04d50489044a03f303a7035002e00287024a01f4019d015400e100bc00730000))) else (if page < 16 then (0x7101ec0be05c02c01520a4043f10067da0e7fc405c02c015e0ad04f823b880f605f02a412c087fd07d03d01d80e105e4001fe0fa077035019e0bee203fc19e0a004f821376004eaa87101e00e005702000c003000fcb807c030017808c03e011e203b819e0b00578212f808003e81e80f204d01e71007b8d038802e01600a3880fa07b02f015a0a904f8274109c405782b4153c407e83e41cc0bc05682a413bfa0ea07302f01600ad055702357858010007f030814009a02000cfc83941780b805902b41297481aa09500e0063880b005782a757033813c011007e002f013c09d04d02601280900466b10e203f81f80f80787101f40f405f02f01700a404782265c06e02780dc06002f0150047681b20c904ceb03341760ad05002778181f40f606603200ef8812e03700c005e02d0137f83f41e80ec06e02f0177fe0f8077833c1800b9aa812808c00dc060029010006402c007ff06f02ec13e09a04b023b7819e0be05b827c13408a0427b03781b00d406302f817609f04b023bfc1f40ee06f03701a80ca05f02dc13574013c09801b805f5885e01f008003a01c40d406401bf101ea0ef05782b413bcf81c00660320183b51bb41e0070ed46af07801c2e804b023009803600f006e03001680a804001100500239418a0bc05c02c8129f20f607a03a01b00a9f806402a00e2069033f6a3a09abf58858010007d03081780a004901060014008203e01e00a40320110065540e204b825002f014804400d55025806c01d80c005a00c0037102fc11e04001fc0b602000ff102fc12e04001fc0ce030017df00fa074038818409a041b702f010406e02f00f80462005002080a40320110065602600d406603200b0031e009c03801a80cc06400e5c00f20710360184052011e2047803e019008802e000ff07e83d01b609d,0x14b71453143d142513ce1384133b12e4129a1282120f11b8116e1117110110c2105110210fbd0f670ee70e910e520e220de30d730d270cb60c520c230bda0b8e0b370ae10a980a1809c2095f08e20865082607b30769072a06f806c6061205c9058005370512049f042f03c9036302ff029b024401ee0197014100eb0094004a0000) else (if page < 17 then (0x6342aa07101f409d043007c02200fe046af03e81840ba056dc06682f017609d04a022ec00fc07c033019008003081780a00480106b10bf05e01fc0f007002000f206401f00df5881840be05400ff101fe0f907282f015e0a904ff101f20f0064830015c0a904c8242e807101c201e00e71025c11e03d80c005e02000f803a3c03e017808003e013008f1025c030017808c01dabcba055507001e40b2019ed46af2e815562006102480c005202000880325006801b80c0052011003f6a2aa81a80cc064011002800c004d5e0f803881a80d2066014f5638187102fc07f03881900c201fbc02000f20760308154071be0db05e028013a094bf20fe05701c40de064d620fe03881bc0c9a6071014c0a004b0083801b80cc06002f01760ac04e826c1300940480213880ff07e83e75019e0be05d828013e0848003f41ee0f406f8350179c404f8274133c4070827c133800be05b828013e099ba00ff06f835003dc407c8384180011e2038413a099dda1c407f03e40fc07c0307101fa0e605802b4119c0cba055503501980c9c20dd06b0277701ac0bb0500274119c407f03e40fa020e203b01cc0b00568233e41b40d405b8280132094e203fc1f20e1e2038413e09df003901c00b405602a00480140060027c83681b2099ee06a033c19a0c904f823809dc20d805f02dc13e099df06a02e014009b04c8253fc1c20df06a7101fe0df06a02e014c09beae072ed47410397f837c1a80cfff06f835013fbe0d4067827f681ac0d4e204e80da06b01f006afd17443880af01600a2aa04b00d803b01800b4022005ff07c83d01d00d805bf102e016009d02000e206b030816c0a003e0180083880ff07c83781620af04f825b8814107c83d81e80300148080032011,0x13f31380133412de125311c61187112310b2107310020fab0f610f080ed60e720e1b0da80d4f0cdc0c850c3c0bf00bb10b660ac20a920a3c09e509b50985093c08fd08c00890083707ed07a10772072906ec06a2064c061c05ec056f054004dd0494043e040f03b803a0037b034c031d02ee02cc0282023601d0018700e2007e0000) else (0xcbe14106702000bc054020eaf07f030010007103601900a004f02080f80780380186362e884b015c0ac05400ec019c0c2f80fc04001e40d806603200f0077c0c2f80fc04001e40e406c0330190077f20f406c035c16e0ac0528264129800b805702b01520a60520240111c4066832415a0a904e822ae008003881b00ce0610180047880f0066030010007002600837683e01e00e0038016409355419809c0260072aa833013004c00c7f83f01f40f007703801bc0c005f02df8808003c81c40820300148080011c408003fc1dc0de0568267880e506a82b4133ca0d505e02e01640ad04a73e0e204b81d40e6037010405e01100774107c03800f0060e20104062011e202c015e0ad04f8212f807d03c81b00d604101de783241800be05d82dc15e0ac0530264120084bf45d12aa071025812805b82bc14e02d008f0235783c018008003f81900c2050027810407c0300107c8330120061028f023579740aa81c408c03f41f20cf06482f017009f04e8184040011d6065d07f83d81ae09904b01380917e01500980480027841b40d9064f101f00f007002b810007803000c003f7e8aaa0f805601e0059abcba05550700182e815541f80f803e01e3b51740aaa0e00305d02aa83e01c007803076a3579748aaa09800c7602f01760b00568290117abcbf417007c02b015008003881b80a004d0187f03dc1c00ce05f028013e0960476783281760af04d0230117d58d5e073e200b4026011fd07a039819a0c905d82a413bfe0fd072833417609d9401e40ce03701800a40492c03600ec06002f0168032aa833815804e01676a39f83c00e1c40bc04a010007903880a402f55038812e09400bc052011007f0235783800be05400fdd02aa801f3813c0900478216c008003081780b004f010004630037010007c0320140046af0bc04a01f80f804001f00d406401b80c00538d8ba21c405800b805197c1ec0f4074036816e07802476a357871025c12803880bc052008aa80238003e41ec0e807282e3601920b804c8258128087,0x172c16d3161f15b9153914b9144913d91382131e12ba1261122211e3116610f5109e1061100b0f8b0f4c0f1c0ed20e7b0de40d570ca30c670b8c0b190ada0aab0a2d09e109a20956091708cb087f0829078f071f06c906a40674061105c80571051a04db04a9044503df0393036e033202ce027701dd0191012b00b800a000560000)))) else (if page < 21 then (if page < 19 then (0x7101fe0fd06f033c15e0aded66af0e205f82f016009703f81fa0c004001e40e206102a00f807603801800bc041c0c38814104001e40e204101780a75887101f20600107101fa0f906002b415209f04cf101fe0fd07503801920ad0548270133ac42820fc03c818408203b01bf101fe0d4053027c13208eea06482dc1520a60520267b59c08d5e17e0bc05801fc0fd06002f0100079030815007c03b01c00dc041da8d5e08003881a80c804101f00f006e03001480231b174438802e01600a3b51744aa81c409704b00e00300140047a819a0bc05b82bc15a0aa053ff833c17c0af0550298109740aaa0fe07c01f80f1c409704a01f00e003c01c00c00300160046c007103081780b8041008eaf2e81554388078030816808203c01df10282080030815c0a00410136b10e205041fc0f004001840bc0380180050023740aaa1c40a081e40e206002080a4031abc2f017009402dc10007903901c40c203801b80c00520110050018009fa0f6078038017c0bb04f81f80e006002700bb880d4067827c1340990426af09703c01c0066032018007c03b01800bc01d740aaa005ba0555005c8810758155038812c09404601980ae05602a007003001700800338d8ba21c40a0833015c0ac0540104061b40d406482dc1320940445d008f027813003e01b808003400ed605d109603301580a801e00c0055dac2f00fc07c01d80b0041d5c1c4096033015c0ac05476b0be03f01f008003d0170079a182500c805702b015003801b80c31b174425c0ae05602a009e03e01d80dc061740aaa073e205c027408003881ac0d003e018006b5887102f012c08c038010007903880c005a02000ceaf0e203800f207102d010406002d00ceaf2e807101c0079038810406002900ceaf0e203800f207102d010406002f00cf1028208003e81e40d603e00d6af0a083e0100079038818409203801b80c0041c40a082000f207102480800337804001e40ec07102b81275885e025c0b704001e40e206102d015807c03b01c00dc06002fe061c40bf04b81ca0e104001f00f207101f00c005fdac3880e507081f80f9c08d5e1c40a082000f205a020806788141078038415c09e03c81c408202e00f7032e8155438808003e81e40e2041018007fb51abc2e013604001c80e2068028013407c03801b80c8060016d5e5d02aa83c00e1c0c2f017007c02000e206102480e006e030e202000e206e0360124082030be01f40f207102e010405b04043abcba217809704a01c00ae05402000f2071030010407c03b01b80c2580f807001c40d2066032018007603001680a7fc1f20ee06f036c17609f,0x1dbf1d681c591be61ba71b431ac51a5f1a0819b218bd181617ca174a16e71691164515ba156314e3147f13e51365127d11e6118f10f510d010ab10960fd50f550eff0e8c0e190dc00d670d010c8e0c010bdc0b5e0ab70a3709b7093708d3083907d5077e06b0060905bd054a04bf0432036403250298023401dd01c900ee00560000) else (if page < 20 then (0x7003381980710288046f007f03c81840aa0379601f40e202d01500a71a07101f80a901700b3880ff07e83941c3b60cd05d827410bc40bc8104023c40a00104061da8d5e17e04001fc0c805402780f807755022005002680c0052020008803b6016e09904a022010faa0cd05e027413408ced46af0e2050410007d03300c005b550388080028013c08202d00c8047b51abc38808003c81a8082030014d540e204400c204d02080a403e011e2014009a041014804400bc08d606870e2038019808003c810403e011b002000f206102a8134040011e2036c19e0cd06482bc13a099aa814104001840bc05501e00ec07003701900b404001f008de02300b704001e40920370100064023ac0ba01c407c038019c0c805602a010005402080a0023ac0d0e5d00e2038019c09e0400150082011e046b034397403880e0067027810004101876a357974038811e08c038004001f00c8046aa04b02500cf064830017c0bb05b82bc15809904800ec07003701800b4052011d406782f817609f04e8258109c407a03941780a904a7101e80a404e8266fc071025011805402600f2061020dd00e202000f206102080c005e02d008eae2aa04401ca0b805482740c203001780b40400190088018009da8d5e1c407f03e0100078032010406002fbf45d10e205041ca0a5017804757974038809e040018409e04101855408c03a01bc0cf06482f81700b7054827c13403801b80bc04e02000c8046e8155038811807f833c13a038017808002200fed65d00e205041f80f8030810406002f00f804401d55038808003c818408203001780640237403880fe07002b8100079027810406002e0168047b518d838811e08e04602200e1057010406002e008cb01b80d0066832818803b01800bc05bc40a082000f204901800a4023da8ba01c409704b02200cc028010406002f0168046e8071025c12c036010406002f0168046e8071028203e01800bc04001f008801208077801be0d5067027b5883000fe07103201780a004101f00c3f81f20c005d82dc148094008dd204f00bc044012008803c0097004001e40e2067028013c061dac3880e103c00838808003c81c408202900c80479f15579f169fa09abc1e0070d6068707e83e81ca0e106e030017808003881b808203e01e00e0060011e205041f20f404001fc0e407101f00ec0600290110080032012008802800ddacd5e0fe078038018008003881900a8050027810407c030ff06782dc13e09a04c8213f813c07e027804401e004ed45d10e201c005c02c,0x1ccf1c861c3c1bf21ba61b691b2d1afd1acd1a4d19da1991194818d5186217ef177c17251698163415d0150f149113dd135012c31236113410d11087104a0fd70f570e890dfc0d960d230c2e0b940aed0a6d09c6091f08a1083d0796071606960682064605c6056304fd0499045a03f603de03c6039402ac01b900f800a2004c0000) else (0x3ab1c0c25c07103200ec06e030017803b000a004101f00f00700300088030011550388128027810405a029008802b5887102e00fe0388184092041016f030a081e40e206a032010406e029ba21c407002a00f207103501800837809402000f207102c00c0052026aa812801b80c00520240088028009ac425c0f003200ec06e030017803bab1c0c38814103e81e40e2030016d540e204a0230030014808003200ae801c409704a01c006001780a4023d00e046af0e205f02f007d03c81875885c010007903881b80a0030016f40376955038812e09600bc05a011e046af0e205f02f007d03c81840a9ac438811e07081e408202000f8067ab1c0c2f807d03d01e40e2066020f101600a905202000f205802080670010007902b810407c03c01b80670010005002080f80600110070022000e206e028013408203e01c00b7000fa06102f014009a04101c00c30010006102f01700a004101f00c2aa04400c204901800b403e011e7e1c407f03f01800780100046aa071015a04101d80bc052011e203fc1f20cd05782b413e099d621c40a083fc1e00e10400107880ff07e832415e0ad04f82675887101e00e103c81c408202daa81c408f01fc0c201f0088013fc19e0bb057829813e09601dd8010007d03881840aa019008c600aa037014808003e019008d540a081a007603701680a40236e07f035810407603701800be0008203b01c00bc05a0240065f010007d03c81ac09a03bba01c40a0838408202f008fc02dc13807802080f802328038812407002d0148046000ff07703781a80bb05bdf00fa079035817008203ce205f80fe07903881ac07d1002800bc05a020008802e5807102680f005a024008de010007d03c81bc0ce037e203000fe07102f010405fac438814103e81c409a041ea06482dc1520a605202238817803c81c40b0041014f1009e0410180044018008e2038010007103000bc03f7443880ad03800b8051dac3880e106781f80f9fe0cf05782a814c09fe506482dc1520a604467832416e0af04c821e3003700f80640220059600ec05a029008802ef807d03c81840b603be2035c19e0af04f826a5007903880c0052023,0x18a6182617a9173616c3165015dd156c14f91486141313a0132d12ba124711d4116110ee107b100a0f9a0f2a0eba0e4a0dda0d740d0e0ca80c440bde0b7a0b140aae0a4b09e70983091d08ba0857080007a7075106fa06a3064c05f5059e054704f00499044003ea0393033c02e50299024d020401bb0172012800de0094004a0000))) else (if page < 22 then (0x1ab8aa81c406702000c204101700a0032011d5c55408f044019c06101d80dc06002000f80477605f82f008003f81e40ac04f01d80dc033c407f833c1620af055827c135c08d1065d0b0046019008003080dc040019008dd02aa07101c00c004e826008201f008f4037615503880e003c81800ac0410148064023dace046af2e807102820fd07c827413208003080e0041c4077033c19a0c905782741337e8ba257e2aa07102f817009604a023c11007e032415e08003c81c409e03e01800a004001f008f402fd17443881780a082bc10007d03c8124070030008dd22aa838013806000e6b02aa07101fe0f907002bc138099038013c082011bf45d12aa071025011005781c4092038018008003e011bf45d10e2036819209904b02501000790388104061c20d405d82dc13a099ed45d22aa8270039abcaa81c407e01c408202f01680475807101fe0e104f027010007102080bc0237e83880e1060027810007002080bc023abcba45550e203f013808003c81c40a0041017804401dac0aa81c407f838419e0c906002a413e071028010405e011d601c407f83f01c20cf04f82000f205102080bc0237e83880ff070832413e08003c81c008202f008f101c20cf066832415a0a904fd540e203000e204d02080bc032011be05e01fe0fc07c03c01dc0e006002f815c080038818007803b01c00dc05d5503880c002f014008202d00f80471a174025011805702a013003801b80c00400110056af2aa07101c0071030010405e02d008f563819abc38817807002000fa079038810406002f00cdd02aa07101fe0fd070030013a080038818008202f008cb80e204f01b80c005e02a008eaf2e815543880e003881840a004101800bc0335502200c0038818409e04101f00f007603801800bc032011d5e1c407001e40e2061028010406002f00ceaf2e9155438809e04001840a004101780b403c011aa81c4028010405e02d008d540e203801800ae05601c00c0041017804401d740aa81c407e83e81f00c005f0274100070030814008202f008eaf0e203f01c0080038018408202f00f80478197e83880fe060027408202f008dd00e2027403c018d5e5d02aa87102820800308140082012e203f419a0ad04ef6a2e8155438816009d02000c205002080bf8117e8aaa1c407f03f418009f04e82000e206102080bc023740aaa1c40b004e810006102d814007c020aa81c4060014008202f00c804401955038814102800c005e02000f8046fd1744aa81c402080bc052011ba45550e205041380800308104024011e20580274080030816c0a003e0150083c40835502300cf05f02dc13e09d04d025406e02000c8046e8155038811e08e04602200e104e80f8070030008eaf0e2050410007d03c81980c803e0098028009abc38814107002000da066032018008202f016d540e205e025811804001e40c20300168064023da8d5e5d00a080f007603701800b4052011bc04a016e08003c81d00d003701800a4049d58e0617004001c40cc06402800bc05bc08d5e0c003c818409e04d02080f8079800800280104078038018004401c008,0x234122b4221a218d2129208f200f1f751ec11e5d1d271c731c271b801acc1a2519dc199d192a189d181d176916a81601156715031490139d132a12831203114f109b10370f9d0edc0e4f0da80d4f0cb50be70b5a0ae70aa80a2809eb095e089d0810079d072a06c4064405c605b1050a046303c9032f02950208017d00fd007d0000) else (if page < 23 then (0x3880fe07c03001000700208047880f8070827413007803801040237403880e105782741300790380158082019008f1023c11c08c04401e00e105702740e003e01c00c005c011c681c407a03801ae0cc064830015e0a904e826009a041008e862aa07102200fc07282a413206101800b803e011e203f81f00c004e0200082011d601c407e830015e09c04c02000f207102080475819742e00fe07e83d01c20c805f02ec15e0a904202000f207103200ec060011e203f81aa0c00400104023ac0ba21c406603000e204101700a0022008bf41c405402701300800388184082011d621c407f03801800ae04e0200082011e203f81c20a804f026010007f03c81c408201e008dfa2e8871015009e04c02000f20710208078023abc3880fe070830015009e04c02000fc0790388104023abc388178054027813008003c81c00c8041018007b5797e43880fe07c03841800ae04e82000f80540208046fc07101c20a804e8104023abc3880fe07e038018008002a0104023c407f03841800ae04f02000f207102080bc023abc38817e07f038013808003201800bc041e203d81c00de067830015e09f04e0240109c8041008eb10e205c02c013607f83e41e808003881b80c205f02800f80700300106b10e205c02c013a07f83f41f00f404001c40dc06102800f8060020d621c407f83e41e80c004001780a00410186b10e203fc1f00f406002000bc05002080c3880fd06f035019e09f04e82138185f82e008003f81c40c205002780f80760370187032e907102820c004f027010007f0308138082012008f0331b07101fc0e006002b8138041008f3f35785f81fc0f004001c00c805402780f80777e0ba05550a082a01300410180046e8155428203801800a40400190088023579748aaa1c4070830013008003881400820300148062e915543880e104f02601000710288104052018008dd02aa87101c209802080a4023abcba45550e2038418009d04001e40e204f02080b4023abcba457f0e205f825811e0708274100071033013c06002d0100063581740aaa1c4070833818008002d013808202e01400640239a0c9054827410b740aaa1c4067030013a0800380184082029008f3f35787101f20c004001c00c20410148064023abc3880c004001e40e20610278104052011d605d02aa87101f00ce0600274100071030810405c028008dd02aa87101f00e004001c40c004101480475787102820800308140082023ba05550e203381800a804e82000f20700308104023740aaa1c4077033c15e09d04001e40e006102080b40237e8aaa1c407802bc0e002c01455409604400e204d01d80c005a020008dc010007903881b0092030008d5408801c40c203001680800320110075540e201c40c204902080a4023550388050026810405201f008f030e205f82f017004001fc0f2072038814007c0380185540e202000f207102080a403e011e046af0e205f82c011e04001fc0c2050010007f811abc3880c004001fc0e20610278104023550258110038814009a03b01800b4040011aa81c406001c40c20490208064023ab8aa81c406702740c20410168046aa07100a004f0268104052011,0x23f623922321228721c8210720601ffc1f621e601e091d7c1cfc1c7c1bd71b3d1a8919e2192e18d5185517bd173016a51683159b14c0143313a61342129b11e7116710cd105a0fda0f260e7f0e190d650c8a0bc90b8d0af30a5909cc090b087e0818077106bd065705d7057304f3048d042703730300026601d9014c00d900660000) else (0x1abcba01c407f03801980ac054027810007a03c81c4082011d5c12c06602b00e203c01200475797403880fe07002000f4079038810405e011,0x1c10100009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1475 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10234 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000004000000100001000000011004000000106020000000000020000000000020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10235 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10235 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10235 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10235 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10235 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10235 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10235 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10235 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10235 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10235 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10235 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10235 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10235 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10235 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10235 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10235 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10235 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10235 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10235 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10235 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10235 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10235 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10235 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 3, refAt (1472+i.val)<10235 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1475) : refAt i<10235 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10235, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1475) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10235, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1475
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b0013c0ca4004f09f30013c11d4004f0b510013c2194004f09170013c2464004f06370013c2c3c004f04210013c1adc004f002702e44069e16a201a781d78069e16fe01a785b98069e16da01a7846b8069e13e201a780458069e07d601a781948069e08ea01a781f88069e036601a7854a8069e09c601a782ac8069e0c7201a784078069e07ee01a780d380b9e07e602e782d480b9e08e202e781f280b9e07c202e781ee80b9e05ce02f781e980bde07ae02f781ed80bde07be02f781f180bde07fa02f7821980bde137a02f7802f80bde0b9602f783b880bde0d3e02f7834c80bde14aa09688173c2dfc05cf0b730173c235c05cf09f10173c011c05cf00410173c00fc05cf09070173c1b4405cf02e7017bc0f8c05ef0577017bc0f7c05ef005f017bc0f6c05ef03d7017bc0bdc06330319027bc15cc09ef0b3d027bc29ac09ef000f03c540c6607be031981ed80c660ada0319836880c6607e2031981bc80c6611ae031984f880c6600920319802080c66007e031981f580c660652031981f780c6616a20319848380c660332031984e380c6616ee031983f180c66031a031982b580c6616320319822e822da05ef005f017bc0fcc05ef08d7017bc27c405ef0071017bc013c05ef0acd017bc2a94116d02e781f980b9e0b5202e785bf80b9e16e602e7846b80b9e13e202e7803880b9e008a02e7802080b9e08ea02e785a880b9e036602e7854a80b9e120e02e7821980b9e137a02e784e680b9e0b9602e7820680b9e0d9602e783b880b9e00ca02e7846680b9e0fb202e7817b80b9e0cea02e680d3c2d44034f0b7300d3c2a54034f04e300d3c18e4034f0b7f00d3c0fc4034f037900d3c235c034f09f100d3c025c034f008b00d3c01c4034f004d00d3c011c034f03eb00d3c0ca4034f09f300d3c11d4034f07fd00d3c1f94034f03ef00d3c06cc034f090700d3c21dc034f03e500d3c0f84034f03dd00d3c0f64034f01a7018cc0f4c063303d7018cc0f6c063303df018cc0f8c063303fd018cc017c06330319027bc112409ef040f027bc01e409ef089b027bc1a3c09ef053d027bc0edc09ef0911027bc0cdc09ef03e9027bc29d409ef0a77027bc27f412d9044980cf8112607a6044981eb8112607b6044981ef8112607fa044981f28112607c2044981ee8112611ae044984f8811260116044981f68112616a2044980cc8112601c6044984b48112616d60449804281126030a0449858b81126141a03f8818cc069c063303d3018cc0f5c063303db018cc0f7c063303e3018cc10cc06330b51018cc2dcc06330a95018cc138c06330639018cc06cc063309f3018cc11d4063303eb018cc235c063309f1018cc025c06330877018cc0ff4063303e5018cc0f84063303dd018cc0f6406330b7f018cc022c06330071018cc012c06330329018cc0fbc06330907018cc104c06330855018cc2ab406330445018cc11240633040d018cc01cc063305c1018cc276c12f901a785a88069e036601a784f98069e08ea01a781f58069e152a01a7846b8069e13e201a7804b8069e10ee01a781f28069e07c201a781ee8069e07b201a785b98069e16fe01a782718069e16da01a781d78069e07e201a782ac8069e101e01a781fb8069e034e0319831c80c6606f2031981f780c6607da0319848380c660da2031984c980c6612420319818c813de07c604f782bb813de07be04f782b5813de07b604f781eb813de0ae604f784e3813de16ee04f781af813de0ada04f78556813de159a04f784a5813de134604f78365813de0dce04f7805d813de154604f784e4813de081a04f78366813de15f60570818cc2dfc06330b73018cc2a54063304e3018cc2db406330b51018cc0ebc063303f1018cc15640633080f018cc0fdc063306d1018cc264c063301b3018cc27cc06330475018cc0fac063308d7018cc27c406330097018cc21dc063303e5018cc0f84063303dd018cc0f6406330639018cc13dc06330573018cc0f5c063303db018cc0f7c063303fd018cc017c06330551018cc104c063305eb018cc19d4063306cb018cc141c06330af5018cc0c6410930aa9045e419d607e2067580668280a0bd708d702f5c27c40bd7003f02f5c241c0bd7040702f5c17540bd70b25045e4154608660551846b81546155a0551855c8103209ef0b73027bc2dfc09ef0a95027bc138c09ef0b6d027bc2d4409ef03af027bc0fc409ef0559027bc203c09ef03f7027bc0de409ef03ed027bc271c09ef018d027bc0d7c09ef0507027bc033409ef00bb027bc13dc0aa3076d02a8c1cc40aa3084903794141e0da20507846b8141e13e2050780208141e07d6050781948141e120e050783d88141e0d960507827f8141e10ce0af4827bc2dcc09ef035f027bc2d4409ef01b3027bc27cc09ef0475027bc0fac09ef0a95027bc235c09ef09f1027bc025c09ef0877027bc0f9409ef03e1027bc0f7409ef0b6d027bc0ebc09ef03f1027bc138c09ef0559027bc203c09ef0639027bc2dfc09ef0329027bc1f9409ef03ef027bc0fb409ef06e7027bc033409ef00bb027bc272409ef06bf027bc27fc09ef062f027bc06dc09ef04f9027bc13dc0a0f01c10283c04440a0f00dd0283c037c0a0f0b810283c19d40a0f04130283c15440a0f09af02ba40fde16a203f7831c80fde075e03f781f880fde0ab203f781bc80fde11ae03f784f880fde012e03f7802480fde07d603f7819480fde08ea03f783fe80fde0fca03f7823c80fde07da03f780d980fde120e03f7842380fde06e603f781ac80fde138a03f7805b80fde0dea03f784e380fde032a03f781b280fde09f203f780e080fde170603f7821980fde0b9603f783fd80fde15c603f781fb8141e07e6050782d48141e0d3e050782068141e0a0e05eb8032817ae0dda05ea8571c235c15c709f10571c025c15c709f30571c11d415c703eb0571c2d4415c701b30571c2a5415c708770571c0f9415c703e10571c0f7415c703d90571c2e1415c703d30571c103c15c70ae305c3c0f5c170f09a905c3c0fe407b5) (ReplayFast.packedGroup 4 0x31985b980c6616fe031980d380c6607da031981f880c6616da0319857080c66004e031981e980c6607ae031981ed80c6607be031981f180c6602a20319841480c6616a2031981d780c660386031981bc80c6611ae031984f880c66012e0319804580c6608ea031981f780c660366031981cd80c66154e031983a880c6603820319808680c6602260319821780c6605ce0319817b80c6607ca031981f080c6607ba031981ec80c6607aa0319818c80fde081e03f785b180fde132603f7858680fde166e0b38818cc229c16dd02f781f580bde036602f7823880bde10a602f782d480bde123202f780468145205cf03d30173c2a5405cf0b570173c15fc05cf04130173c104405cf03dd0173c290c05cf03e501f04009e1052002785a88009e075e002780e18009e11ae002784f88009e009e002780248009e008a002780208009e007e002780218009e07d6002781948009e08ea002783f28009e07e2002781f78009e0736002784d08009e120e002783688009e10de002785188009e1522002783d88009e1326002784908009e14b2002783c18009e112a002783ad8009e004e02e781f180b9e07be02e782b580b9e07b602e781eb80b9e0fc602e785ad80b9e033a02e7845480b9e0ec202e7845382e0a004f08950013c24c4004f03eb0013c235c004f09f10013c0104004f09070013c2684004f086f0013c1ab4004f0a090013c0114004f07830013c025c004f))
def a0 : List (Nat × Nat) := [(19,0x2e807101fa0e1060027413008003c81c4082011), (211,0x1c407f03f41f00e00600200082011), (371,0x5d10e203f81c20c005702b013c08003c81c4082011), (379,0x35887102fc0fe072838410007c03d01e40e203e), (396,0x3880fe07e83e019a0c004001e4082011), (548,0x35817443880cc06002bc15208003c81c4082011), (757,0xd606af34397403880f8070033818009d04001c409a04101700a0032011), (826,0x3880d706782bc13e09d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d300fac069c03eb006500fac083403eb06d100fac07d405cf05730173c29ac05cf06b30173c0c5c0f1501f58483807d6004e01f58046807d6149a01f582e5807d6086601f581f1807d6034e01f585bf807d6132201f581ef807d607b601f581eb807d607a601f585b6807d616e601f58106807d60da201f58582807d60ad601f5857a807d60d9601f5846b807d613e201f58020807d607da01f581f5807d616a201f580cc807d606c601f581b8807d602c201f580fa80b9e033e02e7807180b9e15fe02e7826d80b9e0cea02e780c280b9e101e02e780d58157a041b00650106c0f8c041b03df0106c0f6c041b03d70106c0f4c041b08d70106c27c4041b00450106c00fc041b04750106c0fbc041b03ed0106c0fac041b0b510106c0e74041b09070106c0644041b03590106c2aac041b01510106c15b4041b0b750106c2bf4041b05730106c2c4c041b0b110106c15ac041b05770106c282c041b09d90106c203c041b052f0106c1bc4041b087f03144069e060e01a782fd80c22011b00270046c0234034f03e300d3c0f7c034f03db00d3c0f5c034f03d300d3c009c034f008d00d3c0f8c034f03df00d3c0f6c034f03d700d3c241c034f076300d3c16a4034f0b7f00d3c0fc4034f0b7300d3c0de4034f08d700d3c27c4034f004100d3c27cc034f047500d3c1f94034f03ed00d3c0fac034f0b5100d3c0e74034f01a70106c1b44041b09930106c2484041b0a590106c15cc041b056b0106c0d8c041b03710106c0584041b01f50106c038c041b04db0106c0614041b072d0106c1a74041b06910106c1d4c041b00690106c1034041b052f0106c06ac0b1501f581f1807d607be01f581ed807d6120e01f58013807d60ec601f585bf807d616e601f585b6807d611ae01f584f8807d600e201f58027807d608ea01f582b6807d602a201f58365807d603ea020d82bb8083600be020d856680836154a08b880fac0fc403eb00cd00fac1b9c03eb03e300fac0f7c03eb03db00fac15b403eb03ed00fac0dc403eb03d700fac0de403eb08d700fac27c403eb004b00fac11e403eb03eb00fac2d4403eb01b300fac0e7403eb011700fac1cac03eb0b2d00fac02a403eb01c300fac10d403eb036d00fac179403eb080f00fac14bc03eb00bb00fac045403eb09c900fac066c03eb057100fac1afc0f9101c3846b8070e13e201c380258070e009201c385a88070e036e01c380b38070e134a057480d3c0f7c034f03db00d3c0f5c034f03f100d3c0de4034f08d700d3c27c4034f008b00d3c011c034f003f00d3c0fac034f032900d3c27cc034f047500d3c1f94034f0b5100d3c06cc034f090700d3c0644034f035900d3c2aac034f015100d3c069c0387057300e1c1d7403870a0100e1c238c03870b0d00e1c00040387000500e1c25240387095500e1c217c0387006500e1c1e140387033703474069e07be01a781ed8069e0ada01a781f68069e073a01a781b18069e138e01a784fc8069e01c601a780dd8069e12de01a782b58069e00c601a7858b8069e0bde01a783368069e0106074680a8c00fc02a30a1500a8c268c02a3001b00a8c01940b59008d8483802360ec6008d82d48023611ae008d84f880236012a008d84f98023607d6008d82198023616b2008d83ce802360b96008d82068023613fa008d853381942004f0b7f0013c0fc4004f0b730013c0de4004f0b6d0013c235c004f09f10013c025c004f008b0013c0124004f03eb0013c0ca4004f04750013c1f94004f03ef0013c0fb4004f0b510013c06cc004f039b0013c241c004f03af0013c069c004f0ae10013c0544004f00270046c2654011b030f0046c16a4011b04710046c0f94011b03e10046c0f74011b03d90046c0234038703d300e1c0f5c038703db00e1c0f7c038703e300e1c10cc038708ab00e1c172c0387077100e1c1a7c0387098b00e1c07040387044300e1c1684038705d700e1c0ff403870aa700e1c10440387071100e1c18740387090b00e1c1c6c038708a701fc40236120e008d84ca802361052008d85a880236075e008d846b8023613e2008d804b80236009e008d802480236008a008d802080236007e008d80218023607d6008d81948023608ea008d83f28023607e2008d81f7802360736008d84d0802360da2008d8437802361462008d8548802360f62008d83c1802361412008d84988023612c2008d844a80236166a008d8432802360eb6008d840b802360ab6008d81f18023607be008d81ed8023607ae008d83f18023616b6008d80ce802361152008d83b0802360ba2008d85c1802360b8e008d8453815aa004f0b730013c069c004f08290013c0fb4004f03f10013c2db4004f0ae10013c070c004f0b7f0013c235c004f09f10013c025c004f008b0013c0114004f03eb0013c0ca4004f09f30013c11d4004f03ef0013c2d44004f01b30013c241c004f00270046c0f4c011b03d70046c0f6c011b03df0046c0f8c011b03190046c0834011b02e70046c2d84011b0a270046c023403eb0b6500fac19bc03eb055b00fac07dc03eb040f00fac07d4067f03d9019fc297c067f03dd019fc0f9407c101f7803c807de14ee01f7830c807de067e055680fac103c03eb01f500fbc07dc07ef03d901fbc017c07ef03dd01fbc2c3c07ef03e101fbc11c407c902e780cf80b9e11ae02e784f880b9e012e02e7804580b9e07d602e7819480b9e13e602e7823a80b9e16a202e7854a80b9e033202e7822480b9e08e202e7835d80b9e148602e782d480b9e12d202e7848c80b9e07ba02e7858780b9e07c202e7802f815e2041b0b730106c2dfc041b01a70106c0fb4041b03f10106c2db4041b0ae10106c009c041b03d30106c0f5c041b03db0106c0f7c041b03e30106c20a4041b0b510106c0ebc041b01c30106c0de4041b08d70106c27c4041b00970106c0104041b04750106c0fac041b01b30106c2a54041b09070106c2d5c041b08550106c2d74041b02e70106c2454041b01650106c1ab4041b07f50106c083407ef01c101fbc02340a29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f58046807d6105201f581f6807d607e201f585b6807d615c201f58483807d6004e01f583b1807d611ae01f584f8807d6009e01f58022807d6008201f5801f807d6008601f581f5807d6065201f5823a807d60fca01f581f7807d6134201f58437807d6146201f58548807d60da201f583d8807d60f0601f58504807d6132201f58498807d6112a01f5859a807d610ca01f583ad807d6149a01f5840b807d607c601f58356807d614b201f581ef807d60ba201f581ed807d6115207e28046c009c011b0b7f0046c2dcc011b0b6d0046c235c011b09f10046c011c011b00410046c00fc011b09070046c023403eb0a4d00fac172c03eb099100fac10cc03eb03e300fac0f7c03eb03db00fac0f5c03eb) (ReplayFast.packedGroup 2 0x106c241c041b00270106c07d4041b03d30106c0f5c041b03db0106c0f7c041b03e30106c10cc041b05cb0106c2934041b0b730106c0234041b08290106c2a54041b07cd0106c0f94041b03e10106c0f74041b07630106c2dfc041b08d70106c27c4041b00450106c0104041b003f0106c010c041b0b5704d6407d616e6))))
def a1 : List (Nat × Nat) := [(19,0xe203f81fa0f80600200082011), (70,0xe203f81f00e00600200082011), (168,0x2e807102820e004001c407c030017808003e011), (211,0xe203f81f80f807001e00c0020), (225,0x2fc17403880ed066810405e011), (250,0x2e807101fc0f80600200082011), (251,0xd5e1780a082000fe07903881a80c805a02b010406e029), (262,0xe203f81f00c00570200082011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b0173c012c05cf03eb0173c0ca405cf04750173c1f9405cf04790173c0fc405cf00650173c2c1405cf05050173c18bc05cf01b50173c06dc05cf020d0173c203c05cf016d0173c02ec05cf08890173c130c05cf01090173c0f7405cf01430173c065c05cf04130173c1f04051902d381f880b4e06f602d381f680b4e06ea02d381d680b4e08f202d381ac80b4e138a02d3837a80b4e0fae02d3810680b4e101e02d38412823d2041b037b0106c05d4041b014d025e400ae011a002b84d0800ae0d92002b81f8800ae004e002b8363800ae06f6002b81f6800ae06ea002b85a8800ae075a002b841f800ae16da002b846b800ae13e2002b8038800ae0092002b8020800ae07d6002b8194800ae08ea002b83f2800ae07de002b80d9800ae073a002b81cd800ae152a002b8483800ae02be002b81b1800ae0fba002b84e3800ae138a002b80c6800ae06be002b8368800ae0a3e002b8158800ae033e002b837c800ae01c6002b8329800ae030a002b82e4800ae111e002b8280800ae09fa002b8365800ae0352002b80c7800ae0056020d84e4808360e62020d826180836077a020d823180836115e020d80b6808360336020d8077808360222020d806e80836101e020d8396808360ea2020d825e808360356020d832e80836036e020d852b8083614fa020d83178083611fa020d818b8083610a6020d83d2808360a32020d82b08083605a2020d8169808360bb2041e8046c2684011b06c90046c009c011b06c70046c2d44011b03ad0046c20fc011b0b6d0046c235c011b09f10046c012c011b00490046c011c011b00410046c0fc4011b03ef0046c0fb4011b09070046c0234041b03e30106c0f7c041b03db0106c0f5c041b020d0173c1b4405cf02e70184c15cc06130b3d0184c29ac061308010184c2bd4061303110184c281c0613016d0184c1b2c061307970184c15d40613080f0184c15b4061300eb03b540b9e041a02e7836880b9e011a02e781f180b9e07be02e781ed80b9e07ae02e784d080b9e0d9202e781f880b9e004e02e7836380b9e06f602e785a880b9e075a02e7841f80b9e16da02e7846b80b9e13e202e7802080b9e07d602e7819480b9e07de02e781f680b9e073a02e781cd80b9e152a02e7848380b9e02be02e781b180b9e0fba02e784e380b9e0aea02e780c680b9e06be02e7815880b9e0df202e7807180b9e0ca602e780c280b9e111e02e7827e80b9e0d9602e780c780b9e139202e7839880b9e0eda02e782b880b9e077a02e7823180b9e115e02e7850b80b9e022202e7806e80b9e002a02e783a8823b2056303750158c0ca405630a950158c251c056309070158c132c056304510158c1364056301050158c0614056307a10158c06a40a01020d80468083607c6020d81ef8083607b6020d81eb808361342020d83648083607e2020d8013808360d8e020d81bd8083607da020d81ba8083616a2020d81d680836107e020d846b8083613e2020d804b808360092020d80228083607d6020d8194808360ffa020d83f28083608f2020d81f780836152a020d84a380836120e020d80c88083606b2020d84e2808361556020d84e3808360fae020d80ca808360ae6020d8266808360aea020d830f808361152020d80fa808361322020d84a5808361262020d844a808360ece020d8326808360f26020d82ad8083600de020d82d18209a03eb03e300fac0f7c03eb03db00fac235c03eb09f100fac1de403eb056d00fac1be403eb004900fac0fbc03eb061f00fac011c03eb03eb00fac0ca403eb07e500fac1a4c03eb0a7b00fac29c403eb019700fac15c403eb054700fac066c08b1008d854a802360c1e008d81f2802360e0a008d84d0802360d92008d81f880236004e008d83638023606f6008d81f68023606ea008d841f8023611ae008d84f88023600e2008d80208023607d6008d81948023608ea008d85a8802360366008d8483802360866008d83d380236131a008d8487802360b96008d82e780236081a008d81f4802360d8a008d85788023608d6008d857a802361652008d8365802360076008d82b98023607ae008d81ed8023615ee008d8464802360562008d802c82332007703f1001dc0dec007703ad001dc27c400770097001dc0104007703eb001dc0ca400770475001dc0fbc007703ed001dc0e6c00770907001dc057c00770363001dc1f74007709c7001dc06340077035f001dc0234007700e3001dc194c00770185001dc1574007704fd001dc00ec0911008d81ba80236152a008d84a380236120e008d82658023608a2008d82a08023609b2008d8082802360e46008d80c2802360f42008d80c380236035206848013c2db4004f08d70013c27c4004f00970013c11d4004f03f10013c0fb4004f0a950013c241c004f0b730013c2dfc004f00270046c1d8c011b07cd0046c0f94011b03e10046c0f74011b03d90046c023403eb0ae100fac20a403eb01f50106c0f4c041b03d70106c0f6c041b03df0106c0f8c041b04330106c172c041b0a4d0106c083405cf0b610173c103c05cf0a2704f140836041a02e7848380b9e004e02e780fa80b9e07a602e781eb80b9e07b602e781ef80b9e07c602e7821980b9e0b9602e7852680b9e16e602e7804680b9e105202e781f680b9e07e202e785b680b9e15c202e7854a80b9e0f9a02e781f280b9e0ec602e782d480b9e16fe02e781bc80b9e11ae02e784f880b9e012a02e7804580b9e009202e7802380b9e008a02e7801f80b9e07d602e7819480b9e08ea02e785a880b9e073a02e781b880b9e089202e7817380c26122e0309849080c260356030981fc80c260a5e030983a981caa05cf03ed0173c0dc405cf01990173c0f9405cf03e10173c0f7405cf03d90173c0f5405cf07630173c0f4c05cf03d70173c0f6c05cf03df0173c0f8c05cf05b10173c1b0c05cf03f10173c0de405cf039d0173c192405cf08b50173c100c05cf0ae50173c0fe405cf072b0173c2bb405cf07530173c033c05cf00a90173c101c05cf052f0173c0e641159) (ReplayFast.packedGroup 3 0x2e7826e80b9e061e02e7821980b9e16da02e7816980b9e0da202e7804680b9e107e02e7846b80b9e036602e7818480b9e00ca02e7817380c46157a07448187c0fc4061f037b0187c0fb4061f03750187c0eb4061f04790187c0fbc061f039d0187c0e6c061f07d70187c0594061f07db0187c20bc061f01110187c037c09790309848380c261062030984f880c26012e0309802580c2607de030981f680c2607d60309841d80c26081a0309815c80c26053e0309851b80c260f2206fc8173c2d4405cf01b30173c023405cf05730173c215405cf06e70173c2db405cf00270173c1b1c05cf09a10173c1b2405cf02d30173c1b4405cf03ed0173c0dd405cf03ad0173c06fc05cf08d70173c27c405cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4dd0173c0c3c05cf0b6d0173c0b4c05cf06d10173c0eb405cf08d70173c27c405cf00470173c010405cf03eb0173c0ca405cf03ed0173c0e7405cf09070173c0b9c061300090184c200406130b3b0184c05b406130a6b0184c203c061301870184c14c40ed502e785a880b9e004e02e7836380b9e134202e7836480b9e005602e7854a80b9e128e) (ReplayFast.packedGroup 1 0x5cf0b510173c009c05cf06c70173c268405cf06c90173c00ac05cf0a950173c251c05cf))))
def a2 : List (Nat × Nat) := [(19,0x7101fc0f80600200082011), (21,0x6af2e807101fc0c00548200082011), (29,0x3811abcaa81c407e83e41ca0c0054827410007f0308104060019), (70,0x2e807101fc0c004001c0082011), (250,0x6ae2aa071016004101680a4048011), (262,0x1fa0f4076036c17609d), (344,0x4601f20f4074030016e0ae05602a414804101b80c0032014), (361,0x7101fa0f9072835013a099), (371,0xd5e5d00e203f81800ae04f8200082011), (391,0x7101fa0f907282c015a09d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21b810d8088600ca02218110809761626025c8137c0fb404df03750137c0fac04df01470137c13ec04df01050137409761342025d811f8097604ba0399803782b2204df06f90137c0fc404df03ed0137c0e7404df039b0137c2a5404df09470137c051c04df08d10137c196c04df03bd0137c1c8c04df00ef0257408ee0df2023b81f6808ee06ea023b8407808ee104a023b80b6808ee016e023b82f3808ee0e42023b827d808ee01ce049c8110c019404430b510110c2db4044300270110c1b1c044302e70110c0c640443002b0110c0f4c044303d70110c0f6c044303df0110c0f8c044308d70110c27c4044300970110c01c4044300450110c0fc4044303ef0110c0fb4044303eb0110c2684044309070110c08ec044305810110c2c2c0443063305a14086e11ae021b84f88086e012e021b80228086e07d6021b81948086e0ffa021b83f28086e07de021b854a8086e1342021b84838086e0e0a021b81378086e0486021b83c98086e0ab6021b80378086e13ae0556810cc1be4043309a1010cc11b4043308d7010cc27c404330049010cc011c0433003f010cc0fac04330329010cc0fc4043303ef010cc0fb404330a95010cc251c04330907010cc088404330641010cc086404370065010dc2c4c04370687010dc086c073309cb010e405c60df2017181f8805c606f6017181f6805c606ea017181d6805c608f20171837a805c6105a017180ba805c609f20171825e805c6072a01718354805c60e4601718073805c6016a01718084805c602e2047c8197c2d44065f00270197c0cfc065f0b6d0197c1b1c065f02e70197c0c64065f06f90197c00ac065f03d30197c0f5c065f03db0197c0f7c065f03e30197c10cc065f05cb0197c0fc4065f037b0197c0fb4065f03750197c20fc065f08d70197c27c4065f00970197c01c4065f003f0197c0fac065f03290197c11d4065f07e50197c11e4065f03ef0197c06cc065f039d0197c2a54065f09a10197c251c065f09070197c210c065f07310197c0cbc073304cd01ccc0d94073307d701ccc03ac0733016501ccc0634073300c701ccc12440733076b01ccc06240733080f01ccc05b4073305e701ccc13ec073300e701ccc2594073306c101ccc253c073305dd01ccc06bc07330b5501ccc255c073308cb01ccc0f940733040701ccc29f40733050301ccc1bac073303f901ccc001c073305c301ccc2cfc0733098701ccc27bc0db5033f81f880cfe07da033f81b380cfe06b6099a8197c1be4065f03f10197c0fbc065f03ed0197c0e74065f039b0197c1d3c065f03bd0197c253c065f010f0197c1b04065f00e7022c40c660df2031981f880c6606f6031981d680c6607da031984e380c6601c60319832980c6606860319829580c660bce0319804c80c66101e0319839180c6602ea0319806981aa205cf002b0173c0f4c05cf03d70173c0f6c05cf03df0173c0f8c05cf04330173c009c05cf06c70173c2d4405cf03ad0173c20fc05cf0b6d0173c235c05cf09f10173c01c405cf00410173c0fc405cf03ed0173c0fac05cf09a10173c241c05cf0b670173c0f9405cf03e10173c0f7405cf03d90173c104c05cf0b410173c0f5405cf09bb0173c16ac05cf040d0173c266c05cf0a990173c063405cf0a9b0173c103c05cf015f0173c0b9c06330643018cc14ac06330af7018cc0ac406330347018cc0594086902e781f080b9e07ba02e781ec80b9e07a602e7820980b9e153602e7820780b9e07aa02e781eb80b9e07b602e7846b80b9e13e202e7854a80b9e134202e784a380b9e120e02e7843880b9e07f202e7803080b9e153a02e7855a80b9e0c8a02e784bb81042005700270015c1b1c005703ed0015c0dd400570b510015c0eb40057083f0015c2db4005708d70015c27c4005709a10015c1b24005702d30015c1b440057002b0173c0f8c05cf03df0173c0f6c05cf03d70173c0b9c063300dd018cc2cf406330af5018cc1b2c063300db018c403760df200dd80cf8037607c600dd81ef8037607b600dd85a880376134200dd83648037605a600dd83688037607e200dd81bd8037607da00dd81ba80376075a00dd846b8037613e200dd80208037607d600dd819480376120e00dd80cc8037602be00dd84e38037601c600dd83f180376031a00dd81af803760ca600dd80c280376111e00dd82808037609fa00dd836580376035200dd80c780376019a00dd839880376098600dd84e480376093e00dd83798037602da00dd82b88037601ba032f83a680cbe142e032f83a880cbe002a05768173c1b4405cf09a10173c1b2405cf08d70173c27c405cf004b0173c011c05cf00410173c0fac05cf03290173c11d405cf03ef0173c2d4405cf09070173c15b405cf008d0173c17dc05cf062705634023607e2008d81bd80236075a008d84f8802360082008d81f68023607d6008d81cd8023602be008d81b1802360fba008d84e380236031a02b08015c2d4400570b6d0015c009c005706c70015c2684005706c90015c0b4c005706d10015c0234005703ed0015c0dd4005703ad0015c20fc005701bf0015c235c005709f10015c1f94005703ef0015c00ac05cf03090173c0b9c065f00db0197c0c64065f08bd0197c256c065f00650197c0cbc155100db81f88036e019a00db81bd8036e07da00db81ba8036e08f200db854a8036e128e00db82668036e06ca00db83eb8036e01d600db80b28036e092200db83b58036e01b6033f837b8203a063303f1018cc0334063306e7018cc235c063309f1018cc0104063303ed018cc0fac06330b51018cc0e740633039b018cc2a5406330907018cc0c440633035f018cc2a4c063303bd03a740c4607e2031181bd80c4608f2031181ce80c4607360311837a80c4606de0311810680c4606ce0311840780c460e9e0311833a80ef2061309a10184c1b240613083f0184c06fc061308d70184c27c40613004f0184c0114061304750184c1f94061303ef0184c0fac061309070184c1ec4061306cb0184c2bd4061308bd0184c1d6c12b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2198173808660632021980158086607a6021981eb8086607b6021981ef8086607c60219846b8086613e20219804b8086600e2021980228086608ea021980d980866152a021984d080866120e021982668086604de0219810d808660432022183b4808860db6022183698088600ca022185858088600de022182c8808861032085a810dc235c043709f1010dc011c043703eb010dc0ca404370a95010dc268404370265010dc090404370255010dc28b40465021982ef8086616a2021980138086605ce0219819f80866107e021984a380866065e0219825380866152a021985b6808660d8e0219818c80866099a02198137808660056021981e98086607ae021981ed8086607be021981f1808660432) (ReplayFast.packedGroup 2 0x10cc2d4404330b6d010cc009c043306c7010cc0b9c04330319010cc0fc40433037b010cc0eb40433083f010cc251c0433033f010cc0cbc043304a7010cc08ec04330175010cc08640443070f0110c059404430395025e40866004e0219841f80866128e0219819780866094e021985a880866067e021985b6808660d8e))))
def a3 : List (Nat × Nat) := [(21,0x17403880fe0600200082011), (70,0x7101fa0f9072830015c0a904e8104060019), (109,0xe203f41f20e506a03001620af054027c13a041), (110,0xd5c5d00e203f41f20d405782a4082011), (184,0x3880fd07c83941a80af0500264128084), (268,0xe203f818009c04c8200082011), (269,0x1c407003201580a804e0180082011), (285,0x7101f20e506d035015e0a80500264120084), (371,0xe203f81800ae04e0200082011), (388,0x6af2e807101f20c004f0260082011), (392,0x1c407f03f41e80f007283501700b0057827c13a094), (396,0xe203f41f20e506a02bc15209c), (415,0xe203f81f20e5060026410a011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e300b1c10cc02c705cb00b1c0fac02c7060f00b1c263402c7064d00b1c0f9402c703e100b1c0f7402c703d900b1c104c02c705f500b1c104402c7061103e0401ae03a2006b8015801ae07a6006b81eb801ae07b6006b81ef801ae07c6006b8219801ae004e006b8363801ae107e006b85b6801ae11ae006b81f6801ae16a2006b854a801ae128e006b8483801ae0332006b8080801ae033e006b837c801ae01c6006b8329801ae030a006b8036801ae00d6016384bc8058e081a016385b581c1200d709470035c2d4400d70b6d0035c009c00d706c70035c074400d708d70035c20fc00d7002b0035c0f4c00d703d70035c0f6c00d703df0035c0f8c00d704330035c040400d706f90035c0fb400d700e30035c194c00d7006d0035c01ac02c7018500b1c067c02c703f100b1c0dec02c703ad00b1c271c02c7018d00b1c0e6c02c707dd00b1c066402c702d300b1c27c402c7009700b1c010402c703eb00b1c0ca402c7047500b1c1ff402c707e500b1c06cc02c70a9500b1c241c02c708cb00b1c05d402c70a7d00b1c2dac02c7047100b1c181402c7085300b1c255c02c705a900b1c18bc02c703e900b1c167402c7085b00b1c184c02c706ed00b1c00e403d9006d81f8801b606f6006d81d6801b6138e006d81af801b605a6006d81f6801b60736006d80b1801b6114e006d8106801b60952006d8407801b6017a006d80b681fda00d700270035c2d4400d703ed0035c235c00d70b6d0035c20fc00d706c70035c00ac00d703d30035c0f5c00d703db0035c0f7c00d703e30035c10cc00d701d10035c040400d700e30035c194c00d701850035c067c00d701990035c2a5400d709470035c241c00d7021f0035c01ac00db09790036c103400db0b6b0382401ae128e006b85a8801ae16da006b8013801ae0d8e006b80e8801ae07da006b846b801ae107e006b8015801ae07a6006b81eb801ae07b6006b81ef801ae07c6006b8219801ae0202006b8071801ae0ca6006b810f801ae07e2006b81bd801ae075a006b84e3801ae06be006b8398801ae019a006b80c2801ae0df2006b80cf801ae031a006b80cc801ae07d6006b8194801ae13e2006b823a801ae0fca006b80d9801ae152a006b8465801ae02ea006b85b5801ae08e2006b8429801ae12ae006b82d4801ae0c5e006b80d7801ae07d2006b80db801ae0966006b8036801ae00d6022781068089e0176022782b78102a02eb002700bac251c02eb08cb00bac2d4402eb03ed00bac235c02eb0b6d00bac20fc02eb06c700bac00ac02eb03d300bac0f5c02eb03db00bac0f7c02eb03e300bac10cc02eb01d100bac040402eb00e300bac194c02eb018500bac0e6c02eb03f100bac0dec02eb07dd00bac0b4c02eb05cb00bac27c402eb007100bac2a5402eb090700bac1c1402eb064d00bac23b402eb01750113c1f640401021f81f88087e06f6021f81d68087e138e021f81af8087e05a6021f81f68087e06ea021f81cd8087e02c6021f84538087e041a021f82548087e101e021f80b681dea02eb03eb00bac0ca402eb08d700bac11d402eb07e500bac2a5402eb094700bac241c02eb08cb00bac23b402eb0015053e4040607e2010181bd80406075a010184e38040606be010181cd804060fba010181b18040602be010181698040607da010181ba80406120e010184188040613e2010180388040608f2010181f580406152a010184a380406011a010182658040608a2010182a08040609b201018080805d6020a01758391805d60e26017583d0805d6019e01758327805d60352017580a1805d6101e017580ba8087e029a021f808a8087e0a9e021f82608087e035e021f810c8087e1076021f810a8087e143e0208810cc251c04330907010cc232c0a1d01d180158074607a601d181eb8074607b601d181ef8074607c601d181f880746004e01d183638074606f601d181f68074606ea01d185a880746075a01d1841f8074616da01d1823c8074605ce01d1818c80746043201d181108074603a2021f810f8089e04de02278113809760a56025d80ca80dba043f0433010fc241c043f0831010fc235c043f09f1010fc025c043f0041010fc0fac043f0b51010fc06cc043f09a1010fc20ec043f0b55010fc08cc043f021f012ec079404bb0a3b032f4089e0432022785a88089e16da022780138089e0d8e022781738089e0632022781f58089e06520227846b8089e13e20227823a8089e0ffa022783f28089e0366022784838089e04ba022780328089e16d2022783768089e07b2022781ee8089e07c2022781f28089e08e2022782d48089e07d2022782ce82672044303f10110c0dec044303ed0110c0dd4044304790110c0d94044307d70110c03ac044301650110c14ac04430345024840746128e01d1801380746107e01d1810c8074609d201d185a88074616da01d183638074605ce01d1818c80746005601d181e98074607ae01d181ed8074607be01d181f180746086601d181d680746120e01d184188074611ae01d184f880746009201d180208074608ea01d181f88074607de01d181f68074607d601d1854a80746134201d1826680746044201d181b380746133601d180c68074604de01d1841d8074604ce01d1813280746048201d181198074603ca01d185038074603a20227811380cbe0a3e09888137c0fc404df00270137c0fb404df0b510137c0d9c04df099b0137c0d1c04df02190137c2db404df06c70137c0b9c04df03190137c0eb404df08d70137c27c404df008b0137c0fac04df03290137c11d404df07e50137c06cc04df025d0137c019404df0b690137c0f6404df03dd0137c0f8404df03e50137c214c04df05050137c18bc04df01b50137c06dc09ad025d810c8097616a2025d85b680976004e025d83638097605ce025d818c809760056025d81e98097607ae025d81ed8097607be025d81f1809760866025d82e580976152a025d84d080976046a025d85948079a044306f90110c0fc40443039d0110c0e6c0443084b0110c0ef40e9d) (ReplayFast.packedGroup 3 0x9470003c241c000f04e10003c1374000f030f0003c058c000f08550003c0194000f05050003c18bc000f01b50003c06dc000f020d0003c203c000f016d0003c220c000f04c30003c1ba4000f01a90003c0e2c000f03890003c05e4000f01750003c0e34000f010d0003c044c000f04df0003c0424000f04f30003c114c000f045b0003c14cc000f036b0003c0624000f03410003c0d44000f04d70003c23ec000f0a7d0003c140c000f048d0003c1494000f06b90003c0f74000f013d0003c0f84000f08890003c15ec000f00070113c150c13050175823c805d607e2017581f6805d60dce01758066805d6017601758084805d60a66017581a8812ca02c703d300b1c0f5c02c703db00b1c0f7c02c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb510003c2db4000f00270003c1b1c000f01d10003c0b4c000f002b0003c0f4c000f03f10003c0dec000f03ed0003c0dd4000f03ad0003c20fc000f01bf0003c235c000f09f10003c022c000f00710003c012c000f00490003c00fc000f03eb0003c0ca4000f04750003c1f94000f04790003c0fbc000f01b30003c0e74000f039b0003c2a54000f) (ReplayFast.packedGroup 0 0x3c01ac000f))))
def a4 : List (Nat × Nat) := [(3,0xe203f81800ae0400184082011), (53,0x7101fc0c00548200082011), (54,0x7101fa0f9072835019a0be0548274120089), (128,0x1bb43880fe07e83e41ca0e006a030015c0a904e8200082030), (177,0x174438812e07f03c015c0ac05401c00c8030), (186,0x3880f607303781ae0b805702a013e09d), (232,0x7101fc0c004e0200082011), (268,0xb003e419808003081780b0041), (271,0x7101fa0f9072835019a0a904f8274120089), (272,0x1c407e83e41ca0d405782b4138098)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d1823880746169a01d185a480746087a01d180dc80746035e01d1812980746097e01d1839280746037a01d184b88074610b201d1843a8192a00d703f10035c0dec00d70b510035c0ebc00d709c70035c001c00d700270035c019400d703ed0035c0dc400d703630035c235c00d709f10035c010400d703eb0035c0ca400d709f30035c11d400d707e50035c2a5400d709a10035c251c00d709070035c132c00d7006b00e8c05b403a304d900e8c061403a3034300e8c1c4c03a3069100e8c29f403a3064f00e8c077c03a3001500f1405b61342016d8483805b6036a016d80b0805b60eb201e08035c0fc400d7037b0035c2d4400d703af0035c271c00d701730035c0fb400d703710035c0d8c00d706e50035c235c00d709f10035c012c00d704750035c11e400d703ef0035c268400d7035d0035c198400d705370035c1c8c00d706ef0035c00ac00d7006b00b6c065c02db015900b6c058402db00a5026c4056608da0159832580566047e0159812280566003606aa8035c268400d7046d0035c0fb400d703710035c2d4400d703630035c235c00d709f10035c00fc00d7039d0035c241c00d704990035c25bc00d701850035c192c00d702450035c006c0c51002b8409800ae0d8205dc8013c2684004f06c90013c0f4c004f03d70013c0f6c004f03df0013c0f8c004f04330013c2d44004f03630013c235c004f09f10013c012c004f00490013c0104004f003f0013c27cc004f03f10013c0fbc004f03ed0013c0e74004f0a950013c241c004f060f0013c1da4004f098d0013c090c004f03e50013c2a2c004f0a630013c0f84004f01e70013c092c004f03dd0013c038c004f03d90013c25bc004f03d50013c095c004f0a4f0013c1a24004f06450013c1b74004f0a3f01314001e11ae000784f88001e0116000780248001e008e000781f78001e07d6000785a88001e03660007854a8001e120e000780138001e107e000784188001e0d8e000780158001e07a6000781eb8001e07b6000781ef8001e07c6000782198001e03a2000780358001e000e0159841d8056612f201598206805660eca015981f2805660e0a0159840c8056607c2015982f48056607ba015981ec80566081e0159803780566154e015981fe805660bae015982228056600ee07168037c103c00df0a950037c0f4c00df03d70037c0f6c00df03df0037c0f8c00df04330037c103400df07050037c104400df071b0037c182400df061d038b4001e16a2000780138001e03a20007806d8001e07e2000783638001e06f6000781f68001e06ea000781d68001e16da0007823c8001e000e006f837c801be00de015981b28056601d6015980b28056609220159810680566014e01598407805660e46015980b68056601ce0159805e8042201b703f1006dc0fb401b70367006dc0d7c1335006f85a8801be0366006f81f5801be07de006f846b801be13e2006f8023801be0092006f8015801be00d6006f80378036e004e00db81d68036e000e00db80cf8036e00ca00db809e8036e02f200db81f48036e152a00db84a38036e099a00db841f8036e16da00db83638036e03a200db81698036e01b60159826f805660df2015981f88056606f60159804b8056601160159801f8056606520159823a805660fca015981f680566120e015980ac807b603da01fd80cb807f601ce01fd8082807f60e4601fd8400807f60ea601fd80e0807f6088601fd8113807f603fa025d847381d52044f070b0113c175c0f1101ed85a8807b6036601ed81f5807b607de01ed846b807b613e201ed8023807b6009201ed8015807b600d601ed8037807b6004e01ed81d6807b6000e01ed80cf807b600ca01ed809e807b602f201ed81f4807b6152a01ed84a3807b6099a01ed85b6807b60d8e01ed80e8807b601b601ed837c807b605a601ed804b807b6011601ed8020807b6065201ed823a807b60ffa01ed83f2807b6120e01ed8113807b6168a01ed812e807b60c0a01ed8429807b6133a01ed842d807b60a0a01ed82ce807b60dda01ed801a807b6063e01ed8309807b204bb03d3012ec0f5c04bb03db012ec0f7c04bb093d012ec101c04bb019b022c4089e16a2022780d98089e07d6022781f78089e11ae022784f88089e008e022780248089e0056022780358089e00de022780138089e075a022780038089e033e022780328089e027a022780bc8089e07d20227854a8089e128e022782668089e0df2022781e98089e07ae022781ed8089e07be022781f18089e0fca022782388089e16120227849e8089e080e022780cd8116202b3037b00acc0564044f07510113c0444044f01130113c116c044f01890113c02a4044f05030113c1c8c044f018b0113c039c0961017981e9805e607ae017981ed805e607be017981f1805e60866017982d4805e60f3a01798238805e607ca017981f0805e607ba017981ec805e608220179838d805e60c120179830e811ca027b0a95009ec251c027b04cd009ec27c4027b008b009ec0fac027b0329009ec11d4027b07fd009ec1f94027b01b3009ec241c027b0565009ec222c027b03dd009ec0f84027b03e5009ec11c4027b0853009ec29e4027b05a9009ec1414027b062f009ec2954027b057d009ec0fa4027b01b5009ec06dc027b0579009ec045c027b099d009ec135c027b059d009ec06540dd9006f85a8801be16da006f8013801be0d8e006f80e8801be00d6006f8003801be01b6006f8169801be0056006f81e9801be07ae006f81ed801be07be006f81f1801be0866006f82e5801be11ae006f84f8801be012e006f8022801be07d6006f8194801be0ffa006f83f2801be152a006f8483801be0c1e006f8382801be0c9a006f81f2801be07c2006f81ee801be07b2006f81ea801be081e006f8594801be03de006f839d801be0f26006f82ad801be00de013d8520804f60aae013d81908168a01b703ed006dc0dd401b703ad006dc0e7401b7039b006dc2a5401b700db009ec0c44027b035f009ec1d3c027b03bd0086c2044168d) (ReplayFast.packedGroup 4 0x2784d08009e0d92002781e98009e07ae002781ed8009e07be002781f18009e07da0027823a8009e145e002785a88009e06c6002780038009e11ae002784f88009e0092002780208009e07d6002781948009e13e6002781f78009e073a002784838009e004e006b8491801ae00d6016d84b9805b607ca016d81f0805b607f2016d81ee805b607b2016d81ea805b60822016d8454805b61532016d856e805b61516016d8209805b60c86016d8071825ba00d709070035c0fb400d704750035c28bc00d703eb0035c0ca400d708d70035c268400d706c90035c0f4c00d703d70035c0f6c00d703df0035c0f8c00d709f10035c001c00d700270035c248c00d700650035c0dc400d70b510035c0d8c00d706e50035c022c00d700710035c013c00d700410035c27cc00d703f10035c0ebc00d7037b0035c05cc00d7006b00b6c038c02db01d100b6c2dc402db016d00f6c2d3403db04db00f6c06e403db018500f6c1f2c03db069100f6c14d403db01e100f6c03bc0e5901d181f68074601c601d181f88074606f601d181d780746138e01d180b980746120e01d181f580746065201d184d0807460d9201d181e98074607ae01d181ed8074607be01d181f18074613e201d184918074608da01d181b1807460dca01d180458074600e201d180278074608ea01d1823c80746036601d181ce8074606ba01d183308074612de01d181fc8074604b201d181f2807461032))
def a5 : List (Nat × Nat) := [(3,0x3880fe0600200082011), (19,0x3880f806002b015209c0400184082011), (21,0xff06a02ec16e09f04c823810c084), (55,0x5fa2e884b02500e005602a00c806002080ec06e030), (109,0xe203f81f20e5060027410a011), (134,0x7101fa0d4067827c13a084), (158,0x2e887101fc0f407283001580a804001c40c205002080c005c028), (172,0x12e06402b815809e04e012007c03b0180098038011), (188,0x76a2e884b02500ac05401c40c804101d80dc060029)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1398483804e6099601398228804e60a6e0139826c804e6020a013980c2804e6013e01398314804e614fa01398391804e60316013980c4804e6019e01398278804e6035a013984ae804e6035e01398250804e61456013980bb804e6022201398277804e6096a013980938133a023703f1008dc009c02370379008dc0fb402370371008dc2d4402370363008dc001c023708d7008dc27c402370095008dc0104023703eb008dc0ca4023709f3008dc0fbc02370a95008dc241c0237011b009cc067c027300e3009cc07f40273013900e8c01ac03a303e300e8c0f7c03a303db00e8c0f5c03a309f900e8c0f4c03a306d100e8c0744040309c70100c06ec040303a10100c136c040301850100c1a44040306130100c122c040303f30100c0c2c040307a90100c19a40b1501d181f18074607da01d180718074616a201d181b1807460dca01d1846b8074613e201d180208074607d601d181948074613e601d181f880746073a01d1854a80746120e01d180c68074606be01d1822e807460ad601d1850d80746030a01d18396807460d2201d18077807460ede01d184b182c0a0273011b009cc07f4027303ed009cc038c0273019f009cc0fc402730027009cc0de402730b51009cc0d8c02730199009cc001c027308d7009cc27c402730041009cc0fac02730329009cc11d4027307e5009cc0e7402730a95009cc241c027303af009cc2294027309c7009cc23b40273018d009cc01740273013900e8c0f8c03a303df00e8c0f6c03a303d700e8c1f8c03a303d300e8c005403a306d100e8c29f403a3045d00e8c061403a30a1b02b5404e6004e013981f8804e606f2013985a8804e6075e013984e3804e606c2013981af804e6023601398003804e602e6013983a9804e6152a01398483804e6114a01398476804e603fa013981f6804e601c601398382804e606e2013981b1804e603620139846b804e613e201398020804e613e60139823a804e60fca013981ce804e6128e013983d3804e607e601398541804e603a2013980c2804e614360139826d804e6092a013980da804e6073e013983ac804e6041a01398109804e608520139840a804e602d201398392804e203fb03ed00fec038c03fb002700fec0dc403fb0b5100fec0d8c03fb000700fec1b9403fb08d700fec27c403fb009500fec27cc03fb047500fec0fc403fb039d00fec2a5403fb084700fec271403fb096f00fec0e8403fb03af00fec1c0c03fb04db00fec01ac03fb018500fec026403fb03e300fec1c8c03fb056b00fec03bc03fb006100fec258c03fb07d1052b4046e004e011b81f68046e06e2011b846b8046e13e2011b804a8046e0096011b80248046e007e011b84f98046e0fca011b81f78046e16a2011b854a8046e128e011b84838046e0996011b808d807f603fa020180358080607c6020181ef8080607b6020181eb808060ada020182f98080607a6020182ba808060dfe020182a3808060da2020184e0808060ede09be80fec2a5403fb094700fec132c03fb011b00fec0fc403fb002700fec0de403fb019900fec001c03fb08d700fec27c403fb004b00fec012403fb003f00fec2d4403fb090700fec0ebc03fb08a500fec271c03fb08ed00fec0d7c03fb005d00fec07f4040303f30100c0b740403076f0100c0bc40403096704d3407f6152a01fd84a3807f6099601fd8307807f607ca01fd81f0807f607ba01fd81ec807f607aa01fd81f6807f606e201fd85a8807f606c601fd846b807f613e201fd8020807f613e601fd8483807f603a201fd80c2807f611e601fd826c807f601ca01fd80da807f602c201fd8391807f60eb201fd8107807f6030e01fd839d8171203a3005d00e8c235c03a309f100e8c010403a303eb00e8c0ca403a309f300e8c11d403a307e500e8c2a5403a3090700e8c1a4403a30a7d00e8c00540401011b80138046e07da011b81b88046e16a2011b81b18046e11ae011b84f88046e012a011b84f98046e08ea011b854a8046e0322011b84e28046e0742011b81d78046e09b2011b80c28046e014a011b80358046e07c6011b81ef8046e0ad6011b81ed8046e00c2011b81eb8046e0ada011b852b8046e07a6011b800d82aaa00d707050035c1e9c00d7098d0035c0fcc00d70a6701f34009e16a2002781b18009e0332002780d88009e000e002783728009e07d6002781948009e11ae002784f88009e08ea002781f88009e07de002781f68009e073a0027854a8009e1342002784838009e0d92002785178009e07a6002781eb8009e07b6002781ef8009e07c600278013801ae033a006b83ef801ae00d6011b80328046e1246011b808d8074612e601d182728074607ca01d181f08074607f201d181ee8074607b201d184b48074607aa01d1855c807460c8601d1846f8074612de01d180528074601ca01d180828074603da01d1832280746102601d180e8807f6094201fd81ad807f602ee094080f6c235c03db09f100f6c011403db047500f6c241c03db086b00f6c2a64153901d1846f8074607e201d181f680746073a01d181cd80746102601d183608074611c201d184c2813ba023703f1008dc0ddc023707df008dc06c4023701b3008dc0e74023703af008dc0594023709c7008dc1efc02370387008dc05b402370975008dc10d40237011b0295405b61342016d8364805b607a6016d81eb805b607b6016d84f8805b60116016d8038805b6009e016d823a805b6120e016d81fc805b604b2016d8122805b607ca016d840c805b608e2016d822582d3200d703f10035c0ddc00d709a10035c1b2400d703d30035c0f5c00d703db0035c0f7c00d703e30035c10cc00d7046d0035c263c00d703ed0035c11d400d70a2f0035c066400d701b10035c235c00d709f10035c025400d700710035c27cc00d70b510035c0e7400d70a950035c241c00d707050035c1da400d7098d0035c284c00d70a670035c26c400d7063d0035c079c00d703af0035c059400d709750035c1efc00d702570035c06b400d700610035c23ac0a19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1398228804e6093201398233804e602c201398106804e6095201398407804e602de07fe8060c0194018303f10060c0de4018303ed0060c0dc401830b510060c0d8c018301b10060c1b94018308d70060c27c4018300710060c00fc018303eb0060c0ca4018304750060c1f94018303ef0060c2a54018309070060c0d64018309c50060c0e84018303af0060c0ec4018304e50060c04e4018300e30060c1c0c018304db0060c0614018300990060c18a401830a7d0060c1c8c0183018b0060c0624018307530060c03bc018305b50060c14d4018300c100bfc05fc0ed9013981ac804e600ca013981bc804e606e2013985a8804e606c6013980d8804e60652013981ce804e607360139854a804e6128e) (ReplayFast.packedGroup 2 0x11306d10044c0f4c011303d70044c0f6c011303df0044c1834011307150044c022402ff091d00bfc1e2402ff001501fe404e6152a013984a3804e60996013981f8804e606f2013981d7804e6138e013981b0804e606be013981f6804e606e2013981b1804e60dca))))
def a6 : List (Nat × Nat) := [(19,0x1c407c030015209c0400184082011), (53,0x6af0e205f02f00fc07c03c00e0061), (68,0xbc04b81980b7056026010007903881900c205a02b00f807603801b80c005e02a013006002200d), (96,0xe203fc1f00c005602a413a0990388184082011), (141,0x3880f806002b01520800380184082011), (156,0x1c407f83f41ca0c005702b01520a604e8260082030), (182,0xe203fc1fa0f807a032015c09c04001c40c80610280120082030), (246,0xba41c404e02000c205002080bc03e011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af0060c2274018308e10060c06e411b5008981f880226004e008981bc8022607da008981b88022616a2008981b180226036200898003802260dca008981f58022606520089846b8022608ea008983f28022608f2008981f780226152a008984a38022602360089803280226018200898044803ce09ca00f380bf803ce0fa600f38071803ce025e00f381b6803ce074200f381d8803ce09b600f380c2803ce14fa00f380c4803ce01e601318407804c602de013183b6804c60176013181c8804c60f9e0131808981282025f03ed0097c038c025f00650097c0fc4025f03790097c0dc4025f0b510097c0d8c025f01b10097c001c025f06e50097c235c025f09f10097c022c025f003f0097c11d4025f039d0097c2a54025f09470097c241c025f09c70097c0d7c025f03610097c04bc026301850098c286c026304db0098c06d40263039f0098c0e8c026305050098c06e402630a2b0098c06bc026308150098c206c02630a510098c139c026301d10098c06b4026301890098c140c0263018b0098c14d4026300ef0098c1234026304d10098c0e5c0859012f81f8804be06f2012f85a8804be138e012f81b0804be06be012f83e9804be00ca012f81b1804be0362012f8003804be0dca012f846b804be13e2012f8045804be007e012f81f5804be0652012f823a804be0fca012f823c804be07de012f81f6804be073a012f84a3804be120e012f8314804be14fa012f80c5804be0312012f8079804be101e012f80b7804be0eda012f805d804be0722012f805e804be09be012f8250804be1456012f8391804be0222012f8089804be0372012f80b4804be099e012f822d804be0a0a012f8215804be025e013180988083e036a04d68079c0de401e701770079c034401e701150079c074401e700f30251405fe0362017f854a805fe0112017f8272805fe000e017f8013805fe0236017f8060805fe00ca017f81f8805fe06f2017f81f6805fe06e2017f85a8805fe06c6017f8372805fe11ae017f84f8805fe007e017f81f5805fe0652017f823a805fe0fca017f81f7805fe128e017f8483805fe0996017f80bf8083e0206020f80828083e0416020f80898083e041e021384e38084e0742021381d88084e09b2021380c28084e0c520213853e8084e0316021380c480802041f03f10107c0fbc041f0a950107c2d44041f00070107c1b94041f01b10107c0224041f04e50107c0fac041f03ed0107c009c041f011b0107c0304041f017f0107c0414041f020b0107c044c041f00650107c235c041f09f10107c065c041f09590107c040c041f00e50107c251c041f04cb0107c0de4041f03710107c0d8c041f008b0107c01c4041f03290107c27cc041f04750107c241c041f035f0107c0d84041f07230107c07f4041f01850107c1364041f01b50107c0584041f05050107c06e4041f0a2b0107c06bc041f08150107c0744041f0a510107c1634041f00a90107c10cc041f08790107c172c041f090d0107c248c041f07fb0107c21f407e901fd8032807f6000e01fd8372807f611ae01fd84f8807f6007e01fd81f5807f6065201fd823a807f60fca01fd81f8807f607de01fd81f6807f616a201fd8483807f60c5201fd853e807f6031601fd80c4807f20417039d0105c0e6c041704bb0105c12840417013f02774080607e2020181bc8080608ea020184a3808060f9e020180e881bca03fb037900fec06c403fb039d00fec0e6c03fb0a9500fec251c03fb035f00fec0d8403fb072300fec033c03fb01d100fec128403fb0a2b00fec1ee403fb017700fec044403fb04ef00fec137c03fb04cf00fec116c03fb0127025a40746036201d184a380746035e01d184098074614a201d1826f80746035a045a80bfc2a5402ff094700bfc132c02ff006500bfc0fc402ff037900bfc0fb402ff037100bfc2d4402ff036300bfc06c402ff000700bfc1b9402ff08d700bfc27c402ff008b00bfc0fac02ff032900bfc11d402ff07e500bfc114402ff049900bfc06d402ff03a100bfc058402ff018500bfc141402ff09c700bfc29f402ff01b900bfc0d7c02ff036100bfc062402ff0a2b00bfc12a402ff01af00bfc204c02ff07ff00bfc294402ff04df00bfc05bc02ff01ad041940226000e00898013802260236008980608022607e2008981bc8022607da008981b88022616a2008981b1802260362008983728022611ae008984f88022601160089803880226128e008981d780226114a008980b980226138e008981af8022606c200898044805fe01c6017f83a9805fe0e46017f8246805fe02fa017f826d805fe073e017f80bf80746041a01d180b78203a02fb03f100bec05cc02fb037900bec0fb402fb037100bec1b9402fb07cb00bec0d2402fb076d00bec05bc02fb080f00bec034402fb078100bec053402fb017d00e8c116c03a307b9026f40226004e008981f88022606f2008985a880226075e008984e38022606be008980038022602e600898452802260236008980608022600ca008981f68022606e2008981b1802260dca0089846b8022613e2008980458022600e2008981f58022606520089823a802260fca0089823c80226152a008984a38022609960089809c80226032e0089807280226020a0089839180226019e0089808a802260336008980bf8022609b2008980c28022614fa008980448074607c601d182bb8074607be01d1800a8074607b601d181eb815d202ff017300bfc2d4402ff03af00bfc019402ff01b500bfc0e7c02ff050500bfc1efc02ff01b900bfc06b402ff04bf00bfc06bc12b90089821980226120e0089846b8022613e2008980388022600ca0089823a80226009e0089854b8022612b2008980258022600920089802080226007e008981f5802260652008984f9802260fca008985a88022603660089853e802260112017f81f9805fe0b52017f83ce805fe0aba017f8105805fe08f607148044c0fbc011303ed0044c0fac011306910044c11ac0113008900bfc18fc02ff06cf00bfc2c6403f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7df008dc030402370a95008dc27cc023708d7008dc27c402370095008dc035c0237006b008dc0f8c023703df008dc0f6c023703d7008dc0f4c023706d1008dc15b4023701b1008dc1394023706e5008dc0104023703eb008dc0ca402370475008dc0fc4023703ed008dc0e740237039b008dc241c0237018d008dc0d7c02370361008dc11740237056b008dc0164023700f3008dc061402370003008dc286c023709a3008dc040c023706cb008dc2104023709c9008dc13bc145500f381f1803ce07be00f381ed803ce07ae00f381e9803ce000e00f3846b803ce13e200f38020803ce07d600f38194803ce13e600f3823a803ce152a00f38483803ce14ae00f38348803ce003e00f383b7803ce136a0570802cc0fb400b30371002cc2d4400b30a95002cc241c00b301a3002cc016401e7005d0079c15c401e708ed0079c02bc01e701170079c059c01e7072b0079c049c09a900d781f88035e06f200d783728035e08f200d781f68035e075e00d780b98035e02ca00d784e38035e097a00d781068035e06be00d781b08035e01ae00f38407803ce022a00f380b7803ce01da00f38391803ce017a07f68060c06c4018308d70060c27c4018300950060c012c018309f30060c0fb4018303eb0060c2d440183039d0060c0e6c01830a950060c0644018309c50060c0ebc018304e50060c01ac018303e30060c0f7c018303db0060c0f5c0183056d0060c0f4c01830aab0060c006c0183078d0060c26cc0183) (ReplayFast.packedGroup 0 0x8dc001c02370b51008dc0d8c02370027008dc02240237))))
def a7 : List (Nat × Nat) := [(44,0x6ae0e203241800ad05482741000700308144082011), (68,0x1c407c03001580a90400184082011), (96,0x1c407f83e01800ae056829013a0990380184082011), (107,0x7101fe0fd07282b415209d), (121,0xd5c1c407c030013a08003801840a00410178064022008), (141,0x3880f806002a412a0800380184082011), (190,0xe203fc1fa0f407003501800af054829013a0980480230112087), (232,0x3fc1be0d406002f013a09a04c0230100061028010407c030), (254,0x1c408003f01ec0c0057027413009604a82181000710308104022008), (256,0xe203fc1a80c004e826813009604a02381180800308140082030), (261,0x8003fc1f40f6078039417c0ae)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x413008dc0f540237040f008dc25ec02370a9b008dc16ac1531009b81f68026e06e6009b846f8026e07e2009b81bb8026e06ca009b823c8026e0366009b81cd8026e128e009b81d78026e02ca009b80b68026e1072009b830a8026e0f7e009b84598026e0e46009b82308026e0292009b804d8046e022e011b80998046e0f8e011b84078046e024204c88078c0fc401e303770078c2d4401e303650078c268401e306c90078c0f4c01e303d70078c0f6c01e303df0078c0f8c01e303ed0078c11d401e30a2f0078c235c01e309f10078c025401e300410078c27cc01e303ef0078c2a5401e309070078c183c01e307690078c08d401e3006b0078c0f9401e309a90078c292c01e303af0078c05cc01e301650078c0fe401e3024b0078c1c3c01e307bf0078c03ac01e303950078c124401e303550078c14b401e30a450078c079c01e300090348401661342005983648016607a6005981eb8016607b6005981ef8016607c6005981f68016608ea0059851780166004e005980d880166000e0059846b8016613e2005980458016600920059802080166007e005981f5801660652005984f98016607e2005981f78016616a2005980d980166152a005984a380166120e005982668016600b200f18032803c6124600f18590803c601e2011b82078046e0b02011b82b28046e046e011b80e58046e045a011b80448046e07b2011b83618046e1032011b854c8046e07ba011b858c8046e07c2011b81178046e07ca011b82388046e14ca011b84b98046e087a011b80dc8046e06f6011b80b98046e0462011b83a88046e0fd2011b80a98046e0292011b80508046e125a04688050c0d6c014300a104a0403c600ca00f184d0803c60d9200f181e9803c607ae00f181ed803c607be00f181f1803c611ae00f184f8803c6011600f18024803c6008e00f181f5803c6065200f184f9803c608ea00f183f2803c607de00f181f6803c616a200f180d9803c6120e00f183ae803c611c600f1803c803c60f0a00f18347803c6000200f18002803c60a7a00f1819b803c612a600f1850381cf2011309a10044c1b24011308d70044c27c4011305810044c1594011301cb0044c08ac01130a99055a40166000e005983728016611ae005984f880166009200598023801660082005981f5801660652005984f98016607e2005981f78016607da0059854a801661342005984a3801660ed20059811a80166048600598545801661352005983bc80166140e005980f38016604ae005981258016614f6005984e58098a004f01b10013c001c004f06e50013c11e4004f03f10013c0fbc004f03ed0013c0fac004f0b510013c2a54004f03630013c0dc4004f0027002cc0de400b30089002cc1f7c00b300d7002cc139400b300590078c019401e300990078c03c4023708dd008dc271c023703a1008dc0e9c0237011b0097c0614025f04db0097c0394025f01050097c082c025f01110097c1244025f00ad0097c029c0e45011b80328046e07e2011b81bc8046e000e011b83728046e11ae011b84f88046e007e011b81f58046e0652011b823a8046e0fca011b81f78046e07da011b85a88046e152a011b84838046e0c52011b853e8046e0316011b80c48046e0922011b80878046e0222011b81008046e020e020a8078c001c01e300650078c026401e303f10078c0de401e30b510078c0d8c01e303eb0078c0ca401e308d70078c11d401e307e50078c0fb401e3035f0078c0d8401e3011b0078c061401e300f10097c0394025f07230097c033c025f00a70097c03b4025f01d10097c1244025f0a2b0097c06dc025f01b90317403c607e200f181bc803c607da00f181b8803c60dca00f184f8803c6011600f1823a803c608f200f1826d803c6093200f180da803c60a0a00f180dc803c6145600f1840d803c603a200f18078804be014e012f808a804be0e46012f80c0804be0e9a012f81c881fda02370007008dc019402370099008dc2d44023700d7008dc1f7c023708d7008dc27c40237003f008dc0fac02370329008dc11d4023707e5008dc0fb402370907008dc18a402370a7d008dc062c02370189008dc046c025f00e50097c040c025f010500fe4046e06c2011b81af8046e01ae011b83ef8046e07e2011b81bc8046e07da011b81b88046e06c6011b80d88046e0dca011b84f88046e0116011b823a8046e08f2011b81f78046e07d6011b81ce8046e0736011b854a8046e128e011b808d804be02de012f8083804be101e012f80bb804be01a2012f80e8804be022a012f83dc804be1456012f8076804be09be012f80dc804be09de012f8391804be0f8a012f822d804be0a0a012f8294804be0726012f80da804be09b6012f854a804be128e012f8396804be069a012f824a804ea02370379008dc2a5402370947008dc082c02370109008dc05dc02370111008dc044c0237080f008dc14ec023700bb008dc12d4023704df022d402660fbe009981f88026606f2009981f68026606e2009985a88026606c6009983728026607d6009981948026611ae0099823a802660fca009981f780266152a009984e2802660742009981d38026600c2009982488026603120099805680266014e0099853e802660e46009980c28026601ca04da8030c0e8400c303710030c0d8c00c300ed0030c044400c3020b0030c041400c307030030c136c00c3009903914016603620059854a8016616a20059800380166004e005980448016601ae00598272801660fbe005981f88016606f2005981f68016606e2005981b18016611ae005984f880166012a005980258016613e60059823a8016608f2005981f580166120e005980608016600d6005981f18016607be005981ed8016607ae005982b68016607a6005983688016602360059846e80166138e005981d08016600b20061807980186030a006180018018609b6006184d180186032e00618081801860d960061842080186019a00618379801861456006180c58018603720510802cc0f8c00b30061002cc01640ad5) (ReplayFast.packedGroup 3 0x3e10097c0f74025f09690097c1d74025f00790097c2c9c025f07850097c1a3c025f053d0097c0cdc087d011b81f88046e01d6011b846f8046e06ee011b81b28046e07da011b81ce8046e075e011b80b98046e02ca011b83878046e0f7e011b82488046e072a011b80c48046e06aa011b825b8046e0a06011b82968046e12ca011b80c5825c201370907004dc0fb401370475004dc28bc013703eb004dc0ca4013708d7004dc2684013706c9004dc0f4c013703d7004dc0f6c013703df004dc0f8c013709f1004dc001c01370027004dc0164013700f1004dc248c01370065004dc0fbc01370b51004dc2a5401370947004dc13740137009b008dc25cc023703e5008dc0f84023703dd008dc0f640237))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3df004dc0f8c013708d7004dc27c401370007004dc009c01370059004dc03c401370065004dc2c840137019d004dc0fb401370475004dc28bc013701b1004dc07140137008b004dc011c0137003f004dc0fac01370329004dc27cc013707e5004dc0fbc01370b51004dc06cc01370907004dc026c025f019f0097c046c025f09730097c0f94025f) (ReplayFast.packedGroup 0 0x4dc2684013706c9004dc0f4c013703d7004dc0f6c0137))))
def a8 : List (Nat × Nat) := [(19,0xe203e01800a90400184082011), (44,0x1c407c030015809c0400184082011), (48,0x4001fe0f5078039417c0bb05b82b815a0ab0548264076037), (68,0x71015c0ac05402701000610280104050011), (76,0x7102000ff06002b415209d04c8140082011), (77,0x1c407c03001380990400184082011), (80,0x1b40d406482dc132085), (120,0x7101fe0f805682a01380800380184082011), (141,0x38811007f83f41ca0e005782b413809902800c0040011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3eb0096c0ca4025b00650096c1ff4025b06ed0096c2d44025b03ab0096c2c84025b01b10096c2a54025b04e50096c0d64025b03730096c211c025b09f30096c04ec025b020b0096c06f4025b01070096c04b402ab018500aac12ac02ab01a900aac051402ab050d00aac143c02ab093b00aac0cc402ab05a900aac225c02ab055700aac09e402ab091f013a404b60702012d81f6804b606e6012d81f8804b606f2012d823c804b616a2012d81ac804b60f46012d8423804b600ca012d846b804b613e2012d8024804b6007e012d81f5804b60652012d823a804b60fca012d81ce804b6120e012d8314804b614fa012d80c4804b60026012d80b6804b602aa012d843d804b6098e012d8269804b6025a042c80b6c0a7402db001b013b4004e0b02001385118004e0026016d8145805b603aa0998809dc026c027703ed009dc0fc402770479009dc235c027709f1009dc01c402770007009dc1b9402770027009dc01640277012f009dc054c027707e5009dc241c027703eb009dc0ca402770065009dc1ff4027706ed009dc211c027703ef009dc070402770113009dc008c0275015383f28054e120e015381f58054e0652015380328054e0ffa0153846b8054e13e2015383768054e012a015380458054e0096015380248054e008e015384f98054e07de015383048054e0292015380a9805b60c3a016d83be805b610ba03b680a9c0b1c02a702c900a9c0b2c02a7081900a9c1e1402a7060105304052607d6014983bb8052610ba06728011c1f94004709070011c0fac004703290011c0194004707fd0011c235c004709f10011c1bb4004700950011c27cc0047002300a4c0a8c029302a100a4c0a940293028b00a4c206402930a6d05304008e0ae6002381eb8008e07b6002381ef8008e00ca002381f88008e06f20023846b8008e13e20023804a8008e00960023801f8008e07de002381f58008e16a2002380d98008e152a002384838008e0292002380c48008e0046015384f48054e14de015381fe8054e0cc60153835380a6a029308d700a4c27c40293003f00a4c0fac0293032900a4c0fbc0293090700a4c140c02930a3500a4c006c04e1013b81f8804ee07de013b8089804ee0382013b8219804ee061a013b81f6804ee08f2013b846b804ee13e2013b8038804ee000e013b8372804ee004e013b802c804ee0136013b8097804ee06b2013b8423804ee00ca013b81bc804ee0362013b804a804ee0116013b8027804ee0096013b81f5804ee0652013b823a804ee0fca013b85a8804ee0366013b8483804ee14fa013b80c4804ee09e2013b80d6804ee12ba013b849b804ee0a42013b82d4804ee0f3a013b82aa804ee112e013b8402804ee0d96013b84b5804ee08e6013b82b2804ee0eea02728097c0d64025f03730097c0194025f03790097c2d44025f09070097c0ebc025f06f50097c1efc025f020d0097c06b4025f01570097c2574025f050d0097c203c025f01af0097c06a4025f00b70097c05bc025f04ed0097c181c0211009b854a8026e128e009b80138026e099a009b846b8026e13e2009b804a8026e13e6009b804d804be025e013b8099804ee0262006a8099c235c026709f10099c0f8c026703df0099c0f6c026703d70099c0f4c026705750099c15cc02670b3d0099c0c7c03e90131854a804c6120e013185a8804c607e20131802c804c6000e01318452804c611da013180b9804c60e0a01318307804c6004e013180d8804c60dca0131846b804c613e201318023804c60082013184f9804c608ea013183f2804c607da013181f5804c60366013183d3804c607e6013184e1804c61506013181eb804c607b6013181ef804c613ba01318203804c616be013180b4804c602b601318059804c6019a0131828d804c6020e04be8097c026c025f00270097c235c025f09f10097c0254025f00470097c27cc025f03eb0097c2a54025f09470097c04bc0263006b0098c0f8c026303df0098c0f6c026303d70098c15b4026305750098c15cc026308c5032a404be0136012f854a804be0c1e012f81f2804be07c2012f81ee804be00b2012f8013804be000e012f8372804be11ae012f84f8804be0092012f8023804be0082012f81f5804be0652012f81f8804be16a2012f8483804be114a012f80b9804be1272012f84a1804be11da012f8487804be0da2012f802e804be15620944804dc2a5401370947004dc009c013704cd004dc016401370007004dc235c013709f1004dc0254013709f3004dc2d440137009b0097c03c4025f006b0097c0f8c025f03df0097c0f6c025f03d70097c0f4c025f05750097c15cc025f031f0097c07d4025f076f0097c2c7c025f0169058e403c606b200f181f6803c606e600f181f8803c606f200f18372803c608f200f181d7803c602e600f1837a803c6138a00f183a9803c60f7e00f18106803c606ce00f18391803c602ae00f18407803c601ce00f1805a803c602de0108804dc016401370027004dc235c013709f1004dc0254013709f3004dc2a540137009b0078c01ac01e303e30078c0f7c01e303db0078c0f5c01e3056d0078c15d401e3077902b94026e06b2009b81f68026e06e6009b80c88026e152a009b83078026e07ca009b81f08026e07ba009b83828026e07e2009b81bc8026e0362009b80038026e11ae009b84f88026e0092009b81f58026e0652009b823a8026e0ffa009b83f28026e08f2009b85a88026e120e009b81d78026e114a009b837a8026e138a009b849c8026e1286009b84768026e0f7e009b80ca8026e1556009b802e8026e035a009b83768026e112e0a50802cc009c00b30007002cc235c00b309f1002cc022c00b30071002cc013c00b30475002cc0fbc00b303ed002cc0fac00b30b51002cc06cc00b30907002cc28bc00b30059004dc03c401370065004dc026c025f0b690097c0f64025f03dd0097c0f84025f03e50097c11c4025f06050097c25cc025f03af0097c2d34025f0b490097c10f4025f044b0097c06bc025f057b0097c25fc0afd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1381f88004e08f2001380388004e000e001383728004e004e0013802c8004e025e001382728004e06b2001381b98004e06f2001381f58004e0652001384f98004e0ffa001383f28004e16a2001384838004e032a001383768004e02a6001382b98004e07ae001381ed8004e025a0013800980556030a0155809d80556101e015580bb80556041601558083805560956015580d4805560a1a0155828780556035a0155806880556022a015580d7805560a9e04c0809dc0fb402770373009dc27c40277008b009dc01c4027703eb009dc0ca4027703f1009dc0e740277039b009dc2a5402770907009dc02dc0277016f009dc12ac027701a9009dc0e240277050d009dc143c02770a2b009dc0cc4027704ef009dc154c02770589009dc14a40277090d04634004e06b2001381f68004e06e6001384238004e00ca001381f88004e06f2001380038004e0dca0013846b8004e13e2001380388004e00920013801f8004e07d6001381948004e08ea001383f28004e08f2001381f78004e16a2001381cd8004e152a001384838004e0c520013853e8004e031200138009804ee02da013b82f2804ee101e013b805b804ee02de013b8105804ee0212013b8089804ee0a66013b81a5804ee09e2013b84f5804ee035a013b80d481432025b009b0096c0fb4025b03f10096c11e4025b08d70096c27c4025b00710096c001c025b06e50096c009c025b00590096c04bc025b01950096c054c025b07e50096c241c025b) (ReplayFast.packedGroup 0 0x13804d8004e00ca0013846b8004e13e2001385908004e03620013854a8004e07da))))
def a9 : List (Nat × Nat) := [(9,0x35787101f00c005702b014a0990400184082011), (17,0x35787101f80f806a82b81580a804f027413408003d01c40c20410140090022009), (44,0xe203e018009c0400184082011), (77,0x1c407c03001580800380184082011), (120,0x7101fe0fd07282bc13a099), (151,0xb003fc1fa0be05d82dc1640ae05402741320800388184082011), (152,0x35787101fa0f806002bc1300800380184082011), (153,0x35707101600ac0540260082011), (157,0x6af32e87102f010007f83e01ca0d706a02b813209404402000e206102a0140082030), (164,0x1abc38812e09403e00e206601800bc052024), (169,0x6af0e203f01f00ae05602000e206102080a4048011), (182,0x6602b815009e02600a002200f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa95001ac2d44006b0007001ac0164006b0013001ac03c4006b04e5001ac0fb4006b0373001ac0fc4006b0379001ac11e4006b0359001ac1e8c006b009b001ac0194006b0947001ac1334006b06e5001ac235c006b09f1001ac022c006b004f001ac00fc006b03eb001ac0ca4006b0475001ac1f94006b03ef001ac06cc006b039d001ac241c006b0629001ac29f4006b018b001ac0624006b0035001cc04bc007309c5001cc06ec007303a7001cc055400730753001cc00e400ab0193002ac034400ab010f002ac203c00ab04b1002ac119400ab016f002ac039c00ab01b9002ac05a400ab04a1002ac1c8c00ab0505002ac18bc00ab042d002ac06bc00ab081f002ac028400ab080d002ac294400ab00d5002ac1e7c00ab00550033c131c0ced0039801a800e611ae0039823a800e607d600398194800e6013600398032800e60fca0039853e800e6031200398013800e60ae6003981eb800e607b6003981ef800e603620039854a800e616a200398003800e600b200398009800e601e200398272800e6033e003981ac800e6108e003981f8800e606f200398372800e613e200398038800e6009e003983fe800e608f2003981f6800e6120e0039808a800e609e2003980cd800e6035a0039854b800e612ba00398290800e60a1a003980d7800e6145600398250800e60372003980b4800e602de00398317800e6101e003982f2800e602fe00398376800e600ce0039801c80a6202ff059f00bfc2dac13a101558219805560b96015583fd8055600ca015581f88055606f2015583728055611ae015584f880556012a01558038805560fca015581f780556120e015580e0805560222015580898055608ca015582788055602d2015580d680556025a01558286805560a260155803380fd2025f00350097c235c025f04750097c0fac025f03290097c026c025f00650097c1f94025f0a7d0097c0624025f09f10097c00fc025f09070097c18a4025f018b0097c009c025f05730097c0f5c025f03db0097c0f7c025f0b510097c001c025f00590097c004c025f00f10097c067c025f03590097c0fb4025f03730097c211c025f0a950097c251c025f04cd0097c0fc4025f03790097c06c4025f06e50097c01c4025f07fd0097c11e4025f03ef0097c0654025f03670097c1bb4025f07430097c05a4025f012d0097c1d4c025f07230097c039c025f00b50097c0424025f04b10097c05bc025f010f0097c203c025f04f10097c1794025f01ad0097c1484025f05690097c2dac13a1012d81f8804b606f2012d846b804b613e2012d804a804b600e2012d83f2804b607de012d80e0804b60226012d8278804b6035a012d84ae804b6126e012d82d4804b608e2012d82cc8101a006b08d7001ac11d4006b03eb001ac0ca4006b009b001ac0194006b07e5001ac29f4006b0189001ac27c4006b003f001ac241c006b0629001ac062c006b01b1001ac2a54006b0b51001ac001c006b0059001ac004c006b00f1001ac1394006b019f001ac0d64006b03ed001ac0dcc006b0847001ac251c006b0027001ac1334006b03f1001ac0de4006b06e5001ac01c4006b004f001ac0fbc006b039d001ac0694006b03b1001ac2714006b0367001ac1d0c006b0169001ac267c006b00350096c1d4c025b04a10096c1c8c025b01050096c041c025b04b10096c066c025b010f0096c2a5c025b09e90096c13c4025b01ad0096c0e14025b05210096c2204025b059f0096c2dac13a5003581c0800d606f200358088800d6022600358258800d613d200358073800d608560035826781c8a002700270009c235c002709f10009c004c006b03e3001ac0f7c006b03db001ac0f5c006b056d001ac15d4006b077902b94004e03620013854a8004e07da001381f88004e08f20013846b8004e13e2001380388004e000e001383728004e004e0013802c8004e0136001380978004e09ca001384238004e00ca001380458004e0096001384f98004e08ea001381f78004e07d6001385a88004e0366001384838004e0026003584e2800d60376003581d8800d6025a003580a9800d6063e003582ba800d607ae003581ed800d607be0035809d800d6006a015583ab805560a0a0155819b805560372015583d7805561456015581f280556035e0155840a8055607c20155837580556080e015584e88055607ba0932809dc27c40277004b009dc011c02770907009dc238c027703f3009dc221c0591012d85a8804b600b2012d8009804b6138a012d81d8804b60362012d854a804b607da012d81f8804b608f2012d846b804b613e2012d8038804b6000e012d8372804b6004e012d804d804b6025e012d8272804b606b2012d81b9804b600ca012d81bc804b607d6012d8483804b602aa012d80c2804b6025a013b8105804ee02de013b8083804ee101e013b8255804ee01a2013b80d4804ee022a013b8286804ee0a1e013b82a7804ee035a013b80d781302025b01850096c15cc025b03d70096c0f6c025b05810096c0194025b08d70096c27c4025b0b210096c0fb4025b03f10096c11e4025b00710096c1b94025b012f0096c0d64025b08470096c0254025b003f0096c0fac025b03290096c27cc025b07fd0096c1f94025b03ef0096c2d44025b039b0096c241c025b01c10096c05dc025b012d009dc203c02770189009dc04ec02ff050300bfc0cb402ff06ed00bfc17fc02ff031500bfc26640549015585a8805560762015580dd8055607da015581f88055608f20155846b8055613e20155803880556000e0155837280556025e015581ac80556108e0155803280556012a0155801f8055607d6015581948055608ea015583f28055607de015581cd80556152a01558483805560c520155853e80556031201558096805560416015580b780556101e015582f28055602da0155800a805560f1e029a8096c0d64025b03730096c0de4025b01770096c044c025b080f0096c13c4025b00b70096c05bc025b01ad0096c0424025b050d0096c14cc025b034b0096c06a413d5) (ReplayFast.packedGroup 4 0xe6006a003980c2800e6004e003982b9800e607ae003981ed800e607be003985a8800e6000e0039802c800e6002600398078800e606b2003981f6800e606e60039804d800e600ca003981f8800e606f2003980d8800e60dca0039846b800e613e200398038800e613e60039823c800e6152a00398483800e6034a003981d8800e6138a003981b3800e60072005583a9801560e460055807380156016a005584f5801560212005580d480156037a00558287801561276005580d7801560b52005584728015608e2005582cc8015602d20406801cc2d4400730059001cc0ec4007309c5001cc0d9c007301a5001cc00d400730185001cc009c00730573001cc0f5c007303db001cc0f7c00730007001cc004c007300f1001cc0d640073009b001cc0194007306e5001cc235c007309f1001cc00fc007309f3001cc0fc4007303ef001cc241c00730111001cc00e400ab018b002ac1c9400ab0503002ac06240259003981c0800e606fe00398186800e607da003981b9800e6152a003984a3800e6099a003984f8800e6011600398038800e607d600398194800e608ea003983f2800e6120e003983a1800e60962003980dc800e6032e00398081800e60a0a00398317800e612b200398255800e60812003980d4800e6028a00398286800e60a1e003983cf800e60662003983be800e607fe0039848680a32006b0027001ac15cc006b03d7001ac0f6c006b03df001ac06c4006b))
def a10 : List (Nat × Nat) := [(9,0x3880f806002b81580990400184082011), (26,0x35787101f00c0056026410006102080a0022008), (28,0x35787101f00d506002b01320800308104050011), (150,0x3579a1c3880fc07d83e019c09d04a02301000710308150082011), (157,0x35787101f00ae05602000e204101800b0052008), (170,0x1abcd0e1c407f83f01f60f805802bc13a09404702301000740388184082011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9823a803e60fca00f981f6803e6120e00f98314803e614fa00f980c5803e6031200f98096803e60f9e00f9828d803e602b600f9808381292006b0027001ac2a54006b0947001ac1334006b000b001ac04cc006b009b001ac0194006b03f1001ac0164006b0379001ac001c006b06e5001ac235c006b09f1001ac022c006b0071001ac013c006b0475001ac1f94006b0479001ac0fb4006b03eb001ac2d44006b0907001ac0ebc006b08a5001ac05cc006b0013001ac00d401f30039007cc06e401f304bf007cc05bc01f3080f007cc034401f3014d007cc045401f3054f03d9400e6169a003981f2800e607fa003981f0800e61162003981ee80f62006b0b51001ac0fac006b03ed001ac0fc4006b0479001ac1f94006b0475001ac235c006b09f1001ac01c4006b0007001ac1b94006b0059001ac026c006b0065001ac004c006b03af001ac009c006b01b1001ac012c006b03ef001ac241c006b01af001ac2054006b0813001ac1bac006b0b49001ac23fc006b0407001ac2744006b03dd04994004e02e6001381d78004e06f2001381948004e120e001380ab8004e06c2001383df8004e036e001381d48004e0dea001383178004e09ea0013807f8004e0372001380d48004e097e001380d78143a0017009b0005c2a54001709470005c009c001704cd0005c0164001700070005c235c001709f10005c0124001700470005c0fbc001703eb0005c2d44001701b30005c004c001700f10005c002c006b03e3001ac0f7c006b03db001ac0f5c006b03d3001ac15d4006b0573001ac22a4006b0a07001ac0c7c006b061d001ac07d4006b0609001ac252c006b0931001ac2254006b0423001ac0c74006b0a01001ac27ec0511000b80d88002e152a000b85a88002e000e000b802c8002e0026000b80788002e09ca000b81ac8002e108e000b804d8002e00ca000b84a38002e004e000b82668002e0dca000b846b8002e13e2000b80458002e00e2000b81f58002e0652000b823a8002e0fca000b81f88002e07da000b80d98002e120e000b801a8002e01f2000b8005800e601aa0039801c80516030a0145805b805160372014582828051600ee00c2805bc0dcc016f0a2b005bc12ec016f01af005bc041c016f050f005bc06a4095500398219800e60b96003983fd800e613e20039804a800e6009200398023800e608ea003983f2800e607de003981f5800e6120e00398471800e607e6003981fa800e602f2003984b5800e60d16003984dc80b5200170b510005c235c001700070005c06c4001700590005c2a54001709470005c009c001704cd0005c026c001700650005c004c001700350005c03e4001703590005c0fb4001703730005c27cc001703f10005c05dc0017080f0005c02dc001700390005c0c7c001701450005c06140017000b00aac250402ab04ab00aac0b3402ab01a9050c40516006a0145801c80516063e014582ba8051607ae014581ed8051607be014581938051616a2014580038051600b2014580098051601e2014581ac8051601360145803280516152a014584a380516004e014582668051611ae014584f880516007e014581f58051606520145823a805160fca01458483805160c520145853e805160316014580c480552007303ed001cc001c007306e5001cc0dcc00730479001cc2d44007308d7001cc06c400730059001cc2a5400730947001cc009c007304cd001cc026c00730065001cc004c00730035001cc03e4007303f1001cc05dc0073080f001cc05bc007300b7001cc042400730197001cc0fbc00730111001cc0d64007309f1001cc012400730047001cc00fc007303eb001cc0ca400730475001cc1f9400730907001cc18240073067d001cc00e4028b069b00a2c0614028b007900a2c2174028b094100a2c1874059900f9854a803e601e200f98272803e6108e00f98372803e613e200f98023803e607d600f98194803e608ea00f983f2803e607e200f981f7803e607da00f981d8803e6138a00f980ca803e606ce00f98304803e600aa00f984cf803e6018600f980dc803e60d5e00f980888019a018704330061c172c018707fb0061c1a3c0187062f0061c0fcc018705db01fa4019e094a00678082812ba00ab016903f4400e60c5200398285800e60316003980cb812c2006b0433001ac172c006b07fb001ac06c4006b0a95001ac2d44006b0007001ac0164006b0013001ac03c4006b04e5001ac0fb4006b0373001ac0fc4006b0379001ac11e4006b0359001ac1e8c006b009b001ac0194006b0027001ac1b94006b08d7001ac27c4006b008b001ac01c4006b03eb001ac0ca4006b09f3001ac11d4006b07fd001ac1f94006b039b001ac241c006b0573001ac0f5c006b03db001ac0f7c006b0035001cc061400730039002ac015400cf03830033c05dc00cf07530033c019c018709c50061c06ec018703a10061c0354018700c3007cc06f401f30107007cc051401f304ab007cc0cac01f30859007cc06a401f303f3007cc0fd401f3050d007cc16a410f900c380bb8030e06f200c380688030e022a00c381ac8030e094200c380d78030e10ae00c3825d8030e0a1e00c381c18030e030a00c381b98030e037200c3807c8030e0a0a00c380848030e016a00c38061805fe0766017f8391805fe00a2017f8256805fe13ea087880a2c0dcc028b032900a2c241c028b01bd00a2c041c028b04ab00a2c06a4028b050f00a2c24ec028b051700a2c16a4028b05990159404be0ebe012f808281c7a01ab016903f94019e06e6006780d88019e00e2006784a38019e120e006780ca8019e06ce006783768019e0e46006780738019e016a006784f58019e0212006780d48019e0972006780de8019e0a1e006784688019e1276006782d48019e08e2006782cc8101a00ab01b1002ac2a5400ab04e5002ac0dcc00ab008b002ac0ca400ab0907002ac203c00ab0941002ac02dc00ab04ab002ac0e2400ab0a2b002ac06e400ab0505002ac18bc00ab079f002ac1df400ab0299002ac248c0519) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x145854a8051609ca014584a380516099a014580058051602660145804d8051600ca014581bc80516000e014583728051611ae0145823a80516028a0155825280556035e015580ad8055614a20155826f80556035a04f280a2c0d84028b0b5100a2c0ec4028b03f100a2c0fbc028b011300a2c0704028b037900a2c1b94028b047900a2c0fb4028b03eb00a2c03fc028b010700a2c0dbc028b019500a2c0d9c028b002300a2c1cbc0a3500f9802c803e606c200f980d2803e607e200f981f7803e6022600f980d8803e6152a00f98272803e6004e00f984a3803e6099a00f98005803e6026600f9804d803e600ca00f981bc803e6000e00f98372803e611ae00f984f8803e6007e00f981f5803e60652) (ReplayFast.packedGroup 2 0x11c0d8400470b510011c0ec4004703f10011c0fbc004701130011c0704004703790011c1b94004704790011c0fb4004703eb0011c1294004700ff0011c041c0047036f0011c1ee400470195001140516004e014582b98051607ae014581ed8051607be0145801a8051601f20145802c8051606c2014581f88051607de01458089805160362))))
def a11 : List (Nat × Nat) := [(5,0x1c407c03001580990400184082011), (9,0xb003fc1fa0e506a830017c0bb05b82c813a08003881840a004101f00f006e030), (17,0xd5e1c408003fc1f80fb07c03b81bc0d505702b015009d04702000e206102080a0022009), (26,0x1a1c3880fd07c030015c0ac0400184082011), (28,0x6af34387102e016009d03fc1fa0f807a03301580a804001c40dc06102800f8060020), (42,0x3880ff06782c015e084), (51,0x2000ff077037817c0b705802bc154037), (91,0x16008003fc1f40ee06a02f81760b704c8250110080030814006e020), (97,0x1abc1f80f806002000e206e033014008203e01e00e0060029), (106,0x4001fe0fa06a033c17c0af), (124,0xd0e1c407e03ec1f00ee06a83001580800308104022008), (151,0x2000ff07703a81ac0d405f02dc1600af0560238114037), (162,0x3880fb07c03b81aa0cf06002b81580800308104050011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb80138002e009e000b823a8002e073a000b81cd8002e128e000b83d38002e0262000b81f98002e09ba000b82cb8002e0fb6000b80cd82a5a001300590004c009c001301b10004c235c001309f10004c02540013008b0004c01c4001303eb0004c0ca4001309f30004c11d4001307e50004c2d44001301b30004c2a54001309470004c13340013009b0004c01940013000b0004c04cc00130009001ac00d4007304e5001cc00e400ff00f9003fc06e400ff0505003fc01cc00ff007f0096c01dc0185007f814d801fe03e6007f851e801fa01f303f1007cc0de401f301b1007cc001c01f306e5007cc235c01f309f1007cc00fc01f30475007cc0fbc01f303ed007cc0fac01f30b51007cc0e7401f30947007cc241c01f30a2b007cc06bc01f30813007cc294401f304df007cc06b401f300f90096c1d4c025b04bb0096c05bc025b08330096c04bc025b01890096c062c0a0500f98409803e6102a00f981bc803e6128e00f98088803e6022600f98232803e6095e00f980e8803e606a600f9807380ee200730035001cc009c00730a95001cc251c007304cd001cc002c00730133001cc026c00730065001cc235c007309f1001cc02540073008b001cc0fac00730329001cc27cc00730475001cc1f9400730b51001cc06cc007301a5001cc00e401f301b9007cc141401f30073007cc01fc01f300770061401fe07de007f81f5801fe0536007f814c801fe052e007f819e801fe14c2007f82a4801fe090a06fc801cc016400730361001cc2d44007303b1001cc06c400730a95001cc00d4007304e5001cc026c00730065001cc0fc400730379001cc001c007306e5001cc235c007309f1001cc01c400730475001cc11e4007303ed001cc0fac00730907001cc00e400ff08e5003fc12ec00ff01af003fc03fc00ff050f003fc294400ff07a3003fc06a400ff01ad027a400e60016003984a3800e6004e0039846b800e613e20039801f800e6120e0039804d800e616a200398003800e60dca003981f8800e600b2003981bc800e6152a00398266800e60012003981d8800e606c200398011800e6031600398314800e6118a003981eb800e607b6003981ef800e600ca00398281800e60312003980d2800e6006a00398099800e607de00398088800e6022600398096800e60b7e07ce801ac0024006b0027001ac2a54006b0947001ac1334006b000b001ac04cc006b009b001ac0194006b0059001ac001c006b06e5001ac235c006b09f1001ac022c006b0071001ac013c006b03eb001ac0ca4006b0475001ac1f94006b0479001ac0fc4006b03ed001ac2d44006b0907001ac0ebc006b08a5001ac004c006b0035001cc06e400730505001cc18bc00730039003fc0f7c00ff03db003fc0f5c00ff0575003fc15cc00ff007f007cc01dc10b9003581f8800d606f200358003800d602e6003583a9800d616a200358452800d6036200358372800d608f2003581f7800d607da003584a3800d6006a00f981b4803e606be00f983a7803e60e8600f98246803e60e4600f9826f803e601ce00f981a7803e6095e00f98084803e6021e00f980b7803e608b600f980a68203a006b0007001ac0fc4006b0173001ac2d44006b08a5001ac0ebc006b0379001ac06c4006b06e5001ac235c006b09f1001ac00fc006b0475001ac11e4006b03ed001ac0fac006b0947001ac241c006b0023001ac062c006b0503001ac0624006b0033001ac12fc006b01af001ac2054006b0813001ac0744006b0a51001ac224c006b01ad0427400ce075e003381bc800ce02de0033807f800ce101e0033837a80832004704790011c0fb4004703eb0011c0efc004707430011c03ec0047036701b740026004e0009854a80026128e00098266800260016000980998002601360009846b8002613e2000980118002600120033801a800ce07be003381ed800ce07ae003382b6800ce0ef205748004c235c001309f10004c0254001300470004c27cc001303ef0004c054c0013031f0004c04ec001300090019c00cc01f30205007cc081c01f301f9007cc29cc01f3097b007cc28140b2d002380138008e152a002384a38008e099a002380058008e02660023804d8008e00ca002381f88008e00b2002381bc8008e0362002380038008e0dca0023846b8008e13e2002380458008e00e2002381f58008e06520023823a8008e0fca0023823c8008e07da002385a88008e073a002384838008e0ae6002381eb8008e07b6002381ef8008e006a002382728008e01f2002380398008e0372002380118055611ca0155825d80556035e0155807f80556020a015582878055614a2015580d480556035a015580a28055610360155808a8055603a2015581ab814c2028b03b100a2c0d84028b07a3027a4008e0fca0023823a8008e11ae002381f58008e0652002384f88008e01160023804d8008e00ca002380138008e152a002384a38008e099a002380058008e0266002382b98008e07ae002381ed8008e07be0023801a8008e01f2002380398008e0372002380d88008e09ca002382c08008e07e20023802c8008e06f2002380038008e00e20023801f8008e07de002381f68008e120e002380898008e00460145851580516035e0145840a805161026014580e8805160dd60145847f805160312014581ee805160a06014582098051600360145855b82b7200e704330039c172c00e707fb0039c141400e7062f0039c020c00e7077d0039c01cc07e900f980d8803e613e200f9804a803e607de00f9814c803e6051600f9814d803e603e600f985028249a004700590011c0d8400470b510011c0ec4004701a50011c06c400470a950011c009c004705730011c0f5c004703db0011c0f7c004700350011c1394004709470011c13340047000b0011c04cc0047009b0011c0194004700070011c235c004709f10011c00fc004709070011c03e4004701450011c04b4004701890011c140c0047018b0011c008c02ab01af00aac2d2402ab08ff00aac101c02ab03dd00aac007c0825) (ReplayFast.packedGroup 3 0x358277800d61072003583de800d601be036e8005c016400170b510005c0024001703650005c0ebc001709c50005c0fc4001700070005c2294001700270005c235c001709f10005c011c001700410005c00fc001703eb0005c0ca4001704750005c1f9400170a950005c251c001709070005c23b40017005d0005c002c006b03e3001ac0f7c006b03db001ac0f5c006b03d3001ac15cc006b0b3d001ac2314006b06d1001ac27b4006b0a7d001ac0c5c14d5000b81f88002e00b2000b81bc8002e16a2000b81d78002e000e000b80048002e02ca000b83df8002e035a000b84838002e11ae000b84f88002e00e2000b854a8002e114a000b84768002e00ba000b82868002e0e0a000b81b28002e138a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f10005c01c4001703ed0005c0ebc001701730005c0594001707bf0005c0834001701ad0005c055c0017080f0005c05bc0017000b001ac2574006b01af001ac12fc006b0035001cc03ac0073070f001cc03640921003581f8800d606f2003581d7800d602ca003583df800d606ca0035823c800d6073a003581cd800d6152a003584a3800d609ba) (ReplayFast.packedGroup 1 0x170b510005c0024001703650005c0fc4001700590005c0de4001700270005c001c001706e50005c235c0017))))
def a12 : List (Nat × Nat) := [(4,0xe203e01800ac0400184082011), (5,0xe203f41f00c00400184082011), (17,0x3880f4077039417c0bc05802bc12808e), (25,0x3fc1fa0f707283501760b70590274128037), (57,0x1abc2e00fc07c0300100071037014008203e01e00e006002d), (162,0x7283701b00d505e02e016409d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9823a800260fca000981f88002607da000985a880026152a000980d880026004e0009802c8002606f2000980048002e06ca000b8005800e609ca0039801a800e60072005180328014600a2005380758014e00a6005d80dc801760f5a005d80b4801760a0a005d831780176036a005d80db8017609ae005d8247801760922005d8237801760b4a005d807b8017601ea005d80c480176014e005d83918017614fa005d80c28017600ba009b81be8026e00fe009b84078026e02ee009b806881c3a00ff00bd003fc04840935005d81f88017606f2005d823c8017607da005d81f5801760736005d81bf8017606c2005d808c8017611ba005d82138017601fa049a8029c0fc400a700eb0029c001c00a706e50029c235c00a704750029c11e400a703ef0029c0fb400a70053002ec017400ff0a2b003fc01fc0137070f004dc12ec013700d1004dc05bc101d007f80d7801fe14a2007f80d6801fe0362007f84a3801fe1026007f826f801fe06f2007f8089801fe0e9a007f80c0801fe03a2007f8279801fe08a6007f81c8801fe014e007f81b4801fe0e46007f80738042200bb03f1002ec03ac00bb0053002ec0de400bb01b1002ec001c00bb06e5002ec235c00bb0479002ec0fbc00bb03ed002ec0fac00bb0b51002ec251c00bb0907002ec0d8400bb08dd002ec03fc00bb00fb002ec12ec00bb04a5002ec118c00bb0113002ec06bc00bb018b002ec1ad400bb00e1026f4014e16a2005381b28014e07e2005381bc8014e000e0053846b8014e13e2005380388014e07d6005381948014e08ea005383f28014e07da005384838014e06b2005384e28014e11c2005381d38014e035e005382488014e0a1e005380c48014e015a005380538014e03520053853e8014e0e46005380c2827aa00a300390028c019400a30b510028c009c00a300590028c002400a300350028c06c400a30a950028c002c00a304e50028c0f0c00a303cf0028c0f3400a303cb0028c0f2400a303650028c0fc400a303790028c001c00a306e50028c071400a308d70028c27c400a300950028c022c00a300710028c013c00a3003f0028c0fac00a303290028c11d400a307fd0028c1f9400a304790028c0fbc00a303ed0028c06cc00a3039d0028c0e6c00a309470028c241c00a304dd0028c196400a3005d0028c014400a701b90029c13bc00a705050029c18bc00a7013f0029c1ef400a701b70029c123c00a704930029c066c00a7010f0029c044400a701890029c02b400a70a970029c082c00a70a7d0029c140c00a707230029c1edc00a701050029c041c00a701850029c231400a7018b0029c137c00a708510029c126c00a7051d0029c0f5c00a704150029c04d400a701370029c1e7c00a703db0029c105c00a703df0029c106400a703e30029c0f1c00a70b210029c030c00a7041b0029c05b400a703390029c014c00ff05e1003fc10dc00ff093702e04014600ba0051801380146152a005184a38014609ba0051801c8014600ca005180d8801460016005182728014600120051802c80146000e005183728014611ae005184f88014600e20051801f8014607d6005181948014608ea005183f28014608f2005181f88014607de005181f68014616a2005184838014600fe0051851580146035e0051840a80146102600518528801460dd60051847f8014609be005180d68014607ba005180288026e0416009b80b78026e101e009b84198026e0356009b80c48026e0e02009b853e8026e0a06009b84628026e07ae009b82098026e07b6009b800f8026e080e03de8028c00e400a300650028c241c00a308d70028c27c400a300710028c06bc00a3050f0028c06a400a30b510028c009c00a300590028c002400a300350028c2a5400a309470028c06c400a300070028c205400a304970028c002c00a303650028c0fc400a303790028c022c00a303eb0028c0ca400a304750028c1f9400a303ef0028c044400a3074d0028c123c00a304550028c1c2400a3038f0028c06dc00a3039f0028c062400a304830028c0edc00a30a7d0028c014410f1007f81bc801fe152a007f8483801fe0762007f81b0801fe11ba007f807f801fe0416007f8252801fe0222007f80d7801fe0e12007f8287801fe14a2007f80d4801fe035a04f4802ec0fc400bb0009002ec2d4400bb0365002ec016400bb0027002ec2a5400bb0947002ec137400bb0659002ec00e400bb0065002ec06c400bb000b002ec139400bb0379002ec001c00bb06e5002ec235c00bb09f1002ec01c400bb003f002ec0fac00bb0329002ec11d400bb07e5002ec0fbc00bb03ed002ec0e7400bb039b002ec241c00bb08df002ec0d6400bb09c5002ec0e9c00bb048f002ec124c00bb0111002ec062400bb00ad002ec082c00bb0a7d002ec140c00bb0723002ec05bc00bb0105002ec041c00bb0185002ec062c00bb09eb002ec126c00bb00b7002ec12e400bb011f0277400e616a200398013800e600b200398004800e6006a003980d8800e6152a00398005800e609ca0039846b800e613e20039804a800e6008e00398020800e6007e003981f5800e60652003984f9800e608ea003983f2800e6128e00398483800e600d6003981f1800e607be003981ed800e607ae003981e9800e60ae600398476800e600ba003984ef800e60072007f803f8026e167a009b84628026e0da2009b83838026e0f76009b82e9829f200ff0b51003fc0d9400ff0007003fc235c00ff09f1003fc00fc00ff0191003fc237c00ff09c5003fc2aac00ff07ad003fc278400ff08e1003fc205416550039854a800e6120e003985a8800e6004e0039802c800e600120039801a800e611da0039802e800e613e60039846b800e613e20039804a800e6001600398035800e607c6003981ef800e607b6003981eb800e607a6003981b2800e6000e003984a3800e60182003982b6800e6118a0039807981b42006b03f1001ac0de4006b039b001ac2a54006b0947001ac02bc006b0167001ac14ec006b082f001ac03ac09b9) (ReplayFast.packedGroup 3 0x51846b8014613e20051854a80146148e005181f280146080e005181f08014607ba005182098014615a60ada801cc2684007306c9001cc0f4c007308d7001cc27c400730a95001cc291c00730845001cc0f9400730adb001cc0f84007303dd02094009e1342002783648009e07a6002781eb8009e07b6002781ef8009e07c6002784f88009e0096002780238009e08ea002781f78009e07d6002784fb8009e04be002784828009e0c9e02548005c2684001706c90005c0f4c001703d70005c0f6c001703df0005c0f8c001704330005c235c001709f10005c012c001700490005c2a54001707690005c090c0017024b0005c263414c5000980038002611ae000984f8800260116000981f5800260652))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3ed0013c2d44004f01b30013c2684004f06c90013c28bc004f03d30013c0f5c004f03db0013c0f7c004f03e30013c10cc004f000b0013c017c004f00630013c009c00a700510029c092400a702670029c090400a7040d0029c09a400a707750029c206400a70601047b4014600b6005184d0801460d92005181e98014607ae005181ed8014607be) (ReplayFast.packedGroup 0 0x13c235c004f09f10013c0254004f004b0013c27cc004f04750013c0fbc004f))))
def a13 : List (Nat × Nat) := [(4,0x7101f00c00400184082011), (5,0x71015c0ac04e01c0082011), (19,0x7101fe0f805702b01380800300144082011), (26,0xe2039419a0c005682a013a041), (28,0x3880ff07082b813809904001c4082011), (40,0xe203fc1f80e105702701000790388144082011), (63,0x35c1920b70530238110087)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d8004801760be2005d81f28017607c2005d81ee8017607b2005d800380176004a005d80138017600b2005d854a80176128e005d82658017611ae005d84f8801760092005d80238017613e6005d81f78017607d6005d85a8801760366005d850a80176014a005d84238017600ba00a780378029e026600a7845e8029e158200a6802ec001c00bb0009002ec009400bb0027002ec016400bb0a15002ec029400bb0847002ec0fc400bb0379002ec235c00bb09f1002ec022c00bb004b002ec27cc00bb0475002ec11e400bb03ef002ec0fb400bb0b51002ec2a5400bb0363002ec0dc400bb009b002ec0174015b04e50056c204c015b00a70056c28ac015b03e30056c06e4015b03df0056c1414015b03db0056c06d4015b05f30056c1144015b0197038a402960dae00a5855a809ea00bb0b51002ec11e400bb03f1002ec0de400bb0363002ec0fb400bb0371002ec026c00bb06e5002ec235c00bb09f1002ec012c00bb0475002ec0fbc00bb03eb002ec06cc00bb03af002ec05cc00bb09c5002ec271c00bb0139002ec0d7c00bb0197002ec039400bb0105002ec1c8c00bb060d002ec033c00bb0115002ec066c00bb0abf002ec1a0c00bb0715002ec113c00bb01b9002ec2054097d0027846b8009e13e2002780458009e0096002780248009e0fca002785a88009e03660027854a8009e1342002783648009e0016002781e98009e07ae002781ed8009e07be002781f18009e004e005d85238017613ee005d81f28017607c2005d81ee8017607b2005d82098017607aa005d820880176156a005d8454801760eea005d8393801760efa005d8202801760a7e06c28013c1b24004f03d30013c0f5c004f03db0013c0f7c004f03e30013c10cc004f02490013c099c004f02410013c1034004f08190013c1dd415090025854a80096128e002582658009600120025800380096038a0025846b8009613e2002580d180096004e0025802c8009600be0025802d8009600c60025801280176148e005d81f28017607c2005d81ee8017607b2005d802e8029616b600a5820980296146200a58208802960ef2040e802ec0f9400bb03e1002ec0f7400bb0829002ec20f400bb08d7002ec27c400bb0095002ec013c00bb0045002ec010400bb003f002ec010c00bb03eb002ec0ca400bb09f3002ec11d400bb07e5002ec0fbc00bb0b51002ec268400bb0907002ec066400bb005d0052c104c014b088b0052c26b4014b05750052c21bc014b0a910052c1b44014b07b10052c2464014b03f30052c22a4014b06ad0052c24c4014b075b0052c2424014b061b021d4017607da005d81b88017607ca005d81f08017607ba005d81ec8017611ae005d84f8801760092005d81f78017616a2005d85188017607a6005d82088017607ae005d81ed8017607be005d81fc8017607fa005d820380176029e005d839580176022e005d8093826aa004b00070012c0024004b00270012c0164004b0025002ec2a5400bb0947002ec132c00bb08d7002ec27c400bb0049002ec011c00bb09f3002ec0fbc00bb03eb002ec2d4400bb01b3002ec17c400bb03e5002ec0f8400bb03dd002ec0f6400bb005d0052c01bc014b00690052c2aac014b01910052c04cc014b04330052c1d94014b00a70052c1034014b08190052c0b0c014b02ed0052c29b405dd0069846b801a613e20069823a801a6152a00698483801a602a200698460801a60fda0069858680a7a00bb0007002ec2d4400bb039b002ec2a5400bb039d002ec017400d304ef0034c1ef400d300090034c009c00d300590034c009400d300630034c017c00d301a30034c251c00d304cb0034c235c00d309f10034c025400d300490034c27cc00d304750034c1f9400d303ef0034c0fac00d301b30034c0d8c00d300a50034c02b400d302090034c0bac00d302c30034c076400d302870034c0bb400d302ef0034c296400d30a5b0034c0cf400d3068b0034c020c00d30069005bc1214016f077f0212402b613e600ad846b802b616a200ad8053802b607c600ad82bb802b607be00ad82b5802b60e5600ad808b802b607b600ad8054802b6024e00ad81eb802b609aa00ad81e98070a014f09f10053c10cc014f07650053c1034014f08190053c121c014f05a90053c2364014f03e70053c29b4014f0ac300ff4029606c600a5842380296138a00a581d08029609b200a580528029e04fa00a7850a80b7a00bb0009002ec17c400bb03e5002ec0f8400bb03dd002ec0f6400bb0007002ec009c00bb0059002ec009400bb0a95002ec139400bb0063002ec016c00bb005f002ec0fc400bb0379002ec251c00bb04cb002ec1b9400bb08d7002ec27c400bb0095002ec012400bb0047002ec0fac00bb0329002ec27cc00bb07e5002ec0fbc00bb03ed002ec2d4400bb01b3002ec2b2c00bb0a15002ec0174014f00a70056c0ec4015b03610056c271c015b006f0056c04cc015b08bd0056c10cc015b0ac50056c1034015b02d90056c25ec052500a785158029e102a00a7840980a02013703b1004dc0d8406dd005d82f88017607ca005d81f08017607ba005d81ec8017611ae005d84f8801760096005d802480176008e005d83f28017607de005d81f68017607d6005d85a8801760366005d80c880176108e005d85558017604fe005d836b8017604f6005d813e8017600de005d84dd80176165a005d801b801760dfe005d836f801760a6e03c48012c017c004b08d70012c27c4004b004b0012c0124004b04750012c0fc4004b03ef0012c2d44004b01b30012c2a54004b09f70012c2294004b02cf0012c0b94004b05770012c1dd4004b0a8d0012c2534004b002504504016611ae005984f880166008a0059802080166007e005980218016607d6005981948016608ea0059854a801660c1e005981f28016607c2005981ee8016607b2005980298016610520059856c82de200a708d70029c27c400a700490029c1f9400a703ef0029c2a5400a702e90029c0b5c00a707670029c2acc00a700370029c1b7c0b71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3eb0012c0ca4004b04750012c1ff4004b07e50012c0fc4004b03ef0012c2d44004b0a950012c2684004b0025002cc009c00b30059002ec0174010f0a470043c20f4010f08290043c0f94010f03e10043c0f74010f00870052c104c014b09ad0052c0f4c014b05750052c2464014b03f30052c21bc014b0a910052c1b44014b07b10052c22a4014b033d0052c1a2c014b06810052c1994014b00830052c178c014b07830052c2254014b07190052c188c0839008780038021e11ae008784f88021e152a0087802e8021e148e008781f28021e07c2008781ee8021e07b2008785a88021e13ee008780048021e004a008780138021e00b2008780e28021e012a008780458021e0096008780248021e007e008781f58021e06520087823a8021e0fca008781f78021e0366008784838021e1462008781e98021e0822008781eb8021e11520087801b8021e0dfe008783ba8021e0dbe008785128021e07b6008781ef8021e07c6008782198021e00e6008783be8021e08f600878043802960a7e00a583ce802960c6a00a582f18246200bb0009002ec001c00bb0025002ec009c00bb0059002ec1b9400bb08d7002ec27c400bb0095002ec022c00bb0049002ec00fc00bb03eb002ec0ca400bb09f3002ec11d400bb07e5002ec0fc400bb03ef002ec2d4400bb0a95002ec241c00bb005d0052c15b4014b02c30052c1cd4014b03db0052c2c1c014b03df0052c0b94014b03e30052c2294014b00730052c06e41595) (ReplayFast.packedGroup 1 0x12c0024004b00070012c0714004b08d70012c27c4004b00950012c022c004b004d0012c0124004b00450012c0104004b003f0012c010c004b))))
def a14 : List (Nat × Nat) := [(18,0xe203e01800ae0560200082011), (19,0x3880ff05702b01380800300140082011), (41,0x1c4070030015c0ac0380180082011), (52,0x2e807101f00e005702a0100071030010403e011), (77,0x3941aa0bc05c02c814809d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2981f6800a616a2002980d9800a6120e002982f8800a604ce00298120800a6081a002981f2800a61032002982d4800a614da002981f0800a607ce002981ee800a606f6002985b8800a607b2002981b9800a607aa00298037800a615d2002981b1800a601c600298583800a6089a002980148017615ca005d8344801760c8a005d81308017601660970802bc268400af06c9002bc0f4c00af03d7002bc0f6c00af03df002bc001c00af06e5002bc235c00af09f1002bc012400af0047002bc0fac00af0329002bc27cc00af03f1002bc0fbc00af03ed002bc2d4400af01b3002bc2a5400af0947002bc017c00af005b002bc018c00af0029002bc291c00af03e5002bc101c00af03e1002bc0fe400af0169002bc0f7400af03d9002bc104400af08a9002bc00b400af04cd002bc1c6c00af040f002bc1fa400af061f002bc187400af08a3002bc01e400af0a01002bc060c00af0861002bc14f40845002d81ce800b606c6002d8071800b61436002d8396800b60146002d80778258a005309a10014c1b24005303d30014c0f5c005303db0014c0f7c005303e30014c10cc005309f10014c0124005300470014c0fbc005303eb0014c06cc005305f10014c099c005302410014c10340053025f0014c0954005303e50014c2064005305a90014c29b4005303e10014c0f9c005303dd0014c193c005303d9003740056004a0015800480056000e001580e28005611ae001584f880056012a001580248005607d6001581948005613e60015823a800560fca001581f78005607da001585a8800560366001581ce80056152a00158483800560c1e001581f28005607c2001581ee8005607b20015801480056005a0015802e80056107a001585be8005600b2001581e9800560822001581eb8005607b6001581ef8005607c600158219800560f4e001584c6800561232001583458005615d6001582398005607f20015831080056081e001581b18005601c60015802b800561436001580a080056030a0015847680056002a0a7c802ec00b400bb0007002ec002400bb0025002ec00a400bb0a95002ec1c1400bb06e5002ec11d400bb07e5002ec0fc400bb03eb002ec0c0400bb02d7002ec1d9c00bb0773002ec103400bb0433002ec0f8c00bb03df002ec0f6c00bb03d7002ec0f4c00bb005d0043c0854010f0af50043c2794010f0a590043c0a0c010f02fb0043c2bcc010f00cd0043c02cc010f01690043c15cc010f05350043c2be40fa5005d854a801760e0a005d8206801760866005d81f18017607be005d81ed8017607ae005d81e9801760ee6005d83b38017611ae005d84f880176012a005d802480176007e005d84f98017607de005d81f68017607d6005d85a8801760366005d81ce80176120e005d80c88017601e2005d8555801760606005d82f7801760d16005d817a801760b0e005d8310801760ae6005d81b18017601c6096e8016c001c005b00090016c0094005b00290016c2a54005b060f0016c0f94005b03e10016c0f74005b03d90016c0714005b08d70016c27c4005b00950016c0124005b03ef0016c0fac005b0b510016c06cc005b01a30016c00b400bb083d002ec2df400bb0059002ec0f4c00bb03d7002ec0f6c00bb03df002ec0f8c00bb0433002ec1e9c00bb098d002ec246400bb0057002ec104400bb068b002ec1c6c00bb040f002ec18ac08e50057854a8015e0c1e005781f28015e00b2005781e98015e07ae005781ed8015e07c2005781ee8015e07b20057846b8015e13e6005784f88015e07d6005781948015e07be005781f18015e131a005780038015e038a005785a88015e0f4e0057848c8015e15d6005781fc8015e067a005782198015e10520057841e8015e07e2005781bc8015e012a005780268015e0092005780228015e00820057801f8015e00860057823a8015e08f2005781f78015e07da005780d98015e073a005784a38015e0332005781b18015e06e2005780718015e01360057840e8015e00ae005d83458017608e6005d8047801761436005d828b801760a12005d8396801760352005d838c801760ea6005d82c980176031e005d80bd81db200b3083d002cc11d400b307e5002cc0fac00b306d1002cc296416f5005783078015e07ca005781f08015e07ba005781ec8015e08220057858d82a42005b03f10016c001c005b00090016c0094005b00290016c0de4005b0a950016c1c14005b08d70016c27c4005b00950016c0134005b00490016c0fac005b03290016c27cc005b04750016c11e4005b03ef0016c0fb4005b0b510016c06cc005b039d0016c0c04005b02d70016c1dcc005b040d0016c10cc005b03e30016c0f7c005b03db0016c0f5c005b03d30016c00b400af0303002bc0cf400af068b002bc161c00af0621002bc023c00af0573002bc151400af0509002bc0d8c00af0371002bc038c00af02f5002bc1c6400af009b002bc25bc00af0a1b002bc063c00af07b1002bc204c00af072d002bc033400af00b103dc400b6152a002d8382800b6081a002d8219800b607c6002d81ef800b607b6002d81eb800b607a6002d83b3800b6033e002d8003800b60dca002d80e2800b607e2002d81f6800b607d6002d85a8800b61342002d8483800b6114a002d8078800b611da002d857a800b600ae002d8141800b605f6002d84a8800b602b6002d808381b8a00530a950014c183c005303e50014c0f84005303dd0014c0f64005308d70014c27c4005300950014c0134005300490014c011c005303eb0014c0ca4005309f30014c11d4005307fd0014c1f94005303ef0014c0fb400530b510014c06cc0053039d0014c2684005306c90014c28bc005307690014c09ac005302650014c090c005308190014c27dc005308cf0014c0fec0053026d0014c0cf40053068b0014c2bac005307870014c095c005306210014c023c005302350014c145c005305090014c0d8c0053096f0014c286c005307190014c079c005300a30014c0274005300290016c00b400b303c5002cc0c8c0839) (ReplayFast.packedGroup 4 0x5300150014c0094005300090014c001c005308d70014c27c40053008b0014c011c005303eb0014c0ca4005304750014c1f94005303ed0014c2d4400530a950014c2684005306c90014c28bc005303d30014c0f5c005303db0014c0f7c005303e30014c015c00530029002ec291c00bb09f7002ec0f9400bb03e1002ec0f7400bb03d9002ec104400bb0073002ec06e400bb005d0043c1c6c010f040f0043c228c010f00790043c1df4076d005d80038017611ae005d84f880176152a005d85238017607ca005d81f08017607ba005d81ec8017607aa005d85a88017613ee005d84d0801760d92005d81e98017607ae005d81ed801760dca005d823a8017607e2005d81f680176073a005d84838017606c6005d80718017600ba008783218021e1242008781fc8021e1436008780c28021e0e5a0087852b8021e01de008780c5814d200bb03ed002ec038c00bb0b51002ec0d8c00bb03e1002ec0f7400bb03d9002ec0f5400bb09a1002ec1b2400bb03d3002ec0f5c00bb03db002ec235c00bb09f1002ec022c00bb0047002ec00fc00bb03eb002ec0ca400bb039d002ec241c00bb0845002ec25bc00bb0645002ec0fe400bb0b17002ec2b9400bb0083002ec0f9c15bd0029802b800a6134200298364800a607a6002981eb800a607b6002981ef800a607c600298219800a6000e0029846b800a613e200298024800a6008e0029801f800a607d600298194800a608f2002981f8800a607de))
def a15 : List (Nat × Nat) := [(10,0xe203e01800ac04001c0082011), (20,0xe203e01800ac04e0200082011), (22,0xff072833c1920be05d82dc15e0a9), (44,0x17403880e106002bc13a08003c81c0082011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bf0017c1b64005f0a590017c1d6c005f03df0017c1ab4005f09130017c155c07c50021801480086002a002180048008611ae002184f880086009200218023800860fca002181f78008607d6002185a88008603660021854a80086128e002182f88008607ca002181f08008607ba002181ec8008600ae002182668008600de0021802e80086013a00218010800be07e6002f815d800be063e002f8544807d2004300090010c0054004300570010c2d44004301b30010c0fac004303ef0010c235c004309f10010c011c004300490010c17c4004303e50010c0f84004303dd0010c0f640043006f0010c0274004308850010c00a40043005d0010c2a54004309470010c13340043002f0010c00940043019f0010c001c004301c50010c02540043008b0010c0ca4004309f30010c11d4004307e50010c01dc004304e50010c008400e706d10039c04cc00e709290039c279400e707650039c01cc010b02bd0042c2884010b068b021f40086110a0021845480086000e0021846b8008613e20021804a8008601160021802480086008a0021801f8008613e60021823a8008607e2002181f78008607da002181f58008616a2002180d980086120e002180c88008606e60021855580086010a002185868008615920021804380086057a0021815c80086004200a382d78028e132e00a383458028e0c5a00a382d68028e08fe0422804ec2c8c0da9008581f88021606f20085823c8021607da008580b4802160fd2008580478021606ce009a803bc2d4400ef01b3003bc0fac00ef03ef003bc235c00ef09f1003bc011c00ef0049003bc17c400ef03e5003bc0f8400ef03dd003bc0f6400ef006f003bc00fc00ef0907003bc03c400ef009d003bc04cc00ef08bd058c4015e005e005781f88015e0052005781bc8015e002a005780128015e0012005780038015e11ae005784f88015e00920057801f8015e07d6005781948015e08ea005783f28015e08f2005781f78015e07da005785a88015e03660057854a8015e120e005781b18015e06e20057804d8015e00ae0077803b8021607e60085846c802160b5200858206802160866008581f18021607be008581ed8021607ae008581e980216116e00858583802160aee008584528021609ca0085818380216011e008580418021605fa0085830b818ba00ef0057003bc2d4400ef0479003bc00a400ef03f1003bc0de400ef0363003bc0fb400ef0371003bc026c00ef0025003bc038c00ef002f003bc005400ef0009003bc001c00ef08d7003bc27c400ef0095003bc022c00ef0049003bc0fac00ef0329003bc27cc00ef0475003bc1f9400ef03ef003bc06cc00ef0a95003bc01dc010b04e50042c023c010b00870042c0214014703d30051c0f5c014703db0051c0f7c014703e30051c10cc014707650051c01cc0147040d0051c206408790085846b80216120e008584f880216007e008582d7802161152008581f88021607de008580428028e0da200a384f28028e112a00a383a38028e0ec200a3819e8028e010605268042c0fb4010b03710042c2d44010b03630042c0fac010b03290042c235c010b07e50042c0644010b09c50042c2aac010b03a10042c0074010b04db0042c06141501007785a8801de08f2007781f8801de06f2007781b1801de07da007781b8801de013600778071801de0be200778003801de11ae007784f8801de0116007784a3801de120e007781d7801de114a007780b9801de01e2007784e3801de0892007783a9801de0da2007781af801de0e4600778246801de1242007780be801de141a0077826d801de05e6007780da801de010a03b6802bc066400af0015002bc009400af019f002bc002400af08d7002bc27c400af0095002bc27cc00af03ef002bc0fac00af0b51002bc06cc00af02d9002bc1f8c00af03db002bc0f7c00af03e3002bc015c00ef02db003bc0cf400ef0549003bc12140e2d005780cc8015e004a005780cf8015e0fc6005781ed8015e07be005781f18015e0012005782f88015e07ca005781f08015e07ba005781ec8015e0822005783998015e16a20057823c8015e0052005781f88015e06f2005781b18015e07da005781b88015e01360057800a8015e000e005781d78015e114a005780788015e138e005781fe8015e03fe0057857a8015e06be005782f58015e021a06ca8017c0024005f05f10017c0f94005f03e10017c0f74005f03d90017c00a4005f00150017c0094005f00070017c1b94005f08d70017c27c4005f00950017c0124005f00470017c27cc005f04790017c0fc4005f03ef0017c0fb4005f03eb0017c2d44005f01b30017c2a54005f00570017c01bc005f005d0017c00bc00ef08b7003bc0aec00ef0a39003bc01dc1205002f8004800be002a002f8014800be152a002f85a8800be07d6002f81f6800be07de002f81f8800be08f2002f846b800be13e6002f84f8800be0092002f804a800be000e002f8372800be004a002f802b800be00ba002f80d9800be008e002f82f8800be07ca002f81f0800be07ba002f81ec800be00de002f84a3800be099a002f802d800be00be002f81bc800be008a002f823a800be120e002f804e800be09ca002f8043800be011e002f80b4800be0fd2002f81d8800be06c2002f8011800be06ce002f84e2800be0316002f8059800be0da2002f8099800be127e002f8365800be005e092a804ec0fc4013b08a5004ec03c4013b0577004ec0844013b092901554017616a2005d80d98017607d6005d81f78017611ae005d84f880176008e005d8024801760be2005d81f28017607c2005d81ee8017607b2005d80378017605b2005d8149801760e66005d84c980176161a0aaa802bc016c00af0379002bc06cc00af0363002bc0dc400af009b002bc015c00bb005d004ec2294013b04e5004ec023c013b0087017e4023e02d2008f840a828aa010f02ff0043c15c4010f033d0043c1a2c010f0485038b4017600c6005d802f8017613fe005d801680bca00af070d002bc00b405a1) (ReplayFast.packedGroup 3 0x5780208015e007e005780218015e07d6005781948015e08ea005783f28015e07de005784d08015e120e005784378015e1522005783688015e0f62005783c18015e1412005783568015e12620057844a8015e14b2005783ad8015e08420057821d8015e165e005782e68015e12120a108017c001c005f08d70017c27c4005f0a950017c0084005f0a470017c0f94005f03e10017c0f74005f03d90017c2d44005f09f70017c00a4005f08290017c20f4005f00150017c0094005f019f0017c013c005f00450017c0104005f003f0017c010c005f03eb0017c0ca4005f04750017c1f94005f03ef0017c2684005f09070017c1044005f07e30017c21bc005f0a910017c1b44005f07b10017c0f6c005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f1002bc2a5400af0a47002bc0f9400af019f002bc1b9400af03f1002bc0fb400af0b51002bc016c00af0063002bc015c00bb03d3002ec0f5c00bb03db002ec0f7c00bb03f9002ec00b4080d0057802d8015e00be005784548015e10520057841e8015e000e0057846b8015e13e20057854a8015e148e005780e28015e012a005780278015e008a) (ReplayFast.packedGroup 0 0x2bc066400af0007002bc235c00af))))
def a16 : List (Nat × Nat) := [(16,0xe203e01c00c00560200082011), (23,0x1c407c030015808002080b0050011), (43,0x3880e106002bc15209d04001e40e2060028810405a011), (71,0x4001fe0d406782ec16e0af), (78,0x1740aaa1c407c03801500800388180082011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x198483800660322001984e28006601320019855580066074e001980308006600be001980a88006609220019805780b92002f0021000bc0024002f05f1000bc0f94002f03e1000bc0f74002f03d9000bc0f54002f0015000bc001c002f08d7000bc27c4002f0095000bc022c002f004f000bc012c002f0047000bc27cc002f0475000bc0fc4002f03ef000bc0fb4002f03eb000bc2684002f06c9000bc28bc002f0267000bc2ba4002f03d3000bc2064002f03d7000bc0f6c002f03df000bc0f8c002f0433000bc1034002f0017000cc08cc00330905000cc29d40033075d000cc01e4003309a9000cc264c00330b0d000cc24bc00330255000cc079400330645000cc00f400330a45000cc297404d1001780048005e1342001783648005e07a6001781eb8005e07b6001781ef8005e07c6001782198005e081a001781338005e1032001782f88005e07ca001781f08005e07ba001781ec8005e07aa001785748005e00420017800a8005e033a001780038005e11ae001784f88005e0096001781f88005e07de001781f68005e07d6001785a88005e0366001784a38005e0332001784b48005e142a0017853f8005e0c8a001780c58005e00320017800f8005e002e0025822b8009604c2002583f88009609d20025846f8009612e200258072800aa004300090010c1614004303f10010c0054004303770010c2d44004303650010c0674004300070010c235c004309f10010c02540043004b0010c011c004309f30010c0fbc004303eb0010c06cc0043039d0010c0e6c00430a950010c2684004309070010c1c140043095f0010c0994004307730010c1034004304330010c0f8c004303df0010c0f6c004300210012c0adc004b00350012c29a4004b075d0012c23b4004b056d0012c1eac004b04010012c03ac004b089d0012c28cc004b03e70012c0ebc004b01730012c0594004b070f0012c1efc004b00d902484008600120021854a800860e0a00218206800860866002181f18008607be002181ed8008607ae002181e9800860ece002184d08008604ca0021846b8008613e2002180238008600960021800a80086033a002184af8008607e2002181bb8008616a2002181b280086000e00218372800860082002181f5800860652002184f98008608ea0021823c8008607da002181ce80086073600218483800860332002181b8800860fbe0021806b800860fc60021804d800860606002182728008600420025810a8009615ea002584ea800960506002584208009605ea00258066800961456002580b08009603720025827780096136a002584db81442004307df0010c0fc4004303770010c2d44004303650010c001c004306e50010c235c004309f10010c02540043004b0010c0114004307e50010c0fbc004303ed0010c0fac00430a950010c241c004301910010c271400430aab0010c0e9c004300610010c006c004304910010c21b4004300af0010c1f9c11d9001580038005611ae001584f8800560092001580238005613e6001581f78005607da001581f58005616a2001580d980056152a001584a380056002a002180148008600420025852380096107a002584fb8009607ca002581f08009607ba002581ec80096004a002f8266800be0266002f80178015e00ae005d838d80176081e005d830e801760c12005d80bc8017610ba005d84468017607e6005d819e82a1a00af0029002bc008400af0007002bc235c00af09f1002bc2a5400af0a47002bc0f9400af03e1002bc0f7400af03d9002bc009400af002f002bc2d4400af09f7002bc005400af0049002bc011400af0041002bc00fc00af0043002bc0fac00af0329002bc11d400af005d0039400be107a002f846b800be13e2002f8022800be0082002f801f800be0086002f81f5800be0652002f823a800be0822002f82b1800be166a0a908012c001c004b0b510012c0084004b09f70012c235c004b09f10012c2a54004b0a470012c00a4004b00150012c0094005f00090017c1b94005f008b0017c0124005f00450017c0104005f003f0017c010c005f03eb0017c0ca4005f04750017c1f94005f03f10017c0fb4005f09070017c0664005f002f002bc015c00ef0995003bc01cc00ef03d3003bc0f5c00ef03db003bc0f7c00ef03e3003bc10cc00ef05cb003bc1fec00ef03f5003bc020c00ef09e7003bc016c00ef0665003bc0cd40c5d005b81ef8016e07ca005b802d801de00c600778203801de005a03f88039c22a400e707e50039c2a4400e708bb0039c1c9c00e700830039c0f4400e7053f03624015e000e0057846b8015e13e20057854a8015e148e005781f28015e07c2005781ee8015e07b2005781ea8015e107a005783728015e038a005780458015e0082005784f98015e07e2005781f68015e07d6005785a88015e120e0057802b801ce00ba007381e9801ce07ae007381ed801ce07be007381f1801ce00e600778599801de080e00778016801de07f2007784ea801de162e0077845a801de010609188039c0f4c00e703d70039c0f6c00e703df0039c0f8c00e701990039c235c00e709f10039c2a5400e70a470039c0f9400e703e10039c0f7400e703d90039c0f5400e70b510039c27dc00e708290039c20f400e706e50039c025c00e700950039c022c00e700490039c011c00e700450039c010400e7003f0039c0fac00e703290039c27cc00e704750039c0fc400e703ed0039c241c00e70073003bc0fe400ef002d003bc101c00ef0997003bc279400ef0b31003bc2bb40c91007381ea801ce07da007381f5801ce13aa007385728192200bb08a9002ec20a400bb083d002ec001c00bb01c5002ec235c00bb09f1002ec013c00bb0049002ec011400bb0041002ec00fc00bb0043002ec0fac00bb0329002ec11d400bb07e5002ec0fbc00bb0b51002ec268400bb0907002ec21bc00bb0a91002ec1b4400bb07b1002ec1e0c00bb0a09002ec1ab400bb0931002ec225400bb0a59002ec1d6c00bb0421002ec14fc00bb05cd002ec020c1231) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x150012c005c004b00d70012c1394004b04790012c0fc4004b03770012c0d94004b03ed0012c0dc4004b009b0012c1f7c004b00210012c0024004b08d70012c27c4004b00950012c012c004b09f30012c11d4004b03ef0012c0fac004b01b30012c00940053094b0014c24c4005308950014c1cd4005307ed0014c2524005307470014c21040053033d0014c152400530a2b0014c1214005308370014c06e40053040d0014c10e4005307ef021140096120e0025846b8009613e200258010800960032002583688009612420025854a8009616a20025800380096002a0025800b8009601ae002582728009608f2002581f88009606ee002581b28009607da002581b8800960136002583ef8009600120025837280096012a00258045800960096002580208009607d6002581948009613e60025823a8009607de002580d980096073a002581cd8009615ea0025836580096108200258066800961456002580dc8009609de00258549800960d62002580dd80096074e0025824280096004a002982a4800a60e2e002981f1800a60ad6002982f0800a6088e00298478800a6015e0029807681242004b05850012c0fbc004b03e70012c0bbc004b03050012c205c004b09b50012c189408010019854a8006616a20019800380066002a0019800b8006601ae00198272800660fbe001980108006607e2001981bb8006606ca00198004800660dca0019846b8006613e20019823a8006607de001981f68006607d6) (ReplayFast.packedGroup 0 0x12c2a54004b0b510012c001c004b))))
def a17 : List (Nat × Nat) := [(10,0x7101f00c00560200082011), (11,0xe203e01c00c004e0200082011), (12,0xba01c407c03801800a904c8200082011), (16,0xe203e01c00c004001c0082011), (18,0xba01c407c03801800a904001e4082011), (45,0x35819741fe0e505f02ec16e0af05481c40a2011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1980318006607fa001981fc80066029e001980578006602ce0019808b8134a002f0829000bc20f4002f08d7000bc27c4002f004f000bc0114002f0041000bc00fc002f0043000bc0fac002f0329000bc11d4002f07e5000bc0fbc002f0b51000bc2684002f0907000bc21bc002f0a31000bc2a44002f06d1000bc1ec4002f075b000bc2cd4002f07e3000bc0f6c002f03df000bc0f8c002f0865000bc2464002f03f3000bc244c122d0005800780016000e0005846b8001613e20005854a800160012000585238001607ca000581f08001607ba000581ec8001607aa0005837280016038a000580238001613e60005823a8001607da000581f58001616a2000580d980016134200058483800160d92000585178001607a6000581eb8001607b6000581ef8001607c60005800b80016081e000583ae800161432000584718001613260005850080016035200058002800660c860019836180066104200198202800660c8a001985868006615be001983938006612320019818982a3a002f09a1000bc1b24002f03d3000bc0f5c002f03db000bc0f7c002f03e3000bc0fb4002f0475000bc28bc002f000f000bc001c002f08d7000bc27c4002f0a95000bc0024002f0a47000bc0f94002f03e1000bc0f74002f03d9000bc0f54002f0b51000bc27dc002f0015000bc0674002f01c5000bc0254002f09f3000bc1f94002f03ef000bc0fac002f01b3000bc241c002f0199000bc1f7c002f0969000bc00e4002f0051000bc2b6c002f0643000bc2484002f03f9000bc005c00330adf000cc2b5c00330919000cc007c0033033d000cc101c00330485000cc152400330acf000cc1a34003305f9000cc0204003308f9048b4005e07e2001781bb8005e11ae001784f88005e0096001781f58005e16a20017856a8005e153e001785668005e080e001780c48005e07fa0017855f8005e0336053a8007c001c001f08d70007c27c4001f0a950007c0024001f0a470007c0f94001f03e10007c0f74001f03d90007c0054001f019d0007c0714001f00950007c011c001f00450007c0104001f003f0007c010c001f03eb0007c0ca4001f09f30007c11d4001f03ef0007c2d44001f01b30007c241c001f000f000bc20f4002f0829000bc2df4002f0ad9000bc2de4002f07df000bc0164002f080b000bc2d6c002f0035000bc2604002f075d000bc0f5c002f08ed000bc2464002f03db000bc28cc002f03df000bc0f8c002f0433000bc263408e5000f854a8003e0e0a000f80038003e11ae000f84f88003e0012000f85238003e07ca000f81f08003e07ba000f85a88003e13ee000f81f88003e002a000f81bb8003e012a000f80238003e13e6000f823a8003e0fca000f81f78003e07da000f81f58003e0366000f81ce8003e1342000f84838003e0d92000f85178003e04da000f81e98003e07ae000f81ed8003e07be000f81f18003e001e001785098005e0826001783ae8005e1352001780758005e0f0e0017812b8005e1466001784698005e1452001784928005e11da001780db8005e035a001780c98005e06660017829d8005e02820017808b8005e09a2001783878005e122e001780558005e0e52001780bb8005e03ce00178505810b2001f00070007c235c001f09f10007c2a54001f0a470007c0f94001f03e10007c0f74001f03d90007c0104001f09f30007c0fb4001f03eb0007c2684001f09070007c2b64001f08450007c2b44001f01e70007c275404ad0009800a800260012000f846b8003e13e2000f80458003e16a2000f82f88003e07ca000f81f08003e07ba000f81ec8003e0042000f800b8003e0032000f801a8003e001e001d81e980076081e001d81eb8007607b6001d81ef8007607c6001d81fe800760866001d802f80076081a001d82438007611b2001d853a8007600f2001d803e80eda001f0b510007c005c001f00150007c0064001f00350007c0084001f00090007c235c001f09f10007c011c001f00410007c11d4001f07e50007c241c001f009d0007c0074001f02bb0007c0be4001f005f0007c2c44001f0aab0007c1e64001f000f0535400760012001d8010800760032001d804e80076110a001d85a880076002e001d800a80076006a001d800380076038a001d846b8007613e2001d804a800760116001d801f8007613e6001d81f78007607d6001d80d980076152a001d848380076004a001d80cf800760052001d827280076003a002f8368800be1326002f8155800be0572002f815e800be0bc2002f82ea800be1466002f8510810fa003b03f1000ec03ac003b0377000ec2d44003b0365000ec235c003b09f1000ec00fc003b03ed000ec241c003b0191000ec237c003b09c5000ec2aac003b008f000ec0e9c003b0b0d000ec27fc003b02af000ec1244003b001d0017c06240a05002981f8800a601d6002981bb800a606ca002981d7800a602e6002980b2800a60e1e002983df800a601b204908012c0024004b00210012c0064004b009d0012c2d44004b00170012c0054004b00350012c01a4004b0aab0012c264c004b029f0012c2b3405550019800b8006600420019800a800660012001980038006611ae001984f880066012a001984f98006607de001981f58006616a2001980d98006601ae0019800c8009607a6002581eb8009607b6002581ef8009607c600258219800960eca0025820680096103200258243800960b520025846c8009607ce0025819e80096090a002582a48110200330a95000cc2d4400330007000cc005400330017000cc035c003304e5000cc11e4003303f1000cc0ddc00330365000cc0fb400330371000cc026c003307df000cc008400330009000cc235c003309f1000cc0104003303eb000cc0ca400330475000cc1f94003301b3000cc0e740033039b000cc241c003300190012c1b44004b00250014c2304005302ed0014c2364005308b70014c210400530acd0014c1a8c00530a2b0014c0be4005304ef0014c02bc005301670014c26d4005304910014c066c0c61) (ReplayFast.packedGroup 3 0x8290010c20f4004303e50010c0f84004303dd0010c0f64004303d50010c27dc004300970010c012c004300450010c27cc004304750010c06cc004309070010c0664004309690010c0074004309210010c0fe400430021001cc0094007303fd001cc00bc00730741001cc246c0073058f048b400be012a002f83f2800be07de002f81f5800be067a002f83f3800be0bf2002f8242800be0f8609168012c053c004b00af0012c059c004b01410012c045c09a5002181f88008606ee002185a880086153e00218566800860312002181fe800860a7600218076823c2003b004b000ec0114003b0649000ec1fac003b086b000ec2a74003b06c3000ec100c0e4d001981ef8006607ca001980d18006600be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21841480086107a002181f28008607c2002181ee8008607b2002181ea80086004200398207800e616c6003984c9800e616720b0c8010c2d44004300150010c0024004300070010c235c004309f10010c2a5400430a470010c003c004300050010c07140043019d0010c005c004303d30010c0f5c004303db0010c0064004303df0010c0f8c0043) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2180038008611ae002184f880086152a0021852380086001e0021800280086038a002180ce80086002e002181e98008607ae002181ed800860032002181ef8008607c6) (ReplayFast.packedGroup 0 0x8616a20021800a800860012))))))
def a18 : List (Nat × Nat) := [(2,0x7101f00c004e0200082011), (4,0x7101f00e00600200082011), (7,0x7101f00c004001c0082011), (11,0x17403880f8070827410007e0388104058011), (12,0x6b032e83941c20ad04e81c40a2011), (14,0x2e9071028209e04c014007c0300178080030011), (16,0x7101f00c004001e4082011), (18,0x1ca0e1066832415a09d), (20,0x7101fe0fd07282bc15a09d), (23,0x35787102f014104001f40f20710320134082019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf81f88003e0012000f81bc8003e07da000f80038003e000a000f80b58003e06ea000f85a88003e075a000f84268003e1056000f846b8003e13e2000f80388003e0082000f81f58003e0652000f823c8003e152a000f84838003e001e001781b28005e0fae001784e28005e031a001783688005e10020017800b800e6006a0039815b800e6057e00398476800e608ba003982de800e6054e003980d4813ea002f0b51000bc0eb4002f0365000bc2714002f06d1000bc235c002f09f1000bc0104002f03eb000bc241c002f03ed000bc0dd4002f03f1000bc0de4002f0479000bc1f5c002f018d000bc147c002f035f000bc026c002f0a95000bc183c002f03e5000bc0f84002f03dd000bc05ac002f004b000bc0ca4002f015f000bc1f7c002f0807000bc06a4002f066b000bc1404002f04ff000bc1b2c002f0841000bc000c002f018f000bc0334002f077b000bc1ee4002f0723000bc0f14002f018b000bc061c002f0737000bc21a40e95000f80048003e07da000f80038003e000a000f80b58003e06ea000f85a88003e075a000f84268003e1056000f83728003e11ae000f84f88003e008e000f801f8003e07d6000f81948003e07e2000f854a8003e120e000f80058003e001e001784008005e0da2001785558005e138a001781d28005e06ce001784038005e104a001780a38005e02ee001780108005e00a60017849a8005e07c6001784878005e155e00168010c0fc4004303790010c11e4004303ed0010c1d4c004307230010c039c004300b500844005e058a001781748005e149e02e0800ac0fac002b0899023b4003e16a2000f846b8003e000e000f80028003e0012000f80058003e07e2000f81bc8003e152a000f83078003e07ca000f81f08003e07ba000f81ec8003e0e0a000f81f68003e02d6000f81ba8003e109a000f84158003e13e2000f804a8003e00e2000f80258003e0092000f80208003e07d6000f84838003e056e000f831d8003e052a000f815f8003e0cae000f82b98003e03ae000f834b8003e07a2000f81eb8003e11da000f83938003e07b6000f81ef8003e07c6000f82198003e14c6000f82098003e001e001580c88005615ee00158184800560b660015827d80056028600158066800561026001584078005602ee001584fa800560ea600158398800560e460015805c81bca001f0a950007c183c001f03e50007c0f84001f03dd0007c15cc001f01d70007c0f64001f06570007c0f44001f07270007c18ec001f08d70007c27c4001f004b0007c0124001f03d70007c0f6c001f03df0007c0f8c001f04330007c298c001f04130007c0adc001f07050007c00fc001f06d10007c2aac001f08470007c293c001f09cf0007c0a9c001f016905774002e07e2000b81bc8002e075a000b84f88002e0082000b81f68002e07d6000b84838002e02be000b81b18002e138e000b84038002e138a000b80c68002e0352000b83688002e0cd6000b81588002e10e606ca8004c2a540013060f0004c0f94001303e10004c0f74001303d90004c0f54001303ed0004c001c001300050004c05ac001303750004c2d44001303ad0004c20ac001304790004c0fc4001303ef0004c2684001309470004c11b4001306c90004c1da4001302650004c263c001303d30004c0f5c001303db0004c0f7c001303e30004c0024001703650005c0ddc0017036f0005c002c001f02350007c2ca4001f0a4b0007c079c001f07d50007c092c001f0ae70007c1854001f02630007c05a4001f08150007c14e4001f0b530007c05dc001f04a7011d4002e07e2000b80038002e000a000b80048002e06ee000b85a88002e06ca000b84d08002e0d92000b81e98002e07ae000b81ed8002e07be000b81f18002e152a000b84268002e04da000b84158002e04ca000b83078002e07ca000b81f08002e07ba000b81ec8002e07aa000b81f68002e02d6000b81ba8002e075a000b846b8002e13e2000b80388002e120e000b80cc8002e02be000b85098002e100e000b85578002e0352000b83228002e0b7a000b83bd8002e11da000b83948002e02ce000b829d8002e09ae000b80768002e023a07228004c2a54001309a10004c21340013026d0004c1da4001306c90004c183c001303e50004c0f84001303dd0004c0f64001303ed0004c05ac001303750004c2d44001303ad0004c1b94001308d70004c27c4001300950004c0134001300490004c011c001300410004c0fac001303290004c11d4001304790004c0fbc001301b30004c241c001302430004c002c0013068b0004c233c001307870004c04240013018f0004c1c6400130a390004c08d40013015f0004c194c001308070004c0614001301a90004c0314001304eb00f340016000e000580e28001611ae000584f880016012a0005804580016009e0005823a800160fca000581f88001607de000585a88001603660005854a80016120e0005800a80016033a0005800480016148e000584fb8001607ca000581f08001607ba0005800780016000a0017800b8008607a6002181eb8008607b6002181ef8008607c600218219800860b96002183fd80086003200218010800e6132a003981fa800e60b52003983ce800e60072003d823d800f612d2003d8209800f60332003d801a800f607fa003d82fc800f60102003d82fe800f6076e003d82a9800f60e3a003d803d800f6106a003d82a4800f60122003d819d800f607f2003d80dd800f60782003d80c9800f60e1e003d80bb800f6101e003d8461800f606c2003d808c813d200730007001cc071400730015001cc067400730009001cc003c00730005001cc005c007303d3001cc0f5c007303db001cc0f7c007303e3001cc10cc007305cb001cc1fec00730b51001cc27dc00730021001cc0fd400730907001cc2654007308d7001cc27c400730a95001cc291c00730019001cc0f940073008b001cc0fac00730329001cc11d4007307e5001cc17840073062f001cc1414007303fd001cc176c00730075001cc009407f1) (ReplayFast.packedGroup 3 0x68b0018c11cc006300390018c200400630a070018c0c7c00630031001ec169c007b0693001ec0fe4007b073b001ec051c09f50039854a800e60c1e003981f2800e607c2003981ee800e607b200398208800e607a6003981eb800e607b6003981ef800e607c6003984c6800e60866003981f8800e606f2003981ea800e616a2003981d6800e611ae003984f8800e6009600398024800e60082003981f6800e607d600398207800e602be003981b1800e6138e003984e2800e6031a0039800b800e6033e00398531800e60562073a800bc0fb4002f03ad000bc0f64002f040f000bc057c002f0807000bc0f4c002f016b000bc222c002f0413000bc03a4002f076d000bc21cc002f0653000bc0e340dc1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d30018c0f5c006303db0018c0f7c006303e30018c1e9c006303e70018c2634006304330018c00240063060f0018c0f94006303e10018c0f74006303d90018c0f54006303ed0018c05ac006303750018c2d44006303ad0018c235c006309f10018c0254006300490018c011c006303eb0018c0ca4006303ef0018c06cc006309070018c10440063) (ReplayFast.packedGroup 0 0x18c001c006300050018c213400630a950018c003c0063))))
def a19 : List (Nat × Nat) := [(2,0x3880f80600200082011), (4,0x71018009c04001c0082011), (5,0x17403880ff07c83941800ac0548274082030), (7,0x17403880c004001c0082011), (10,0xaa81c409704a007c03001780a8052011), (11,0xc6c5d10e203fc1f20e505e026005c028), (16,0x1c407d03d817c0b80578274132084), (24,0x7101800ac04001c0082011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b84e38006e0e46001b84218006e0216001b80ac8006e00c6001b80138006e0a1a001b82878006e14ae001b80d68006e035e001b800f8006e003600318260800c60256021c8006c0fb4001b00070006c0014001b016b0006c0dd4001b0b510006c0eb4001b08d70006c27c4001b004b0006c0104001b03eb0006c0ca4001b04790006c0fc4001b09a10006c241c001b06c90006c0de4001b000d0018c0d94006307d70018c27140063009b0018c0d7c006306d10018c2004006300030018c15cc006303d70018c0f6c006303df0018c0f8c006303090018c0334006308130018c003c006308d50018c1c3c006308030018c05dc006300bb04074003e08f2000f81f68003e06ea000f81f88003e06f2000f81b28003e0136000f84098003e019a000f83eb8003e06be000f80b58003e0dca000f81ce8003e0736000f854a8003e128e000f826e8003e02ea000f832c8003e101e000f83db8003e09de09008001c0eb4000703650001c2714000706d10001c0fb4000703750001c0fc4000703790001c11e4000707d70001c0d7c0007018d0001c026c0007016b0001c0fac0007015f0001c1f7c000708070001c06a40007066b0001c16ec000705010001c13fc000706cb0001c2104000700030007c063c001f00cd0007c1dec001f07e10007c1ee4001f07230007c05dc001f018b0007c061c001f080f0007c1d2c001f01430007c21a40509000d81f8800361342000d83648003606f2000d80048003607da000d800380036000a000d80b58003606ea000d85a880036075a000d8426800361056000d83728003611ae000d84f8800360092000d80238003607d6000d81948003608ea000d823c80036120e000d80068003e1002000f83688003e1556000f84e28003e02a2000f80ca8003e074a000f81b38003e0cfa000f84038003e104a000f80a38003e02ee000f80688003e022a000f80108003e0336000f81718003e13f602c08006c2d44001b08d70006c001c001b00050006c2684001b06c90006c002c001b00090006c0fb4001b016b0006c2134001b082b0006c06fc001b06e50006c27c4001b00710006c013c001b04750006c1f94001b03ef0006c241c001b05730006c0f5c001b03db0006c0f7c001b03e30006c003c001b01910006c0c24001b00310006c0034007308bd001cc256c007300650550400360012000d800380036000a000d8426800361056000d846b8003613e2000d8024800360082000d81f88003607de000d81f580036120e000d801c80036007a000d802180036057a000d8340800360106000d828f800361012000d83ca80036001a045e8021c241c008708d70021c27c4008700490021c00fc008700090021c0fbc00870b190021c2214008700070021c00140087084d0021c06fc008700950021c022c008707e50021c2d44008701b30021c019400870b050021c2c54008709e50021c062c008700430022c1a2c008b00830022c1994008b08ef0022c178c0861004381568010e05520043815a8010e0b66004380b48208a007b0009001ec0fb4007b0007001ec0014007b016b001ec0dd4007b0b51001ec0eb4007b082b001ec06fc007b08d7001ec27c4007b008b001ec01c4007b004d001ec0fac007b0329001ec11d4007b03f1001ec241c007b0293001ec158c007b0065001ec2c14007b03d9001ec0a34007b03dd001ec0574007b04fb001ec166c007b03e1001ec2224007b01a9001ec204c007b03e5001ec2404007b050f001ec06e4169d00398024800e600820039801f800e6120e00398145800e6054a0039814f800e60d0200398041800e6162a0039828f800e61012003983ca800e6062e045e8018c15cc006303d70018c0f6c006303df0018c0f8c006301910018c0c24006309a10018c1b24006308d70018c00c4007308bd001cc01941579003181f8800c6019a003182b9800c607ae003181ed800c607be003181f1800c616a2003181d6800c6037e0031846b800c613e200318020800c6007e003181f5800c606520031823a800c60fca003181f7800c607da00318483800c6159a0031856e800c6051e00318149800c60ac600318032800c6160a0031855d800c607b20031854f800c6051a00318148800c607ba003180c4800c602ba00318549800c60bca08888007c0fc4001f03790007c0fb4001f016b0007c0dd4001f03ad0007c2134001f082b0007c1b94001f00490007c1f94001f04790007c1b44001f0aab0007c2714001f01510007c0654001f03a50007c0d9c001f08070007c2094001f01770007c0344001f01150007c0084001f019b0007c0a2c001f02a50007c020c0df5000981f680026000e000980028002602d6000981ba8002616a2000981d680026109a000984158002611ae000984f880026007e000981f5800260652000981f88002607de0009854a80026128e00098483800260c1e000983828002607ca000981f08002607ba000981ec8002607aa000980048003e001e003181e9800c607ae003181ed800c607be003181f1800c60866003183d3800c6081a003181f3800c60062003981b2800e6138a0039801c800f60332003d8400800f6006a003d839d800f61196003d8476800f61496003d84f6800f614a6003d84f0800f61602003d8209800f60316003d80d7800f603de003d8203800f601d6003d83fc800f61006003d80818283a00730009001cc0fb400730005001cc0dd4007303f1001cc0de400730b51001cc11e400730031001cc1f5c0073035f001cc0eb400730365001cc271400730007001cc213400730a95001cc003c007303d3001cc0f5c007303db001cc0f7c007303e3001cc1e9c007303e7001cc1c140073082b001cc10cc0073040d001cc183c007303e5001cc0f84007303dd001cc0f640073016b001cc235c007309f1001cc01c400730041001cc0fbc007303eb001cc241c00730a13001cc103c00730aaf001cc057c00730807001cc06a4007305bd001cc23b4007305ed001cc02bc00730af7001cc14ec007301ef001cc04440fc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x84d000fc20ac003f08d7000fc27c4003f0095000fc022c003f0071000fc0124003f03ef000fc06cc003f0a95000fc2684003f0907000fc08f4003f0249000fc1144003f024f000fc0894003f01cf000fc0934003f0245000fc1a2c003f0083000fc0194003f0197000fc1654003f08ef000fc25640849001b80038006e07e2001b80028006e07da001b85a88006e075a001b80af8006e100e001b84128006e02ee001b80a38006e0352001b81b18006e0012001b81ba8006e0dca001b846b8006e13e2001b80388006e0096001b823a8006e07de001b854a8006e1342001b84a38006e120e001b80cf8006e0996001b82288006e0a6e001b826c8006e032e001b80c28006e0192001b804f8006e0196) (ReplayFast.packedGroup 2 0x6e000a001b80038006e07da001b85a88006e075a001b80af8006e100e001b80b58006e0036001f83b68007e01c6001f80628194a0037001b000fc0014003f0007000fc0fb4003f0b51000fc0eb4003f015f000fc201c003f0825000fc06ac003f0147000fc0d8c003f0009000fc0dd4003f))))
def a20 : List (Nat × Nat) := [(1,0xba01c409704601fe0f907282b415209d01c00c0040011), (4,0x3880c004001c0082011), (6,0xba01c40600200082011), (7,0x7101fe0f9072830015c0ad054027c13a041), (13,0x1c406002b015209c04c8200082011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5830021c1044008702030021c07c4008701c90021c07fc008703d90021c2064008706c30021c0194008703dd0021c100c008703e10021c1c9c008703e50021c2c4c008704710021c2d2c008701fb0021c1a84008701af0021c0574008701b90021c222400870177029c400f6000e003d8002800f60012003d8006800f60036003d85a8800f6003e003d8018800f6152a003d84a3800f6099a003d81d6800f6109a003d8415800f611ae003d84f8800f60116003d8038800f6009a003d81f5800f60652003d823a800f6120e003d82b2800f61116003d81ee800f607c2003d81f2800f608e2003d8302800f60be2003d82d4800f600ca003d81f3800f60cca003d85a5800f60d2a003d819a82d3a006f03d3001bc0fb4006f016b001bc0dd4006f03ad001bc1b94006f03f1001bc2714006f0027001bc0654006f03a5001bc0d9c006f0807001bc2094006f0177001bc0084006f0413001bc15fc006f03dd001bc103c006f067d02be400c607a6003181eb800c607b6003181ef800c607c6003181f6800c602d6003185a8800c6075a00318426800c610560031846b800c613e20031804a800c600e200318024800c600820031823a800c607e2003181f7800c607d600318483800c600620037801e800de100200378207800de0aca003781ec800de15ba0037801b8010e07ba004383a48010e0daa0043833f8010e07c20043851e8010e0d02004380498010e07ca004382918167a007b08d7001ec27c4007b008b001ec012c007b0b51001ec06cc007b003d0021c1de400870739056e400f603e6003d80ff800f60eee003d8032800f60cf607888018c0fc4006303790018c0fb40063016b0018c0dd4006303ad0018c1b940063008b0018c012c006300470018c11e4006303eb0018c06cc006309c50018c009c006301950018c0e94006309bb0018c201c006303d90018c2094006303dd0018c05dc006300d10018c0f840063057d0018c0454006303e50018c19c4006300630018c066c006304710018c1814006305650018c1a0c1509001f81f88007e06f2001f81f68007e02d6001f81d68007e109a001f83728007e152a001f84a38007e02be001f81b18007e100e001f84e28007e003e00318265800c60eda00318071800c610e6003181c6800c60dc20652800fc0fc4003f0379000fc0eb4003f09c7000fc0d7c003f0479000fc0fb4003f0375000fc0d8c003f009b000fc2714003f015f000fc0e74003f0a95000fc251c003f07ff000fc1364003f0723000fc12a4003f0143000fc0494003f0123000fc203c003f0435000fc0eec003f014b000fc04a4003f00a902624006e001a001b80048006e07da001b80038006e000a001b80b58006e16a2001b81d68006e109a001b84158006e037e001b80e28006e11ae001b84f88006e012a001b80458006e0092001b81f78006e0366001b84d08006e120e001b800d8007e1002001f80188007e003e003d8119800f60452003d811b800f60446003d811c800f60342003d8032800f60d16003d8041800f60cca003d8477810c20063001b0018c0024006303ed0018c001c006300050018c05ac00630b510018c0eb40063084d0018c235c006309f10018c0104006303f10018c0fbc006303eb0018c2684006309070018c057c006303630018c201c006301a90018c00c4007b0039001ec08f4007b024f001ec1a040561003981f6800e60eda00398071800e6031e00398329800e6030a04ea8018c0014006300070018c0fb400630b510018c0eb40063015f0018c201c006301a90018c0d8c006309470018c20ac0063001b0018c0644006304e90018c0024006303750018c2134006306e50018c235c006309f10018c01c40063004b0018c0124006300410018c11d4006303f10018c0fbc006303eb0018c2a54006309a10018c241c0063019f0018c132c006302b10018c1144006304d90018c0c940063018d0018c0c6c006301970018c040c006301850018c271c006306270018c13ac0063054b0018c1a140063010b0018c1cfc006306d30018c191c006303b50018c180c006301af0018c056c006302410018c2244113d001b80068006e0012001b81f68006e000e001b80028006e02d6001b81ba8006e109a001b84158006e038a001b846b8006e13e2001b80248006e008e001b81f78006e07d6001b85a88006e1342001b800d800c6003e00318013800c603ba003180ef800c60ace003180f5800c6038e00318041800c6140e0031818f800c60e4e00318404829c2003f03d3000fc0f5c003f03db000fc0f7c003f03e3000fc235c003f09f1000fc0254003f008b000fc0124003f0047000fc0fac003f0329000fc0fbc003f0b51000fc06cc003f021b000fc0194003f0b21000fc007c00630031001cc05e4007303e7001cc00e4007b0a2d001ec1a2c007b0083001ec0fe4007b08ef001ec182c07c90039846b800e613e2003984d0800e60b06003980e6800e6047e0039854c82c4a006308d70018c27c4006300950018c022c006300490018c00fc006303ef0018c2d44006301b30018c2684006309070018c08a4006301cb0018c08dc006302390018c16040063022d0018c1a2c006300830018c2a640063090b0018c1a24006308ef021f4007e11ae001f84f88007e008e001f81f58007e1342001f80cf8007e003e0031833c800c60ef2023e8013c051c09f5001f84d08007e0466001f8032802220037000d000dc0f4c003703d7000dc0f6c003703df000dc0f8c00370009000dc2d4400370005000dc0eb400370007000dc21340037082b000dc0714003708d7000dc27c400370095000dc022c00370071000dc0124003703eb000dc0ca400370475000dc1f94003703ef000dc0fb4003701b3000dc268400370907000dc057c00370807000dc06a40037001b000fc0794003f01df000fc076c003f01e9000fc159c003f01eb000fc071c003f0065000fc1a2c003f0083000fc2064003f0727000fc143c003f08ef000fc1534003f062f000fc1a54003f0add000fc1664087d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x180068000600120001800380006000a000184268000611ae000184f880006012a0001802480006008e000183f28000607de000181f58000616a2000180d98000600360001800f80006007a000180bc8000607ce000180188000611520001850380006063e0001834580006010600018304800060d4a0001829f800060bc600018008800060902000180008108a006300070018c00140063084d0018c2d44006301b30018c0fac006303ef0018c235c006309f10018c011c006300490018c00340063001b0018c007c006300090018c00f4006301790018c0f9c006309070018c0fb40063016b0018c0eb4006308010018c0ca400630031001bc00dc0087082b0021c06fc0087008b0021c0fc40087) (ReplayFast.packedGroup 2 0x6309a10018c241c0063045f0018c1cfc006308e90018c191c006305bd0018c17e4006305fd02db4006e1342001b84838006e03ca001b80f58006e0b7a01e28008c0fc4002303770008c0fb40023016b0008c0dd4002306e50008c11e4002306150008c02fc002308250008c1fdc002301770008c1c8c002300ed0008c034c0229))))
def a21 : List (Nat × Nat) := [(0,0x3880c00560200082011), (8,0x1c407f83e41e80d905682a4132095), (13,0x5801f80e0066027013008002c0104030011), (15,0x1c407f83e41ca0c005602a413a041), (19,0x1f20f60728324170099), (24,0xd5e17c0b003f01c00cc04e02000e206c02c015808203c01d80dc032017008802800c004), (28,0x38811807c83d81ca0af0548160040019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3d82c0800f608ba003d854c800f6045a003d8566800f60bda022e801bc0fc4006f0001001bc0ddc006f000d001bc0f4c006f03d7001bc0f6c006f03df001bc0f8c006f0433001bc0024006f03ed001bc001c006f0005001bc05ac006f0375001bc2d44006f03ad001bc2134006f082b001bc235c006f09f1001bc022c006f0047001bc11e4006f03eb001bc2684006f0615001bc009c006f0037001ec00f4007f003f0021c1034008707650021c09a4008702550021c2064008705a70021c01ec008700630021c1804076d003f81f8800fe06ee003f85a8800fe06ca003f846b800fe13e2003f8045800fe007e004384838010e00ca0043802180116008a00498075801260092004b803d8012e10c6004b83ab8012e0312004b80db81242009303f10024c03ac009303770024c1b94009309f10024c022c009303ed0024c06cc0093039d0024c2684009302590024c0fe4009308190024c0f94009304710024c2874009306a10024c09440093043d0024c25940093096302bd4011611ae004584f8801161342004580e7801160afe004581228011607aa0045854c82c4a008709a10021c074c0087025b0021c191c008707270589400f616a2003d81f6800f606ea003d80b5800f6004e003d81e9800f607ae003d81ed800f607be003d81f1800f60062003d80ce800f6109a003d8415800f611ae003d84f8800f600e2003d84d0800f6120e003d8119800f60472003d8115800f6045a003d84b4800f600ca003d82ca800f607ba003d81f0800f607ca003d850e800f60f36003d8117800f610ea003d85248085a006f0b51001bc0014006f03ed001bc0dd4006f0007001bc05ac006f0027001bc0034006f03d3001bc0f5c006f03db001bc0024006f082b001bc235c006f09f1001bc022c006f004b001bc011c006f03eb001bc06cc006f09a1001bc00dc007b0679001ec1ddc007b03f9001ec0954007b03e5001ec0194007b067b0305400de033e00378000800de16a20037846f800de032200378003800de000a00378004800de001a003781e9800de07ae003781ed800de07be003781f1800de0062003781f6800de06ea003781f8800de06ee0037823c800de0fae003780b5800de105600378372800de0736003784d0800de0466003782c0800de00ca003780f6800de0c8a0037836e800de108600378409800de021200378063800de0c0e00378299800de06a207b48018c0fb4006303750018c0fc4006303770018c2d44006304790018c1f5c0063018d0018c0d94006303ad0018c21340063082b0018c235c006309f10018c0254006300710018c012c006300410018c0fac006303290018c11d4006307e50018c0fbc006309a10018c241c0063015f0018c1f7c006308070018c06a4006306bd0018c00440063052b0018c060c006303470018c0d0c006304d70018c194c006301b70018c059c006301970018c006c0063051f0018c13fc006306670018c00c4006f0627001bc0924006f024f001bc16f4048d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f80ee800fe0466003f811c800fe002e003f8291800fe08ba003f851e800fe07ba003f8116800fe07c2003f80ae800fe09f6003f80a1800fe0b36003f82b480f92007b0037001ec0004007b03ed001ec001c007b0005001ec05ac007b0b51001ec0eb4007b08d7001ec27c4007b03ef001ec2684007b0907001ec00f4007f0801001fc292c007f0567001fc071c0e4d003d801b800f6000e003d8002800f60012003d8006800f607a6003d81eb800f607b6003d81ef800f607c6003d8000800f60062003d81f6800f606ea003d81f8800f606ee003d85a8800f608f2003d83eb800f6031a003d8415800f611ae003d84f8800f60082003d81f5800f60652003d84d0800f603ba003d8119800f60396) (ReplayFast.packedGroup 2 0x37003d000dc00fc00370801000dc079400370567000dc071c00370727000dc2c4c003701e1000dc13ec003705ed000dc06a40035003f81f6800fe02d6003f81ba800fe109a003f8415800fe11ae003f84f8800fe00e2003f8020800fe07d6003f8194800fe16a2003f84d0800fe120e))))
def a22 : List (Nat × Nat) := [(13,0xba21c40b005041fe0fc07c83d81e80e507003001780b805682a013809804001c40820300100070028011), (24,0x1abc3880ff07c82b415209c04001c4082011), (27,0x71018009c04c8200082011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1476 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1476 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1476 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1476 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1476 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1476 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1476 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1476 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1476 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1476 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1476 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1476 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1476 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1476 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1476 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1476 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1476 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1476 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1476 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1476 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1476 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1476 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1476 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1476 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1476 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1476 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1476 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1476 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1476 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1476 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1476 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1476 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1476 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1476 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1476 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1476 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1476 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1476 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1476 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1476 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1476 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1476 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1476 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1476 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1476 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1476 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1476 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1476 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1476 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1476 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1476 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1476 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1476 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1476 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1476 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1476 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1476 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1476 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1476 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1476 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1476 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1476 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1476 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1476 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1476 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1476 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1476 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1476 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1476 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1476 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1476 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1476 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1476 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1476 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1476 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1476 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1476 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1476 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1476 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1476 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1476 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1476 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1476 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1476 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1476 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1476 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1476 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1476 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1476 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1476 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1476 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1476 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1476 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1476 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1476 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1476 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1476 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1476 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1476 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1476 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1476 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1476 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1476 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1476 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1476 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1476 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1476 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1476 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1476 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1476 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1476 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1476 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1476 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1476 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1476 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1476 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1476 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1476 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1476 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1476 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1476 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1476 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1476 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1476 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1476 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1476 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1476 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1476 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1476 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1476 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1476 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1476 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1476 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1476 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1476 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1476 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1476 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1476 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1476 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1476 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1476 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1476 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1476 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1476 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1476 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1476 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1476 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1476 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1476 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1476 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1476 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1476 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1476 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1476 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1476 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1476 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1476 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 33, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1476 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10081) : outRef i%2≠0 → outRef i/2<1476 ∧ newAt (outRef i/2)=i := by
  by_cases he0_79 : i<5056
  · by_cases he0_39 : i<2496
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
      · by_cases he19_29 : i<1856
        · by_cases he19_24 : i<1536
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
              · by_cases he22_23 : i<1472
                · have h := routePg22 ⟨i-1408,by omega⟩
                  rw [show 1408+(i-1408)=i by omega] at h
                  exact h
                · have h := routePg23 ⟨i-1472,by omega⟩
                  rw [show 1472+(i-1472)=i by omega] at h
                  exact h
          · by_cases he24_26 : i<1664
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
        · by_cases he29_34 : i<2176
          · by_cases he29_31 : i<1984
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · by_cases he32_33 : i<2112
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
          · by_cases he34_36 : i<2304
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · by_cases he37_38 : i<2432
                · have h := routePg37 ⟨i-2368,by omega⟩
                  rw [show 2368+(i-2368)=i by omega] at h
                  exact h
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
    · by_cases he39_59 : i<3776
      · by_cases he39_49 : i<3136
        · by_cases he39_44 : i<2816
          · by_cases he39_41 : i<2624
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
        · by_cases he49_54 : i<3456
          · by_cases he49_51 : i<3264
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
      · by_cases he59_69 : i<4416
        · by_cases he59_64 : i<4096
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
        · by_cases he69_74 : i<4736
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
              · by_cases he77_78 : i<4992
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
  · by_cases he79_118 : i<7552
    · by_cases he79_98 : i<6272
      · by_cases he79_88 : i<5632
        · by_cases he79_83 : i<5312
          · by_cases he79_81 : i<5184
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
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
              · by_cases he86_87 : i<5568
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
        · by_cases he88_93 : i<5952
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · by_cases he91_92 : i<5888
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · by_cases he96_97 : i<6208
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
      · by_cases he98_108 : i<6912
        · by_cases he98_103 : i<6592
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · by_cases he101_102 : i<6528
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
          · by_cases he103_105 : i<6720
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
          · by_cases he113_115 : i<7360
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
    · by_cases he118_138 : i<8832
      · by_cases he118_128 : i<8192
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
        · by_cases he128_133 : i<8512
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
      · by_cases he138_148 : i<9472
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
        · by_cases he148_153 : i<9792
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10081 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10081 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10081 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10081 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10081 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10081 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10081 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10081 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10081 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10081 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10081 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10081 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10081 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10081 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10081 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10081 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10081 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10081 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10081 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10081 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10081 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10081 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10081 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 4, newAt (1472+i.val)<10081 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1476) : newAt i<10081 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
