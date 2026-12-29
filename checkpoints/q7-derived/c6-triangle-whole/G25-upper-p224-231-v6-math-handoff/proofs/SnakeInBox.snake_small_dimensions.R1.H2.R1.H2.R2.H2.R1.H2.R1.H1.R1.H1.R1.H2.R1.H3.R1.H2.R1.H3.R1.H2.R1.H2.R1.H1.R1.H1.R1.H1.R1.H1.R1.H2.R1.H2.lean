import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x525c1f953014ab36551db3648da54788d944c6a3764fe907e2d74b8e8dd63628d5a33f4cf892a25c87c81fc502d8d863558d2a33e426509a8d4e3488cf232c1a2c6ea1cce3478cac9628ce8c8e2e00b810cd8b7e0cd42c5257c1db25741d90aa852c1480518145c3e70b182bb0adc1ac else (if page < 2 then 0x47d55c2481d209557555b5c3905c416d06f545506b41a95125be23938e4638b8e163798d9a35b8d3a3428cd0db956b0ccc32e555633295512ce0b285434b3254288322079507208554c540d50220908235659506551e3788ccc5111450535552c3fd52943fa528435354702cf0b3949e else 0x6d9db666495ac26afdabc6aeda6f69ada7969c5a6d647d91c64699c066fd9bd5ab56ae5abe3a38e8a3a08e763898e0e35f8d1a3388e8639f8e723888df23698d7a351501d654505941a8e7a39b8e0637b8da235d8d42344591564758d534d4d8239a8e523928e1a3808dea3678d72335)) else (if page < 4 then 0x681623e52d14bc52ed4ba6611983889df267cba0c37c89f367c91e304f1142350a542074b12ef4da9fe37f8936f7295cab72d20047f760616bfe065818dafd8189fdf6809a0167fd9fe70e1c66706dc807099c5b75b9d447911e4c7919ae56789a656f49bdd6f51bd06d95b7364a1b6c else (if page < 5 then 0x8c7e2e38b8a321867a1a98b721a88b6e1ac8b7614b854a14a85462c685522c88c2e0dd8a820a5828e049811e0527d25f508a61ee87b762817b9e2807bade137849e1e783de1d896625c734dcd57359cd28951cd46f2d58955e958155f5b7d88ca22f89ae22d6c1626a6a0da826a05a08 else 0x531ccb432b8b242c353164130f2f23e939a23f12af3c901623ae48f30cf42fc8f563cc88814955f197bc5e497905dc176c5c697135c256ff5ba16c059c565f592963858795f85579528545d4cc52412a0484916b42a10733de4f303a8cdd4333cb962cf097a210c53d0ff83550b44173))) else (if page < 9 then (if page < 7 then 0x7551d537462238746a23788da2b18ab990e7b4e0997aee09377ea03b8485df273e1fbd7449d167ee5fb87ede10d65c1faf6529d116521d0d7429aed6ba9ad3680d9e767399c366f99ba652592c648592264556e15da50a4549570f3dd94c952c4b945490b92594152325e497625dd630 else (if page < 8 then 0x56416d85b5d614551170c5c2c05106254fe5df978985f93dd84793125edd7ab8f2e3ca8f263c78f123c38f0a3c18efa3b88eb802a4c881550885bba096db322d81bbb8a2a265244e2534720e4b3919268749a2b78ada31c81c206f7fa1fe6891a3087eea23b88ea2398c262fd8be9e5a else 0x6889a0b6841f77689dbf18775b9e6e55a3a7fd1ff689d9b4c6d1a15866215ae3105350736c5d5022e114471503d13616c78f3dd1769c1bc106e00245f59b316d11c6c4a15dd956ddb136c523cd47e4b5839a1d1c6ab5a9d21788e2579d49350c52a83d857004c311bc43dcfed2d4d6a9)) else (if page < 11 then (if page < 10 then 0x32c0327697d9b40a7966451284d63924e560a053884e483dc0819476119046211b048c13355e249a926c13ac3622288384657da1e827dd0573b1b1e7bcdef809661e96c721eb82e1bea75599936459bff68f1a457f3e05b7fa5a566d8616c87722e787021e1758428a58eda0c6969a5d else 0x8f5d97c57fa14e502df782cd82965818c7745f54ff55150f93fbd64e4c391be580cf990cba1a557f56257e684ea6c7d98a3bf8c423d10f3b09888c33d6908a2de946167edc676b613916c69a4441642ea854e007866611a6aa99ad6a659a061ce2ac57706a531e8ae332b489f056c8bb) else (if page < 12 then 0x71580674dcc248134c4672374f361420f38427022432796110c8449d0e68e1011a905160ed5c4568a16773653355d301527028f4b5b184e33be9fd10a923d03b9400150296f40859f9530a5b193dcd58d0a85f99656d8426ed026c7cdcf8277606834bea3d401c40885b15ab104c01cb else 0x66363044f162ba38a9fa47e8df96693041010643a65ba80ea23bc4c76d0d49902412314c210467e419757fb98e35b2cab34798468227892d2b64c54315523b09dceed19442722b38c6c38d10311ef0ef63bd4b4c555daf90785f2f4c04f3e3319a3e8251a4b15f056526d499b748d738)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x49144d90880cbf4181a8613860a85bc025472cd6746c85baa577d0563baa055589d43c3baca3a74b574e6d816c27ef8c3e11e225f01d826a6e6dad2588884987a224a8534acc183ca383538c252128eb73ae0f4e7e9d9dd49997656cadb625221ec02310e3b36d448a2048cbb2cbda38 else (if page < 15 then 0x296129a73c5eec702daf719583172a360b2708dd7a5cc80f401e80c0122491047b41657fe43a572a57ef40d8af7076090f3a119f48a1615a5c897dc4fc97ea7361c944efd8e16a2c0476988e8a6e29f1c58e5998698583684d1a6360cd81c60e17cc4cc41787781a156b2409158261de else 0x25d1c106d6174b6ca20c4587d8fa151d85f4a70b2d692604d6d4d29e0975c5d8f39ac613880f22dc40ec2b40747120c4770b8c41511a442431603b71a617d84cb1856875e1d60ed82693901cb648e0b0e05388c7824a1d24769814360421a1ce46656cd014a7e3dc2d8980b357e79ced)) else (if page < 17 then 0x62561d076c9dad62f98fd82b45697c29b5a5b11b3972a1e937889dfe60858a97f6175a8a51f4c813a29e8369f468a9e2f82dd60533a512b68f6a0a66b5996c7105fa12a0a097095d4352bc54548159b10709217f148cafd40f98c0042d2a14a492915fba07f2e9e2c908d9af8802a00b else (if page < 18 then 0x100e12e897442788960385a940775ff59c971895832bcd940252598b52b96c32b78dae52bc8be6cb1aa34fbd3bb25b9fc4372825187b091a0a4cac932016e70b9d97d4ce986f2ed63bc2a30b3a0cd106901a9997603807e70c008a5b912a202350bf63b98d08c80f7f55b9acb80221d1 else 0x723544085058c37db4df75dd58cf63f0db23fc4b481269f3a1204dbc72980dd84a5c086c35cf26411ce665a5bb224081392b4e0aa666d9d33a78e7669802296dfdd213a7ce8e3a2dc616955c3c807608205d597984cdac724dcc9b7d2904f810d58035d09963a6c2d289853b66e196ed))) else (if page < 22 then (if page < 20 then 0x1e3de1f70e994338da145316875566dce3a68ccb490a9988602ba19131c1261770c4321b746de1b694de3e154e54fa187f79960c728d4c6f7775f0f093445e24184a0629c1107170c4403697622a2dc8b5431c4a6b5cb6a37e5b0403e586c63f84b12f5ce387249257492dc8c1300e21 else (if page < 21 then 0x13e07b72be83986ea582e6aacae84ce0cb131946bc19343732a042561e9c03d31b8e35604927925658032a29f2b19384b9724d29f0a1a04082a5d7075c4c5d7cc9ddf3beddb14a60e7561a98275f45071672a12f80cdafb37d59660db92f8365dc845e85c0967cce7f755dc077381ca7 else 0x5add7b91db4d57355442e166c0801131b371e0129320d9e702a98751159804b0ea8c380df018c1e358b24959e8c7b91b493be16ac6a4557487921ab48b09c24f3215509247318491e7479b1a295074e1673b883503b8c521fd006210c4aef04392302b7d8024ca545929d00d85f91318)) else (if page < 24 then (if page < 23 then 0x28c93d78a421f287c61f3564d3d84f650c845e90cf4618edf3b71684265cbad5cd97305ddd68e27450dc4354a272848a0b53d8bd8305153b4650bc815e45de164c5ef18045b515894e117109df33e0f9742e4fad27ac0aa39f8e171cd8c2a29d8b071d5070c0b647091c1c70b1c640b1 else 0x494e1ee29140321da405614346cd40c19cd675ca9c08c98606570702415ce8639e122111e8e1a47b0a472ea980403bdef638653405ed0e4f3938e251dbcdb0087065d01618ec04c44b41d9c822113ce23267588d87c054e4d6060a412cbe705d0c1f5d1860b5ea97453fb11bb3080d4c) else (if page < 25 then 0x4b04d8f1b1c4b573f589f032db8f256c5985ff059c2a94742015c80f48bd56b1305e9564f116c1e200c102e988351b12cb3a04dad51f45065ee009277c4a877ac9dff3644af43224a5b31c4cc03120c6603816366178bab5ac18544194daa37b985b0dfcc6749e14012964daf03880f3 else 0x8f749ed75bce638200e627988df3716578d709cea43a658053a0128f3a0def23a3d2887ad978c6c48e670ffd28e5e38e6c5e3ce6d0250cbd7160e8d87bd04089586c11fb5dbc2aca09e6288d585a8184c5fd584460818cb)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1a59c51386c2cb55dd19e474d7c72e008f9209e378353042a7b3e3788de0aae63898e931b8db98de06f554984358de23788de23787010000292c68136bcd507488e5603e18cc638cdca6be20486e6077e3c74526645447d40ac5075ea0d711b4cc3f399842970595955d8ceee5d92191 else (if page < 2 then 0x8de23788de23788de23788de23788de237837263788de23788de23788de23788de23788de23788de23788de23788de23788de1b968de23788de2378015a37849623788de23788de23788de23788de23788de23788de237846a23788de23788de23788de203e11b4057745cc488de040c else 0x312e3788de1e568de237818a59c38de1da61b023788de23788de10088de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de19678de237849423788de23788de23788de23788de23788de23788de23788de04b4597a3788de23786176378)) else (if page < 4 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else (if page < 5 then 0x8de1aba8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378))) else (if page < 9 then (if page < 7 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else (if page < 8 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378)) else (if page < 11 then (if page < 10 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378) else (if page < 12 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else (if page < 15 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378)) else (if page < 17 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else (if page < 18 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378))) else (if page < 22 then (if page < 20 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else (if page < 21 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378)) else (if page < 24 then (if page < 23 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378) else (if page < 25 then 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378 else 0x8de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de23788de2378)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x69024811c08b9c09e047003e7027812408f8a06502a8117f80fc05e01ffe03f01b80bff01b80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80de7612ffe07b01f80ee740ba03d00f807803b01900aa740ba03d00f0076032015006aec0f603b00dcdc25f37094cdc23f3708cff03b80fc06f3603b00f8070037019009802d6e07701b805f880c4052011e20310178047880c405e0299784a65e11f9784765e119fc07602f015eb01d80bc0572908fca423b2908cca422384042019008e101080740238404201f008c7c23b1f088fe01f00d805e3a119c205d0108076e808403a01bb603b00e806fb00e806c017d807c03a01bf807403600bb202100c8026b80dc032017ae01900b801eb807c032017f806402e007c402200d004cf017807c01f3c05e011007cf00f804401f7807c02200f9a01d0088036480a403200992029008802648064022009c8044012007,0xa970a690a3b0a0d09de09b009820955092708f908cc089e0888085a07f607920763074d07370721070b06dd0679064a061c05ee05c005aa0594057e0568053b050d04f704e104cb04b504870459042b041503ff03d203bc038e03600332030502d802ac027e0250022201f401c8019b016d013f011100e400b60088005a002c0000) else (if page < 2 then (0xe206f02780bff81c40de04fe206f03380bf881bc0d602ffa0710368137881b40d604dfa07103681afc81a4092029e206902480a7c81c40d2029f20710348127c81a40ce029e206903380a7881a40ce049f2071034819ec214fb08536c2149b084eec212fb084a6c211fb08476c2119b084470817c09e01ffe06102f813fe81840ba01dc205d0268077e81840ba04dc205d02d8077081740b604df206102c806708164092019f206102c8127081640ae019c205902b8127881840a2011e20510248047881840a2049e20510268047881840a204de205102681270814409a049e205102780470814409e011e2061028813f8814409e049c205102781369e12fa784469c06e02f014009e04a023003a9c0ce03701780a004f025003a8813c08e00fc205d02881376813408a00dda05d02681166812c08a00dda04d0258116d813c09600bd604f026812f4812408a009b2049022802748164092045,0xacc0a9e0a700a420a1409e609b8098a095c092e090008d208a408760848081a080407ee07d807c207ac07960780076a0754073e071006e206b406860658062a05fc05ce05a005720544051604e804ba048c045e0430040203d403a60378034a031c02ee02d802c2025e01fa01cc019e01700142011400e600b8008a005c002e0000) else (0x19a09d0488236b413a091046d6824411a085cd05682341175a09d046822eb412208d045ce824411a08bb1054824411342099048822724152099044e482a4122089c904c824411392099044821724122089042cc8244112085c904c822410f52099044821f24122089043c081e40e20618103e81c40c30207f0388186fe17dbf85e6fe171bf8586fe13bbf84defe11fbf8466fe111be85e6fa171be8586fa13bbe84befa129be847efa11df606b02d80eff81ec0d605bfa07b03580eff81f40f603bbc85c6f2161bc84def212fbc84a6f211fbc8476f2119f20770348167c81dc0ea059fe077033815fc81dc0ae037fe07903b80dee2161b8853ee214db884eee2137b884bee2129b8847ee2111,0x8650836080707d807a9077a074b071c06ed06be068f06600631060205d305a405750546051704e804b9048a0474045e04480432041c040603f003da03c403ae03980382036c03560340032a031402e602b8028a025c02460230021a020401ee01d801c201ac017e0150012200f400c600b0009a0084006e00580042002c00160000))) else (if page < 4 then (0xcf064831c10fce0cf064831f9418a085022f2835418a045d5066831408baa0c90628117541920c5042e6832418a085d5066832418bfe0bf057827ffc17e0b704fff82fc16e0afbf05b82bc13ffe0bf05d827efc1760af04ffd02f81780bb05902a8135f40bc05d82c815409a01d7d82ec13603bfb05d82ac077760ab04d80efd817c0b805b82c814c096f605c02dc1640a604b00dbdc16e09701bfb82fc16e0a7f705b82cc14fee0b905b80dec415a0a9048d882bc152091b105782b4123620af05682a7bc15e0ab053d882bc15a0abeb05682ac117d60bb05682afac15e0ad055d782b415608bbb05782b41577e0b7057829f9c16e0a7043f382bc14e087e7054829c10f6e0a9053821f84142099048f0828413a091a104e8264123c20a104f82468413e099048d0827c13a091a104f82741334209f04d825e8413e09d04ded82ec13e09bdb04f82741373e09d04d822e7c132097043d8824411a089b1050824411f9e0af04f823f3c15e091047e7827c12208fa104e824411b9a0ad04e8236b413a08d042e682b412208d,0xc5c0c2d0bfe0bcf0ba00b710b420b130ae40ab50a860a570a2809f909ca099b094508ef08c008910862080c07b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x2020ff07e83e6020fd0768377f41f60ed06ec041fe0fd07dff83ec1b60bbff07d83ac177fe0fb075836ff41f60eb05dfe83ec1d60dbff07e83ec177fe0fd07d836ffc1ee0d705bff83dc1ce0b7f907b835c16ff20f707382dfe41ee0e706bff83e41ee0b7ff07c83dc1affe0f907b839ffc1de0cf057ff83bc1d60cffd076833415bda0eb06682b7e41d20c9054f4839c1920a9f9074839c153fe0df067827ffc1c20df04fff83841be0cffd06e835413bba0d50668277f41ba0d5066f083741aa09de106e835419bfa0dd06d8277e41b20c904cf08364192099f906c8354133b20d50648267841b20d504cf083641aa0c9f906c835c193c20d10648247841a20cd048f0834419e091d10678324123c20d106783274419e0cd048f703781a00cf065031811ddc0de068033c1940c602777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dba0cd0628237b41ba0cd062ee834419a0c5ed06e8334197ba0cd06583173c19a0cb045f5833c19a0cbd90648314113a20c906282272418e0c5044f3833c18e087,0xc860c560c260bf70bc70b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b3035d030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000) else (0xb2057023fd01e8077d01d8077c80e4033c80a4033e4072037e406e029ea0259402bd407398057b01b80cf280a404b4809400b2808fa01900acb00d802f600d005f16381ec2357f14189c5022404103fe07ffb03dfc81e7dc0efea075ed036f581afa40d3ce067e5032f081877c0bfba05dd902ceb815f540aba2051cd026e5812f240938e047bf01fd880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e440231e00f8d006c5802e240130a005,0x5d405b30592057205510531051004f004dc04c904b504a2048204610441042e040f03ee03cf03b7039f03890373035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x6f835c12fb20d704bea831412bea0d5062ee835412bba0d5062ec835418bb60d5d706af203501980c80628213f417a09dfd05e82b6f415a09dbd05d82b7e4172099f905c82a7e41720b7b905b8267d01780b80590290129ea0a5a504ade8256f414b720a5b3052dd82dc1675a0a5042d682a414baa095042ea827412b3a095042ea826412b3a09904ae5826c1175609b045e5823c1178e0a7043d3825c10f2e08f043e3822410f2e089043c7822410f8a095042e2823410b8a089042c582161c10be40ea065fa07903aed03580af681ac097ec0da06bd2067013e9033811f6819408bec0b601bf605b025dd02d806fd81740b7740b604bee05700bd7023805ec815c02fdc0b2057,0x83b081907f707d507b30791076f074d0738072306da06b80696067406520630060e05ec05ca0581056c05570542052d0518050304e104bf049d047b04590437041503f303d103af038d036b03490327030502e302c1029f027d025b02460231021001ef01ce01ad018c016b014a0129010800e700c600a500840063004200210000) else (if page < 8 then (0x3581a1c19c04ee5870307201938b1bb41c8064db46b106a0153581a1c19804ceac72d07501aba01c5c1d406aaa808a0420028009550114086005001b441974190048ed20fc07c01f00f1dac1f0078e202eb8803ae202db88036ed60fe03f76b07e01f3581a27571a1f44197f4319771b17ef1a17e6fd174efc1746d315fe2f10df761a7d54043021000c004bf02000fe07d03701780760378e011407802000e806800b1003881840520200088038011dc0bb05802bc14c08e8c015409203800c8058011b80b904e82681193a03d00f807803b015006bb817c0b0057829811dc507283378a0e5064c7809e03e010007c034016e283341937004001c40d006102780c005f6004001840bc05c0280082c006102f01700b00500105c010007103601a00a0030de05f028013e09a04b7e83d41abf20f506afe83e41ebde0eb055f683ac157ee0e7053f4839c14fd20e7063fb83a41cfca0c5052fa839418bda0e5062f4839418bd60e7eb072f383976c19609b,0xb820b500b1e0aec0aba0a880a560a2409e509a609740935091008fa08e408ce08b80893086e0856083e0826080e07f607de07c607ae0796077e0767072806c4066d060905c00569052d04d6048d046a044703f003cd0369031202bb0264021b01f901d701b501930171014f012d010b00e900c700a500830061004c003700220000) else (0xd805c026412c09404468028012208e0460223401600a00488230111c20de06e03601a00a0d805c028013209404470030014209e04e0242000ff07b03b81bc0bede05f028013e0960476f028013e09a04b023ae01600a90530290111f00f007483901900a8f807803a41cc0e40547e03c01da0ea0720333b01780b00568290119d80bc05682a814808c8003e41d00d506282e38a0c9042eb106a81840be04f8003e81e80aa03b010007c03b7804001e40e206702c00df601700a004c82581296c09001b0042aa00bc03e00f002710167d58e0617004001c40d805002280c005fd58e0617004001c40c804f02680c00532e01f00dc06002f01500a401dd00dda06a0330193811ac7901980c80628257901a80cc06282a4122089ee05f02c015e0aa0474b807c03701800bc05400e003d540050018009a00cc050027012208e0450220109b80bc050027413408cbc05802b41540a40465c82c015a0aa04e8247c01d00c005c02b81580a90530290061fa0d505e02e01640a404cf5638181c40de064027de027413409904882337017809d04c8244119bb0d5fd00e2e06f02780bfd01b807c03c01d80c005e02a013006b801a00c005802781380910470230041b00b804f8274132096ea06d033019608ada05d027813608a8d81c80b405602a004a3a07401e00e006402400a4361fc83400a1fc0f3c188044f387460be05e00f8079d10ddc1700b201c00cb4e192829804d17c1d0068c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028c9014009a010006b811bb41c0060,0x11dc1193114a110110b8106f10260fdc0f930f4a0f010eb80e6f0e260ddd0d940d4a0d270ce80c850c2e0be50bb60b770b610ae10a6109fd09be09a6096a091408cb0867083507c5077c073306ea066d061705cb05820539052104e2046603e903a00364032802de02870255022401d9018e015d0138010600d400a2007000320000))) else (if page < 11 then (if page < 10 then (0x2f808003e81d00b603b00ec700b803c010007402800bf907383601a00cf06482233c1920a604b0238110087a401a00b005002481180117e04001fc0f4076037017af808003e81e80e806c01e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c00825006801c00a404c0240045e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d025003220050010004401c00c0045f810007f03d01b80bc03e8f017807c01f00d005801d1e02f008003e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b806002f015009801d7004001c40dc06c0340142e008003881b80d00500185c010007103701b00a00309701b807c03001780a801d1002800c004001100700323005801c008003201600a47007802000e806802800cc505e028013a09a042db82bc1520a40488222000fd07a037019a0adf406e03601aa0c404a6e02f014009d04d02537017809d04d0250119800bf05d02d815c09efe06002fc1740b604f4600b002000c80580110107e03e01e00e00605e028013a09a04a0232020fe07e03c01c00c0fe07803bc1d40e605770030014209e04c0243801800a104f02701315c09e048023c114086c40520250118088042f803001620ae0540243a01700a90530290111d00b805802a4148088f607703a01ce0c60537d03b81d80eb06502abc01800b105702b0151b00d00648318188088ec06e034019a0ca0467c83d81e80e806c02e3fc1f40f6077037817d0007f83e81ec0ee06f7e83e81e80ec06e02f2000ff07d03d81dc0bee006c83581a80c804c4a00d003001480980117804001e40ec06802c6802c012208e0460223a01b00d00648310111d00d8068032418c088,0x13ce1377132012ca1274121d11c6116f111810c1106a10130fbc0f650f0e0eb70e600e090db20d5b0d040cad0c560bff0ba80b510afa0aa30a4c0a0309ba0970092708de0895084c080307b9076f072606dc0693064a060105b8056f052604dd0494044b040203b90370032702de0295024b020201b8016f012500db009200490000) else (0x76a381f603141780ad05502175881680ac054ff07e83e41b00b7be02000fa0710358170077fe0e106e03601a00a0e046af03c81680b20199401c40ca03801800a4011ac41ae05a02a6b10b0035010006102a013c09a02000ee3605b02b806c02ecbe0c80246890660132fc02b00597e0150028db60da02d63405b00db1a02b805dac41ac0d402b0152fd02b015002c01471006002f014808003e019005ff83f41f20dc05df0235781680ac054e046c306a81680adf80f007503901780b005682a81492e03f81ac07c03001780a801dc20bc04e826812808ce2833410b28038819c06e03001480923807d02a80ec04001f00ecb809e03e01800bc0540269401c40ca03801800a404d1802c00dc04001f00c80223804d01e008003a01a00a4a40ec06e034019c08c026b081e80dc06c03581280556103d01780b805b025006afc07f03b01c40c204f01f7402e01600a9052021fb015e0ad0520274123760b0056829012208bbc02000f207303400e3b01780ad0548244119ce0b805802a4148088bc01f40f206102480a63405a00f007003600aff07e83e41d00b7ec05d82bc15a0a9ff07e83e419a0bbfe07b83981ac0b6ea05d02b815608ae605b02b814e086da04f027013608ad605b027812e086d404e026012a084fc07c03d41c80d4e2033c09f1e03f813c07c02000f80680236004001c40c205e026808003b6004001840bc04f02480800333a05d01fc0b603e01d80c803b1802480e004001900b00523807d030811404001d002c600c205701b8080032014,0x11a3118b1142111010d4107d10340fe80f910f5f0edf0ea00e7b0e560e310e0c0de70dc20d9d0d5e0d1f0cbb0c7f0c400c010b910b2d0ae40ac10a6a0a1309bc0965090e08b70860080907b2075b071206c90680063605ed05a4055a051004d40498045c042003e403a8036c033002f402b80295023101cd0169010500ae00570000)) else (if page < 12 then (0x7e835413a09a048eb12aa04781a805e02a00f804001f00e8038009d58e0617c0bc01f40f207603880ec071550220084028013c08a03001000440110007103701a009a03e01800bc04c00ee201d8070030017809804001f00b003ba01a007803801900c00520260120052000fa07a038819407803801800a404d0007f038819c0bc05001f00c005e00e8003881940a004d01c00c00520268003f81c40d605e02800f806002b8801c40c2030010004401c0088003e81d00b603e01d80a803bac41a807f03d81e40ee06402a4b807c03b01800bc04c011005c780bc03e01d808003e01d0074001f40c205e028007403200cfa07403881840bc04d01e00823c05e01d808003e0160075e010007d03c819c06e029d806402e01500a004c8250120084eac71707503980e206f027eb1030817c0a804fff07e83e41ec0c905c7101f2091bf02000fe071033817807c037d620f00384a023803c01c00c00520260100074034005dc05e0274134094048cb80e206b01f00ec06002f0136b103501980c92e03881b807c03701780a401d0007103701b00d003701780a40498e0ae054029eaa00a403200a004f57358eb1011eb1009f5638185f010007d03881980b803beac70303e81c40da066a0038018008003201600a004401c008f907382dc1600a90527100fa05501c009004001f00ede02b41540a904882331a02b8150037013f7039c1bc0d7068033c19404eaa802900880280139a0bc05802b41540a4cd06482b4132085f907383201600a90520260120084ee05d82c015e0ad04f823a3005702480dc0400190047d03781b80db06502ec13f8d01d80bb01700b0051f20c905802a4148099aa8110027813406002000c8047e41ce0be05d82dc12c036e7c6edeac7032aa04b80dc06401f00c005e0290070012aa013c02200f00276a35781a80cc064bb050027412808c045c400a0030010004401c00588014009e0300148080022007,0x160f15d3153914b9143913bc133e12c2124511c8115810e8108410210fbb0f570ef30e900e2e0dd70d800d100cb70c780c2f0c0c0ba80b830af80aaf0a4b0a1909b50945091608d708bf08a7088f081c07d00754070b06a7065e061f05bc057d053404f80488043203db0385033902f0028a0234021c01820143010400bb00640000) else (0x32f871410b97c38a0e5fa05f02ec15409a01d65f0e28357588580100079030815009e04901068833418a0bc05802b41499a0cb06282f01600ad05268832418a0b805802a4149d00b805802b41520888801c40a002900f806402200e8801c40a0029010006402200e8e017004001d00d00332f87140cb55038811e01780ac04001f0025b82000f206501e00dc0640300148053400f806e03001780a80520240075d82c015a0aa05202332f8314098048022d5402780bc01e004b802000e20650280114061f20e705f02dc1640a901b75638185c010007d03881b80a0030014f403981700b605802b81520a4c505c02d81600ae0548216000f907a03c01b00c806282e01510007c83c01c80cc06403141700a804275638183981c8066032702357955038806101800bc05201f00cf5638185f810007f03b01900bc03b017ee02f00f806002f013008003e01600747c0e803c01900c405202000c80580290007903b01d00d003e01b80c804c016bc046016e08003c81a00b00370100067811abcaa81c4094818405e01f00ef02357955038812f03080bc03e01ded46af0b802000fa0710278124061c40bc046010007903080800320088003c81d80e806801800a404c024aa807d038813406001d00c8047c81c40c205e02480800320088003c81c409203001480800337c08e02000fa05b01d808003bf40e206e03401840bc04d0105c0100071033814005e0299401c409203701780a40232803400dc06002f01480925004901b80c005e0290124780fe04f017808003e01abe01f40f40710308137ac19a0b005682901171802b8124040019003fc835c19e0c905b827fe41ae0bb05b827c06d2803c81940600290135f010007d03d015403bf20c90548298148088ff075833c19a0bb056fc83941520a60445d204e0240038010ba4098048006002174813c09800f0062e9027013001c00c7c835414009904b73f07e03c00f8070,0x160215dd15b8156f154a14d71481142b13d5138c132812c4127a125511ef1172110310ba107b103c0fe50f8f0f0f0eac0e560de50d670d1b0c9b0c1b0b9f0b210aa40a2609b3094008cd085c07ec0786072406c1065d05fb05a4054d04f6049f044803fe03b5036b032202d9028f024501fc01b30177013800f900ba007b003f0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x17004001c40d604f02680c25c06e01f00bc0540290074400a002f014808002200e00458010006102f01600a001db802000e206e0360140053780ba05802b815a0a4046022a5c06702780f806002f014803bfc1fa0f9076037015b97c38a06a033710100079034016005202000c8050011fe0cf05f02c015e0aa048eaf07001a80cc0640306d82f014009d04a02337816e0a004f826811dac42c00dd06b027410005e02c01435881c40d406902280a6000e206e03401340700300148098049ca0c505e02c015a0aacbe1c502d015af808003e81c40ca05c01e4001c40dc06802800e006002901300923804d01d808003a01a00cf141ec0b805b82c814c096e060f00387e83b01aa0d00668324119c0c0e406a03301932418a0b805802b41520a68e015408a03b010007c03b1e02f00dc05e02000f806401d0007f83e41e80e706c0327ab1c0caa812e037019007c03701800bc01c004e205e40d00300148080032008e2037813e09a04b023b880fa05f02f011e08bcbe1c502aff03e41ea0c0008f101fe0bfcbe1c50660322000ff07c83d01b00b7ba0090037014009e03e01b80bc05202000cdd00480042e8026003174013c01eba009c00e7f03f01f20c0008dd02d3808ae916a40457e02500a804c02400f2071018009b641aa0bc05c02c8149b00b8050027c132094043dc010007103701940a0030d62073dc05e027c13a0990467e83b01b60d006783341198d016c0ae03f80fe000fd07a033415a09d8003081780b805001e008003a01a00a58010006102e016009e020e046af02f815009e01f8f018409e03e010007c03400ebf40ac05401c4062011be02000fa074036013403b6004001840bc05c02800675c1920b8050027c132088,0x13c5136e131712b3125c120511a2113e10f510c310450fef0fa30f5a0f110e9e0e520dd50d8c0d5a0d030c860c2f0bd80bb30b5d0b1e0ac80a710a0d09b6091c08b8086e082407ff07c307a0076e072406970672064d0628060305c705a2057d050a04c1046b041403fc03b3035d031e02d40257020001b40150010400ad00560000) else (if page < 15 then (0x11c02e00ec03e01d00cf8030015c0a804800c7f41b60a004f82741290007f83f41e80db04eee02b414009d04a0247341760b005682901171c03e813403a019008c7007601d00c80440171c030816c07601d00cff83f41f20eb056fe833413a099048fe836c13e09d04cf3f07c03c00f0070eac7032aa05f823c0e404202000fe06402b813c07c02000f8013ab1c0caa812e038819007c03b01800bc01c004eac7032aa04b80dc06401f00bc0520110024780bc037010007c03400e8003c81d80c205e0280080032016e200fc05f7e0aa81c4048809400b9a0bc05802b41540a98003081780b8050010007403400cfd06682b4152091e806c034019e0c905482281097809402000f206701b80c0053c40bc046010007903401840400198c018409202000c805800f0007903401840bc050010006402d74013c0900308087a01b00d006783241320878003f41d60db066fc83d81ca0d806282e32e87141fc0cc06402100e206fe4066032018a0b80500264110084cbe1c50bf02000fe04f01f00ef781ae0a004f827011c08a04265f0e2834419e091cbe1c506782c015a0a0048f5836c17c0bb04580ebb819e0be05802bc14c084d805c0280132094046822ae8026006e02200b8028009920910450226e80270130061010e802b41520a0048823b8a0f907583501760b7056827f6d83680af5a091046821b1415209104502273c13e08f0424001fe0e406a033c17c0b7c905482281139e0910478213b817c0af05682a411c084cf057823c109140860426b10bf02000fe06e03201780a803e01be5f0e280172f87141f20b705802b4152099f0068030015c0a8050024411c088de06d82dc14009f047022f58974013c084027803c009ac438a0f9030817c0a9fe0fa07c83b81bc0be,0x143d13f313aa1361131712ce1285123b11f111a7116b112f10f310b40fe60f4c0ebf0e680df80dd50d890d400cd00c940c310bcd0b5c0b050a950a560a0009c3097a091408a4083e07db079c074306fa06a4064e05f505c60587053e04da04b50486044a041b03c403950366031002e102bf023f021a01b4014400ee009500490000) else (0x174013c09801b805f8419209904b02479418a0bc05802b4119da8d5e0f00387e833417809d04d0264119dc0e8073835c18c0b7057e5d0e283940abc80cf05f02dc1600af0425d204e02601200150087f839019e0af056827c122084e2833413e091018e5d0e283581a806102c8130033d00b00548298111f20f607a03a01b00a9ec05802b415408cf006002b81580a8018dd008c027013003801000580119a09f04e8247b51d04d5fbc0d6050027c13a098047022fa01bb4100071032014009a03e01b80bc05200ed6255408f02100a804f01f00dc04001f0024e81dc0ec075832817403e01e00ec06e01ae046af2aa04780c205401b80bc04001f0027903881b00c205e02800c005202000cc001fc0dc06102c815c09e03e00f8047701840bc03701800bc05201f00c803b7017806e03001780a404001f00c803aaa0460060029013008003201600a002b7014007c03701780a4040019008803a320bb03700ec06002f010007c02c00ec205e02680f807601f00e804401d0007d03d01840bc05001d807c03b7c08e02000fa06c026808003a00c80030817809e04901800bc032011d005b827413209104702201097e04001fc0e205702780f806f9e0cd06583141400990488212000ff07e83b81c80de06a02fa000ff07c83b81c80de06a02fbe81c40c205e026808003a00ce204740d00300148080032008fe07a03b01c40c205c02780833c1920c706282bc15a091b802000e206702781240617804001f40f2049014806630037014808003e019002c700fa0610100074034014e283fc1d60be05d82c815b0007f83f41c80d406782fb8a13a03e81ac076037017ef02ec16e0a004f82381092e038813c06e02f014807f8801f00e806402200e00471025c06b01780a403e011e201d805e02900f8064023c407e83b01b80ad04d82330014809804001900b0017bc1ce0b805802ac1520a4f906b832413e099048ff83f41f20e706c03275783800f205a02c8067b01760b005782b4149b80cd0568274134094,0x170116c21686163d160b15b5155f152d14d7148b142813eb13851349130012c4127b121511e611c1115e10c410370fac0f1f0ea30e260daa0d2e0cae0c320bb40b450ad50a6409f40991092d08ca0866080207a0073c06da0684062d05d6057f052804d1047a042303cd0376031f02c80271021a01c60170012700de009200490000))) else (if page < 17 then (0x35019e0be050027c132084ff07d03d81c80d406782fb0017c0b7050027c133c40708274133a80cf05f02dc14009f04272033c17c0bb05802bc109fa0ed07302b6e8071003c01c00872033c17c0af055029813fc407e83981600ad0467032e815540d40660326e03581760a004e82339819a0bc05682a4123c4070827c13bf20da06c8267fc1fa0f907703901bc0d406682fc133dc0e405f02c015e0a904702135019e0be050027c13a084ea07202dc1520a7eae072ff06f835019ffe0df06a027e000f907b03a81b00a9ff077839019fde0e406782bf7c1a80cf04fed03581a9d40e607271027406d03580f8035f20ea07482a78018009e04c0240043c4019f6839ff101fe0fd07a833c15b760b0056828013a091045dd82c015e0ad04e82178419e0b00568264123fa0e607202ec1600ad052702357955038816103080a403a019fd07d03d01b80cd05e02b65003701800bc0520150045f010007d03d01e409a03cd6216004001fc0c205e02d0140040019e200f7f41d40e605e02c015a0aac005e027813a09a04c025012008ce20274132091ff07e83d01d80dc05e02eee8155038811802c00e005e02000c805801f74038806101080675785c01f008003881b809e04d01800a7fc1a80cf05b828013e084d6255409701b80c804f01f00dc06002f0027f83bc19e031c680ae05401c40638d8ba20ae05401c4063bc0cf05f02dc13e09a0450213f41d80e505d02c015c0adba00d406782f814008400f0072000f907b03a01b18409e03e01b80c003e01900880232c1780b00568290117c507282f01700b005682a72418e0c505c02c015a0a9,0x129a124411ee11a51175111f10c9109a105b10050fbb0f6f0f260edd0ead0e7e0e010d9e0d480d0c0cf40cc50c960c4c0c1d0bee0bbf0b9d0b7b0b310b020ab90aa30a8b0a4109eb09a2095909030890083a07e3078c070c06f606a00630060005aa051d04de045e0408037b034c030d02c1025e020801a2016500f600ad00560000) else (if page < 18 then (0x2800c0052026010006402a0110077142000fd07c839c1ae0bb05bc001f20e706b8326aa04400a004f02280c004e02000e804401d0007c83d01ce0e0067831c18b0007c83d01ce0b7054eaf2e815541c0060d625d009702780dc06401b80c005e00e0026802c013a09904882381099e0c905b829813208e043f2035019e0c5058028013a091ee07203841a80cf066823809dac42c008003f81ec0c205e02800800339e0c50580280122085bf0118054027013009001c005b8a0d5042e5d066032018a055022eaf2e815f8aaa06a0330192f011804001e40ec04902280800339781800b603f80fc03fac40fa06102e815808b1802b811c07002000c8053e41a80bc05b828013a0990467141d40b7057829c1157e04001fc0d605e02780f80777c0bc05d82c815a09d04580eb8817809402000f2071014805f441920c505802a414dc08d5e0e002f815003f1801b808003e01900a0022e807101f20e10604001840bc05c02800f807601f00e805bb51abc38812e09401c405e0290047102f011804001e40c202501000674385801f00cc04001840bc05001000772e87141980c8032d54094046006e03001480980400190056282f01740b005702b410bac42fc17807f03c01c008003c819007c037e406a034419e0c50488212e807101c201e00e6b12e815575884700c205901d8074033abcba055507001e40b2019e204e80fa06b01f0068017abc1f007103501a40cc029afc1c408f00bc05602000f80380098a09d048823410dbc0d405f028013e09d0470213ab1c0cbf455409702b015006e03200f806002f0070013901a80d006783141600a004c8246d4024009e02f009003c00997438a085032eb109b02d80b405902280f8070037019554027807c01e004e406782f81600af04200e806c02ce406782f81600af05682139019e0bb05802bc13e084e203fc1fa0f9c6c5d1072033c17c08e04200b8058028ff072035019e0c9048821009df20e406f034019e0cd05802b415208e045fe83e41c80af05682a7fc1fa0f9072035019e0be,0x175a16eb1687164a15bd1559150f14d0144313ed1397133412d11251120811a2117f113310da1069101d0fd10f7a0f170ecd0e690e060da20d590d0d0cb60c770bfa0b870b160a960a5709d7098108f4089e085f083a07e10788073106d80665062905c6051204a2044904170397035802e80292023c020c018c0129009f00560000) else (0x72035019e0c505802a4140091e7e17c07e03e01e008003d01c00b803c8003fc1f20e506282dffc1a80cf05d828013e084ff07083541a00c50506b12e8047823009e04c021009e04501f00e006e020ed61c507f83c01c80cf05f02f015807c03c72033c16e0b0057827c109fe0e406782dc1600af0426af070017c0a804f00fdf807c839c16e0b005680a23c06102780f805e02000f806b58847823806102280f807602000f807401d0007f83901a80cf05d827f2e974038a11e04e017807c02000f806401d97438a0e002f813c03f8a0bb05b82b4152091d625d008f01580a804f01f008003e01d0024001fe0e406a033c1760b78003e41920c50500264128091f0068030015c0ac050024411c08cdc06682b414009d04a7203781ba0cf066831818a0af0427c83241520a004c82537018a0bc050027410bc4070835014009f0475d00e203840aa015e204700b602000e804400bc404001e40920290100067880ff07e838415bd80bb05802b4122086b70500264128091043f020e2038018009e04880878415a09e04a8244052021990488228113b80d003e01800bc0520260070023401600ad050026412208ee106a82dc14009904b71415a091010dd004f02700c2021ba009e04c01840439e0c505802b414009d048f383601a00cf06482a4111ca0c505802a4132091e506282dc1600af054f141fe0ee05d82c015e0adcba1c5066032000bd00c505c02c0152085ff07e03e81e00ee07003781800be05bef02dc14009f04e82381178d826c0b605702b015003e01c00c8058016e205f00fa07903080a403bc408003fc1c80cf04feb10bc02000f207103401840b4037014fc83d81e80d806482a7fc1c80d4068033c19208e0277100c202100fdd00e20244038018ba01c407082400437e01500980480027841b40d9064fc83dc1c80de06d833c17c0bb05b827c10803aff07203781b20d4068033c1980c5050027012208ecba1c506603200d4066,0x164b15e81568151e14c8147f13d8134b12f5129f125311fa1196110910b210250fd90f900f030eac0e480dd80d8f0d1f0cd60c8d0c430c040bad0b560b190ad00a870a2e09d809a9093a08e4089b086b082c07ed0797074106f806af0658061905d0055304fd0470041903cf034f030602a30273023401f501b6018700f0004c0000)))) else (if page < 22 then (if page < 20 then (0xba01c407080840230007c83d81aa099e805682a4132091bb05782b4122085fa07a03881840bc04d0104001fe0fa077035019e0b7fe07d03080ec03e01dcba5540e2844010a04f01800a4040011d805b8264128088043e5d0e285801c0080030815409e020f906c027c13a09904465d0e284781c004f01f00bc04001f00d55408f017808a03e010007c01c00d004fe835019e0c904f8274132084aa811e02f00ec06e02000f80440090007f83f41ca0c505deb10b004041fe0e0040014009e04501000772e87142e00ff06a82ec10007102780c3841800be05b827c133974aa8110066032009e030010007402200ed6265d2e807141ca080030817809e0300100074023974aa81c5088021409e0300100074023ac4ba011e08802780c204f02280f806002000e80472e871410a04c0245f80e283fc19e0af04f80c4058028cba1c506a8130091c0cc6c5f90bf03901c00bf057827c100072032015009e03e01dff833c16e09f04d0264109c508003f41ca0e005e02738a10007f83f41dc0de05b82bf589748aaa09800c6b10b003f01c0080028013c08a02000ee7831416e0af05682a41339e0c505b82c015e0a904fdf809402b414a037017804401174038811e04f024407c02000c005801d74038811e04f02440bc03e010006002dac4cba5540e284781a80cc064017807c02000f807401dc506f033c1760b7056827c134084eac7032fd155025c0ac054019009e03e01800bc0099e0c505802b413e09d048e5d2aa071423c08502780f804001f00ed540e282f81760b7056821003e01d00d8012e815540e7ac42380e002b015007601d00cf101c20cf04f8246f008003c81d80e2057024f083681920b704c8247f41aa0bb04e82441173a035816c07c03c01d80bc0358d023c0ae04f027013004f01f00ec06e020d106683141600af056822fab1c0caa812e037019007c03001780a403e004e406782f815e0ad0488213fc1c80cf05d82c015e084e284781c00d505c026411004f01f008003e00ebf00ec057829012202c00e65d2e807142c00f80700278130080030814009e020e406a033c18a0af0568280123d58e0665d0b8033019008003e81c40c804f0185c010007d03881b809e04d01872035019e0c505782a4140091d625d008f027813005402780f80760200076b10b002000c2058028013c08a020,0x1aa81a691a2c19f019b4195f190818c0184017f71784173b16bb163b15d81565151b148e140e13c5133812911211116a112b10b810790fab0f550efe0e9a0e5b0ddb0d850d2f0cc90c490bc90b150aa409fd09a70927089a0875080f07d2077b073206e9068505f805a2050804b2045c03c4036b02c4026101c70163010000730000) else (if page < 21 then (0x3ab1c0c25c07103200ec06e030017803aaa04b825006501d80dc06002f0148047579740afc55508c03800f202000cc001840bc05002680f003a0190067141fe0d006783341760b704c823b880ff07203841a00cf0648238109c507c83a81c80be05b82c815e08ad6216004001fc0c20500268080033ac42e207f03c81c40dc06101f00dfab1c0c2f807d03881980c203b00eff03e81840a004f01d80bc04001db805002680ec06002f00f8074023c40c204d01d80c005201d00c8046aa04400e2061014808003e011006702357955038812f03080a403a019f205701f00dc06402600c805001100071036013c07c030017809802355029006802c013c0920110050013588580100061027812408a02000eeb10b002000f2071030817809a020f907702bc15a0a904e823810997c38a17004001f40e206401865d2e8071413801f00d806402fbc0ad04f82741340990470213081780ae05002680dc03a0198003fc1f20ee072035015e09faa81c409780c005201d00c8047811abc38811e030815003e00ee406a033c18a0b00568280123c507803301900c005702b0063f40e204f02480bc0520260047f83f41f20ee06f035c18a0a9ed60ff07e83e81f20ee06f02b7701b00ad054827c13a099dc06c02e015a09f04e8266c0080030813c09a01f00ec001fe0ee072035016e09fe283f419e0af05682a41332803c81c406e02f01480935019e0bb057828013e099ff06782bc14009f04200c78415a09e04881f0052021e406782f815e0a90488213fc1c80b705802bc11c084fd067827c13a0990430212f008003e81e40ec071014fc83b815e0ad054823810f0007f83b81c80de05d82de000fe07c835418a0b6054f3839019e0af05682a4117dac3880ff07e82b4062020c505e02e814009e04e8217701780a403e0190088033fc1f20be05b82c812c036e2038010007103000bc03fc20c905802b413e091ed61c4070833c0fc07ce106482e0132094048e7832416e0af04c821f001380980480184043c4070028413c09c04c6c02a414009904a0247e41ae0a004f8264129d00bb05c02b4152091,0x181217921712169f162f15be154d14dc146913f61383131412a5123611c3115010e110710ffe0f8b0f180eb50e4f0de90d860d240cc00c5a0bf40b910b2d0acb0a680a0209ac095608ff08a8085107fa07a4074e06f806a2064c05f6059f054904f2049b044503ec0396034202ec0295024c020001b7016e012500db009200490000) else (0x6b132f07142c20e406002e816c08003f81e40c37e438a17e06002e816c08003feb132f955038a14e08802100fe05e028013c060020008f5632f955038a12f07202000fe06102780bc04001fb0047810007f030816c0a004f017808003f97caa811006282000c205e027811406002000e804401db6c2c20e006f03001760b7050827c13809004702000fe07d0308080021ac4c6a5540e284b81a80c0050027c13a09904201b80c80300178038009ac4cbe5d00880314138080030817809e045018008002200efd06a831413e09d04668832e97402c00fd06a033c13e09d04202000fe079030813c040011e203e01e00c005401e0063e00c806001840a2011e2033c15a0a004f8277a01c08d5e1c40bc02000fa07903080f804001f00cdd00e205e413a07903080c005e0290100046e8071018009f00c0042bf155038806802f00f8070030014809004001f00e8028009c08d5e1c40bc0470100079030808003e01d00676a35797e038817805682000f207103080f806002f010007c03b55022006102780c00520200088032aa007402200d0035d006002f816e09f04e0084023f20ee06782bc15a0a904e82134485c019808003c81c40c804f0187101fe0fd07c03c01c80e0067830013e09de203fc1fa0e406a033c13bd80bc05782b414808cd5e1c409704a01f007103300c005e0290126af0e205f02f00fc07c03c00e0061ae053827812008f0457703781a00cf06502b813c090045013bfc1fa0f907603a01b00bfff07e83e41d80bbeac7030b802000e2068028013c08a030bf01c507e833c15e02c0140063fc1b60be05d82c813a03aff07e83e41b80d806282f017155022005002781140600200088023811abc38816008f02000c2050027808003e011ff07c03d81e00ee07203801bc0c005f02ec16ffe0cf06282ec14009f04ec001fe0fd06a831414009e04efc83681a80b704c82501110007f83d81c80cf06682f81760b704e8230077740aaa1c40b004e810006102d814007c020fd06682b413a09a04a68832e87101f20d504e81840a2011aa811e02f013c076037010007c009c08d5e5540e202000f206102e014007802f00f807781839010007f03901c40c805e028013c07c02f008f02357955023c05402780f804001f00c803800974038a110066032018004f018008003a0110076b132e85801980c804001fc0c20540280080033d58e06554097019009e03e01d80c005e004cba170066032010007903881b809e04501865f0b0031410007f030814009e04501000675019e0c705b028013e09d04c0238109ac42fc0e404001fc0c805402780f806fac42fc0d404001fc0f206402a013c07dc08d5e16004001840a004f010007403355023c084030813c07c03b00f8064009c80d4067833018a0a00488230114084e0617e04001fc0dc06402f00f8076037,0x20371f9d1f371e831ddc1d511c9d1bb51acd1a0c19c318e81891184817fe175716ca167e15bd1523145513e213a3133d12da126711dc1185113c10af103c0ff30f760f200ee40e640dfe0da80d450cd20c380ba10b4b0ae70a9109f9096c092308b0083d079606ef065505bb052104940407037a02fd027d01fd017d00fd00800000))) else (if page < 24 then (if page < 23 then (0x38a0c004c0214031980c806002e8075c506763706065e31a83032e03038a04ec6a0c005d00eb2f030017403ac005b02b006c02cc005b02b806c02ec005d02b007402cc005d02b807402efc06001f0047e00c0038008fc01c00c003801830013809800e00630013c09c00f0073f01e00c003e01c3e01e00c003c01c3f01f00c003e01e3e01c00c003c0183001500980140063301800ac02600b3201800ac02400b3c01800980380063301800980260063201800980240063c01900c003801230015809c0160073c018009c0380073c01980c00380133301800ae02600bb0015009c01400730013809000e00430017409001d00430013c09000f0043301800900260043c018009003800430015009001400430013009000c0043301900c002601230015809001600430015809801600630015809e016007b001580a801600a30015c0ac01700b30015c0a801700a30015c09801700632f95502200c50278114060029010007c022004ba00bb05b827812208403080871a87141800ba04001fc0f206101f0083400f807003001780a404601f008f02357871010007d03c815009e02f013008003e01de202000fa079030808003a019e204d80f205701f0098033978ba05540e2038418009e04802000fa07401780a4040011bf05d02aa071025c08003e81d005e029010007c023740aa81c4094827013002901000740340110057023579740aa81c409701f80fa07803080c005e029010007c023c08d5e5d02aa071025c08003c818409c03001780a404001f008e5e0e203f01f00e4060026410007c03080c005e029010007c023c08d5e1c409704a410007903080e006002f010007c023ac4cbc0e406002d810007f03201780a804f010007c022004,0x13d61399135d1347132f130a12f212dc12aa1278123c120011c411881159112a10ee10b21076103a0ffe0fc20f860f4a0f0e0ed20e960e5a0e1e0de20da60d6a0d2e0cf20cb60c7a0c3e0c020bc60b8a0b4e0b120ad60a9a0a5e0a2209e609aa096e09320898083207b20743069c063805e10520047903df03110243017500c10000) else (0x1d58e0617004001c40d8064030813c061e20c0ba05540e200c005e029010007c03a019aa814e08803301900c004201b80bc04f02280c00400110070034012004e283e41ca0c004f02040c20300178080023d58e0655403201840a004f02280ec06002f010007c02200e00271425c0e506002fc13e06e01800bc01d55022006102780c005202000e8046e8155038809e04e02600e804f01c00bc053b00b704c825011e087de05d82dc14009f048821eaa07100ec03801800bc05202000f80678802f00f80740320110047083781760b704f8244109c407a02b4132085aa81c40978178060029013008003e011be81d00d80680328134092029cbc1c406002440c2021e283b81c80d4068027c12208401880871a058416c0ae05401b808a03e0186b1357955038a12f07002140c205401f00e004001f00c803b2f87141fc0fc070020007c020fe06002d813c03f017d5408c02000fa06102f014007e029010007c03a019ba00a10488078039c507f83b81c80e006a03401980be05d82dc138099047021358997caa80f8062821010007903081500a004f02280f806e02000f8012000ff07b03b81bc0c005b02b813d97c38a0fe07c03901c00d404000f8041fc0c0057027807e037cba1c508003e41aa0b703f6b10b003301900c004001f40c205e028008358997438a16004282000fa06102f0140041ac4cbe16006282000fa06102f014008a020d625d00e2844013809802800c0040011cbc0c005d02d807e01f88013c09a02000e804401c008cbe5540e2844006002000f806402397caa814e088031410806e02f013c08a030010004401c004ee072033c16e0b005782a810910028011404001100700175897e423c0c005d02d80a804f010007c01d974ba01c50b0838013c03e01800bc040011ba011c06f02f814209f04c82380c204d008eb132e98d038a11005f02b815009f04802100a004c010004401dac42c00f804001f40c2050027811404174038a0ff057827c038018d406482dc15a0a004e8264109da8aaa0c0cbc1c40600070030010dda0f807803000ee070035019006f5541800900087e03c01800ae03e00c4053800ae04e02400e203100e7141ca0c0002e5e0e2030013801ce820f006001c32f0300120010aaa0fc06001f2aa83c0180070aaa0c005400a2aa830015c02eaaa0c004e0072aa830013c01e,0x1ac51a451a3019b018c8183d176f16f1167e15f115a8155214d2147b142513e81368130412b8123a11c7110610a010570fb00f710eb20dca0d590cd90c900c370baa0b1d0a900a1009c4096008ed082c07c9077206e5065805cb04fd047d042403c1039c035002dd02ab025501ff01cf0190015e012c00fa00c80096006400320000)) else (if page < 25 then (0x1bc0d4067830017c0a004f8210074036e283001600ae05682a413a08403f80fc05c01fcbe1c504001fc07601f00e804758997c38a0ee07203001740b605802bc15a0a804f026012008402800b805001f0077a02ec16e0ad0548253b81c80de06a034019e0c505802bc15a0a904c821358955038a0e406a02f81780bb05b82b413c09c042015006c01f00c805c009fa0e406a034018a0b705802b41520910476b107c835017c0b7059015006c01f00c805f9019e0c005802b412008403f80fc03e010e203401900c706002b414009804882381099783880e1060027813002c01080432f955038a11e02f00f804001f00cf0307202000fe07203881900bc05002780bc03e011d6265f2e805382200c504f02100dc05402781140600200088038009ac4cbe1c50a7044018009e04e0260060011d6265f0b8031410007903881b809e0450187101fe0e4070835019e0cc05682641220840275d00e2047813c09c04c00f804000eff070834019a0c905d82b414009de203fc1c80e106a033c14009d048821758830005b7401fa0f906a027c0c2021008dd02aa03301900c004f024010807103701840bc04f02280ec06e0300088012aa05c41980c806002100dc05e028013c08a0300100044009fa0cf054828013e09d04c82135897e438a17e07c83901800af04001fc0c805e02a00fafc830017e09f01d00dae803f41f20d404f8264120061010df90e285f81fa0f9072030015e08003f80fc03fac4bf21c50bf03f41f20e406002bc10007f02f00fb5885f825c07f03881900c204f01f00c005e00ec6a1c50bf030017e0af04f82000ff8009e048013c01e004ff07e83e41c80d406002d8133cb4d620ff07e83e41dc0e006b835019e05401f00f007602f00e8067fc1fa0f907703781a80c50548276000ff07e83e41c80d40678300133ac42fc12e04001fc0e2064030817809e030017807f58997438a16006a82000c205e0280080033ac4cba1c50b00354100071030808003b9781800ba05b013c03e01d00ceb132f85801a80c504001840a804f022808003bac4cba5d00e285801a809804001840a001dd6265d0e2858010a080030808003e01dd626340e285801f20e406e036c1760af04f02000ec07103080c004001dd625d008f035013c08402f015009e03e0100074009dacc681c50bf039017e0bb05802bc108080038815ffc1c80de068033c1600af056027c122084ba01c5072035016009100f0073b583b81c80d4057827c102071030fc83b81c80d4068033c18a09d04c8244109ac4cbe6362fc87142f00fd06a034014009d04c824411c08804201e40e2061014e5f0e285f810007f01d807f58997c2c00c503c81c40c806102a013c08a0300107f83f41f20e4070035019e0c50578274122084e284401800ae02800c00400110066b132f974038a11004800c004001deac70332e87142e00e504001f40e20640186b131a07142fc0d4050027c10808003f81e40c805401ddf907f830017e0af027807c03a019cbc0fd07583000fe03f00feb12e8047813c098042015009e03e0100074009ac4aa811e04201fc0a804f01b808003e004,0x237522f8226021fa20eb20a21ffe1f091e7f1df21d681cdd1c6a1bf71b501a7519e8195b18c3185017e01762173d16d715e2152114be140a13be134b12b1120a117010fd10b410510f760f060e950dee0d610ce10c7b0be10b540ad409ec0945089e081407ae073b06b105af055604af041803a7033402a701f301800127008d0000) else (0x6b132f96a038a14e09704601f00e807003781a80cf06483001780b005702b415209f04e824011c08c04202000f207103701840bc050027812804001900800130015c09804801c4062018f0066032418a0b005702b415209f04e82675899782e00c906002b815a09f04e81e4041ac41f00c806002b815bac41800ad04f82741220790106b107c030015c0ad04e6b12e8071429811c08c027013007903881840bc04d018808358997c1f00c806002b4138091d62170066830015a09f04881e75418a0a904f8264123ac41f00c005680875883fc1a80c0057827c13a090010ef03501920ad050027c13a0990470212e80260120061010e3405702400e2031cbc0c004e02400c2021d620f806002b413d74038a0ad04f0184043ac4cbc0c005702b413c03f018ff83f419a0af05682775885c01980c806002a0120079e283fc1c80c905782b413c09804882335885c023c0ff07203301900c005782b415009e04e82441000208f030016c0ae04c02400bc02000f804001d9781800ae04801c4063ac42e00c806002c415e0ad03ceb10b003e01900c004e00835885c01c80cc06002c415e0ad03ceb10b003e01980c004e00835884781a80c005d02b8120054010007c03a0100026b10a603f41c80c005d82c015a0a4048013403bac419a0c005802b413c09c048dd20e282b413c09c0308087588710181d58e0617004001f40e205002780c0053c407f83e41c80d406783275895502c206101f00ec03e01d008f5638185c01c808003c81c409a0300178047880ff07c839015c0ad04f8266aa07100f207103080c005e02900f8067880ff07e839019e0cd056f101fe0e405682ac132084e0665d09483e01980c804001c40c2037018008003fac4180060fd07603a81cc0cc05802bc15a0a404e0240109980a104d824011a084cbe1c507c83901900bb05802b41520980480213b81ce0de068033c1920bc05802b415208e0427f839019e0b005782b413e084,0x164f14561400137612e9129d123711eb112a10c4105e10150fd60f630ee60ea70e680e1c0ddd0d910d2b0ce20c7c0bfe0b300aa50a5909f3099a092708ce0827078d072706ce06a9062905d2055f04d2046e03ee039703400299027401dd019400fa00630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1650 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9181 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x20000000000000000000080000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000040000000400001000000010001014010820110016200a001501102024002400184000000000102010010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9182 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9182 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9182 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9182 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9182 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9182 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9182 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9182 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9182 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9182 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9182 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9182 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9182 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9182 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9182 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9182 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9182 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9182 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9182 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9182 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9182 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9182 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9182 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9182 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9182 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 50, refAt (1600+i.val)<9182 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1650) : refAt i<9182 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9182, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1650) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9182, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1650
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe386668038e198200e385fe8038e0b9600e386458038e088e00e382bf8038e07d200e380ad8038e193e00e385bd8038e05ae00e3816a8038e057a00e38071806be075a01af81d8806be08be01af80fa806be195201af8655806be111e01af8446806be190201af84b8806be054e01af81ef806be178e0afe8071c021c01c70ccd0071c330401c70bfd0071c172c01c70c8b0071c111c01c7057f0071c0fa401c7015b0071c327c01c70b7b0071c0af401c70cad0071c32bc01c700e300d7c01ac035f067d00d7c19fc035f067900d7c223c035f0c8100d7c0a9c178d006b8094801ae029e006b8657801ae17fa006b82e5801ae1916006b80ad801ae193e006b85bd801ae088e006b82bf801ae00d601af81d9806be0a9201af8446806be190201af84b8806be15fe03de8035c2ddc00d703d10035c32bc00d70c9f0035c2dec00d7018d0035c2ff400d705cb0035c322c00d7015b0035c2dcc00d702d70035c0b5400d702bd0035c315400d704470035c15fc00d705b90035c2dd400d708b90035c32e400d7042f0035c0a7400d709bd0035c2a4400d709cf0035c157c00d703df0035c22cc00d7006b00d7c2dbc035f052100d7c166c035f038b04274038e199a00e386568038e025200e3806f8038e029e00e380688038e01a600e382238038e0afe00e381f48038e010e00e386578038e198200e385fe8038e0b9600e386458038e02b600e3864f8038e16e600e3816b8038e05aa00e3815e8038e0b7200e385ba8038e19a200e386698038e117200e3846f8038e16ee00e382178038e0ba600e381e88038e152200e381e68038e0d5200e38071806be071601af80fc806be03f601af81c7806be0f0601af85b7806be035e024f80d18093e19aa024f85a58093e165a024f817c8093e05c2024f84d38093e11b6024f818381412035f0b7b00d7c111c035f057f00d7c28bc035f0c0901ef4038e16ee00e381e88038e079a00e383548038e191600e3864f8038e16e600e382e98038e025200e3806f8038e01a200e380698038e16f600e380c68038e17fa00e382e58038e02b600e3816b8038e057a00e385ba8038e109e00e382cd8038e16de00e38071806be11ca01af80d1806be16fe01af866a806be05f201af805f806be05c201af84d3806be13a201af8265806be060e09a28071c327c01c70b7b0071c063401c7084f0071c166c01c70bfd0071c172c01c70c8b0071c056c01c704470071c15fc01c707ed0071c25c401c70aff01ef4021e199a008786608021e17fa008782e58021e1916008782238021e0afe008781f48021e02b60087864f8021e16e6008780518021e16f60087816b8021e05aa0087815e8021e16ea0087866b8021e19b6008781d68021e08be008780fa8021e010e00e380888038e13da00e385d28038e130200e382e98038e07ba00e3805f8038e14b200e384f282d2a010f0cc10043c327c010f0b7b0043c336c010f045f0043c1c74010f03b10043c0eb4010f02ab0043c111c010f057f0043c0fa4010f0ccd0043c335c010f0cd90043c2ff4010f05cb0043c322c010f015b0043c2dcc010f00a30043c0b5c010f02d50043c16e4010f0cdd0043c0f5c010f06670043c1aec010f065d0043c2b3c010f05d30043c0a94010f077d0043c2964010f01290043c337c010f0ce10043c02fc010f00870071c05dc01c707190071c1c4401c701310071c192c01c700e300d7c1164035f074900d7c0a34035f013300d7c06b409f1013385b5804ce009e04548098c093c026301af03f34021e17fa008782e58021e088e008782bf8021e07d2008786608021e199a0087866b8021e19b20087864f8021e16e6008786458021e02b60087866d8021e19ba008781eb8021e075a008783338021e159e0087816b8021e054a008783be8021e19be008786708021e05560087816a8021e0cba0087835d8021e0ba60087852c8021e01c2008781a48021e0762008781fe8021e0b72008782178021e0e1a008785bd8021e03ea008784268021e08be0087838e8021e06ce008780518021e086e008782328021e053e008781638021e0732008782338021e07ea00878043804c60a7201318167804c619c601318027804c6170a013182c4804c6013201318099804c603360131813e804c607be0131809880c160bca0305836d80c16060a075c813ec0ec404fb0367013ec0d2404fb0437013ec119404fb0399013ec212404fb045f013ec2dec04fb02d7013ec214404fb0c83013ec19c404fb08c9013ec0ee404fb0397013ec09f40921013385bc804ce17fa013382e5804ce088e013382bf804ce07d20133864f804ce16e601338645804ce02b601338660804ce199a0133866b804ce19b60133866e804ce07ae013381d6804ce0cce01338567804ce19c601338027804ce0812013381e6804ce05560133816b804ce05aa0133832e804ce0762013381fe804ce0b72013381b3804ce054a0133866c804ce0efa013381a4804ce086e01338232804ce0732013381fa804ce010e01338163804ce0d76013382e9804ce14b201338217804ce053e0133829c804ce19be01338662804ce16f6013380fa804ce109a0133822f804ce0e3a01338149804ce052a0133815e804ce101601338153804ce178e01338556804ce16e20133837a804ce0266056f82b781f6219c70c9f0671c2dcc19c70cdb0671c0aac19c702d70671c0b5419c704470671c15fc19c703e90671c330419c70ccd0671c335c19c70cdd0671c197419c703b10671c199c19c703fd0671c16e419c703670671c2ff419c705cb0671c322c19c7015b0671c0f5c19c703ad0671c2b3c19c702a50671c336419c7077d0671c0d2419c704370671c119419c703990671c0fd419c700870671c10bc19c700a30671c0b1c19c704d50671c0b0c19c70cdf0671c338419c706bb0671c174c19c70a590671c038419c700d90671c034419c7070d0671c2dec19c701f50671c213419c7045f0671c1c7419c702bd0671c2de419c703d30671c0f3c19c705b70671c1a8c19c5) (ReplayFast.packedGroup 3 0x24f858c8093e171a024f857f8093e14b2024f81e88093e174a024f82b38093e079a024f857580f7200d704470035c15fc00d703e90035c330400d70ccd0035c038c00d70cd90035c021c00d70bfd0035c172c00d70c8b0035c056c00d70c9f0035c2dec00d702bd0035c32bc00d701af0035c01ac049f067d0127c19fc049f06790127c223c049f0c810127c0a9c178d01af81b3806be17fa01af82e5806be191601af80ad806be193e01af85b9806be014601af816a806be057a01af85ba806be13da01af84c0806be0cee01af82e9806be017e01af852c806be075201af85a4806be165a01af815c806be030a06968071c333401c70c9f0071c038c035f011100d7c32a4035f03ad06564038e010e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b81f4801ae1982006b8666801ae01c6006b866c801ae010e006b85fe801ae0b96006b8645801ae02b6006b864f801ae16e6006b8051801ae16f6006b816b801ae05aa006b815e801ae16ea006b80358093e075a024f81d88093e08be024f80fa8093e1956024f84478093e111a024f86408093e12e2024f81538093e07be024f85e38093e0196) (ReplayFast.packedGroup 0 0x6b8223801ae0afe))))
def a0 : List (Nat × Nat) := [(53,0x6b10b803e01800ad), (113,0x6b107c030015a09c), (152,0x1ce0c905802a4110087), (153,0x30016c0ae04801c406c031), (215,0x6b10b003201800ad04f82740f2020), (318,0x1c507f83f41f40de06482c015a0a904e826811c08c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc58149803160b7200c585fe803160b9600c582238031616e600c5833380316085e00c58386803160cfa00c585bc8031607a600c5820380316115a00c58645803160afe00c581f48031602b600c5816b8031605aa00c5832d80316018a00eb860e803ae054a00eb862f803ae020e00eb8361803ae0ec60c488062c327c018b0c550062c01ac018b05650062c0f44018b0b770062c1c34018b0b730062c2de4018b03d30062c101c018b08ad0062c196c018b00bb0062c0a5c018b00870062c16e4018b0bfd0062c172c018b04470062c199c018b042f0062c19e4018b067f0062c322c018b057f0062c0fa4018b015b0062c0b5c018b02d50062c2cac018b0cc70062c013c018b0c5f0062c041c15e100bb814b802ee010e00bb82dc802ee17fa00bb82e5802ee088e00bb864f802ee16e600bb862a802ee00d600bb82b2802ee07a200bb85bb802ee0cce00bb8217802ee0cf200bb833f802ee0cfa00bb85bc802ee07a600bb8203802ee191600bb82bf802ee07d200bb80ad802ee014600bb85bd802ee05ae00bb816a802ee0e8e00bb8497802ee116200bb838b802ee11d600bb8152802ee18be00bb8086802ee025600bb80a0802ee017600c580e4803160ab200c580768031601d600c581558031602d200c5832e80316182e00c583dc8031608fa00c581ee8031616da00c581438031601ee00c5830f80316018a0171848a805c6061e04e48075c021c01d70c550075c01ac01d705650075c0f4401d70b770075c111c01d7057f0075c0fa401d70c9f0075c322c01d70b4f0075c1ad401d705270075c1dac07b900bb85fe802ee0b9600bb864f802ee05ae00bb816a802ee0b7200bb8223802ee16e600bb862a802ee00d600bb82b2802ee07a200bb85bb802ee0cce00bb8217802ee0afe00bb81f4802ee191600bb80ad802ee054a00bb862f802ee020e00bb833f802ee16f600bb838b802ee0cfa00bb833c802ee116200bb8386802ee16f200bb81e9802ee080e00bb8382802ee010e00bb8591802ee093600bb8478802ee02e200bb83dc82db2010f0c8b0043c327c010f0b730043c3154010f006b0043c1594010f03d10043c2ddc010f06bb0043c174c010f05b90043c2ff4010f05cb0043c111c010f06670043c10bc010f06790043c19fc010f067d0043c2de4010f03d30043c101c010f057f0043c0fa4010f015b0043c2dec010f02d70043c0b54010f0b450043c021c01770c2b005dc034c017700d1005dc03540177014f005dc0444017700df005dc317c017702a5005dc02ec01d702ab0075c0eb401d7065d0075c335401d700eb00d7c1c74035f084d00d7c04a4035f088d00d7c25c4035f0afd00d7c0f7c035f01ed00d7c28bc035f01a300d7c2ea4165501298152804a6193e0129862a804a60aca012981e8804a616ee0129833c804a60cfa012985bd804a605ae012985fe804a60b9601298591804a60fc201298027804a61656012980d1825fa01d702a50075c315401d70b450075c322c01d70c9f0075c2dcc01d705650075c0f4401d70b770075c1aec01d705d30075c19e401d7070d0075c19fc01d7067d0075c2de401d703d30075c101c01d70b7b0075c2c9c01d707050075c308c01d702a70075c038c01d70b230075c21d401d707f105d64038e054e00e3864f8038e18aa00e382b28038e07a200e385bb8038e0cf200e3833f8038e0cfa00e385bd8038e05ae00e386458038e057a00e382238038e0afe00e385fe8038e0b9600e3803b8038e009e00e380368038e00e600e381ef8038e165600e385b48038e16da00e384288038e116200e3838b82f3201770bfd005dc172c01770c9f005dc0b5c017702d5005dc16e401770447005dc2dcc01770c55005dc01ac01770565005dc0f4401770b77005dc199c0177042f005dc15fc017703e9005dc322c0177015b005dc19e4017706bb005dc2d1401770087005dc30ac01770111005dc317c017702a5005dc04a40177014f005dc19fc0177067d005dc2dec017702bd005dc1a6401770b79005dc0f4c01770b4f005dc1ad4017700bb0071c03ac01c704870071c0b2c01c700e300d7c1c74035f07eb00d7c2cac035f004f00d7c1a1c035f0b2300d7c213c035f088d00d7c217c035f0b6900d7c0a9c139500e385fe8038e0b9600e3864f8038e05ae00e3816a8038e0b7200e382238038e16e600e3862a8038e00d600e382b28038e07a200e385bb8038e0cce00e382178038e0afe00e381f48038e191600e380ad8038e0cf200e3835d8038e168a00e380438038e185600e380888038e18be00e381528038e01aa00e382e98038e0e1a00e3833f8038e0cfa00e385bc8038e07a600e382038038e16f600e385938038e0e0a00e386118038e054e00e38071806be164601af843a806be0fe20bac8071c0a9c01c70c9f0071c315401c7006b0071c159401c703d10071c2ddc01c706790071c19f401c70b7b0071c322c01c702bd0071c111c01c7057f0071c2ff401c700770071c01b401c700730071c0f7c01c70b690071c2db401c708510071c215c155d0087862a8021e00d6008785a28021e0b72008785fe8021e0b96008782238021e193e008785b98021e0aca008781e88021e16ee008783338021e085e0087833c8021e0e1a0087835d8021e0cfe0087833e8021e16f2008781e98021e080e008784568021e1916008782bf8021e07d2008780ad8021e16f60087816b8021e05aa0087814b8021e0e52008784988021e006a0087843f8021e1656008781538021e11620087844d8021e054a0087862f8021e02a2008780838021e1512008781ef8021e12f2008780f68021e16d20087854982c8a00d70bfd0035c172c00d70c8b0035c111c00d7057f0035c0fa400d7015b0035c327c00d70b730035c028c00d70b7b0035c0b5c00d702d50035c0af400d70b750035c330400d70ccd0035c038c00d7006b0043c0444010f09ed0043c2e94010f09810043c06bc010f05d30043c0f74010f00bf0043c0eb4010f045f0043c07d4010f0a590043c27941695) (ReplayFast.packedGroup 3 0x447005dc327c01770b73005dc31540177006b005dc1594017703d1005dc2ddc01770667005dc10bc01770679005dc19fc0177067d005dc2de4017703d3005dc101c01770c8b005dc15fc017703e9005dc056c01770b7b005dc0b5c017702d5005dc0a5c017700bb0062c2174018b02a70062c031401d70b230075c07b401d701e30075c079c01d703df0075c2da401d70b6d0075c30fc01d702f50075c29bc01d701130075c054c01d701550075c317c01d705fb0075c0a9401d703dd0075c23ac01d70b2b0075c331c01d70c4d034340316193e00c585bd8031618aa00c58035803160aca00c581e88031616ee00c5833c80316010e00c5833f80316052e00c5805d8031610ba00c5815380316052a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc5833c803160cfe00c5833e8031616f200c581e980316080e00c58223803160afe00c581f48031616f600c5816b8031617fa00c582e580316054a00c583f080316009e00c5859580316116200c5838b8031611d600c5847780316030e00c5835680316090a00c581418031602d600c5831882d3a01770087005dc16e401770bfd005dc172c0177) (ReplayFast.packedGroup 1 0x31618aa00c5803580316164600c5805d80316010e00c5864580316193e00c585b9803160aca00c581e88031616ee00c5835d803160ba6))))
def a1 : List (Nat × Nat) := [(53,0x35883e01800ad), (67,0x35883e018009c), (93,0x35883e0180021), (98,0x6b107c030015c031), (113,0xd620cc06002b013809901f80c405e01f), (148,0x1ac41800ae056027c132031)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d7001bc0d24006f0951001bc1ad4006f0185001bc2554006f06e7001bc12cc006f0213001bc218c006f0463001bc11dc006f033b001bc057c0e210029864f800a6006600298386800a612660029814b800a600d6002985b9800a61916002985bc800a607a6002981e7800a60b6e00298351800a60b6a002985fe800a6141200298650800a6006a002981e6800a608120029844c800a6018a00298014800de006e010b83be8042e06920592801bc327c006f02d7001bc0b54006f02ab001bc1974006f03cd001bc19fc006f0b7b001bc19e4006f087f001bc01ac006f0363001bc199c006f0c8b001bc2ff4006f05cb001bc2dcc006f00a3001bc16e4006f0447001bc2de4006f03d3001bc02ec006f0abb001bc1134006f02c3001bc1014006f016d0337400a6018a0029864f800a61266002985bc800a607a6002981e7800a60b6e00298351800a60b6a002985b9800a6006600298386800a619160029801a800a6079a00298204800a61132002981e8800a60cfe0029814b800a616f60029833c800a6194200298504800a610fe00298153800a600d60029835d800a60e0600298223800a60cfa00298333800a607fa002982dc800a617fa002982e5800a6085e002982bf800a60d6a002982b4800a6006e002980a8800a6021600298087800a602820029805d800a6172a002983be800a6009e00298014804360692010d8385804361732010d8205804360e1e010d808980f7a006f0033001bc15a4006f0c9f001bc1ad4006f00c5001bc24cc006f0b79001bc0f4c006f03cf001bc16dc006f06a3001bc16d4006f0b73001bc1c34006f0c8b001bc00d4006f03cd001bc1024006f0899001bc0f44006f067f001bc0a5c006f0b7b001bc19e4006f0ca1001bc2824006f087f001bc0a9c006f084d001bc1c74006f006b001bc1aec006f0703001bc111c006f067d001bc199c006f03fd001bc16e4006f0bfd001bc172c006f042f001bc028c006f02d5001bc15fc006f00370086c2e54021b077d0086c013c021b00290086c0d24021b070b0086c2e64021b040b0086c0434025706f90095c053c025700db0095c03840257013f0095c044c0257070f01ef4044e054e011380358044e1916011385fe8044e0b960113864f8044e16e6011380518044e16f6011382238044e0afe011382dc8044e10a2011380f28044e1876011385b88044e07ba0113817d8044e0f36011382d98044e07ea0113803d8044e04a6011381048044e0c3a0113804c8044e0fa60113816f80fc2021b00b70086c0204021b055b0086c1354021b0a030086c1ce4021b02c70086c0d54021b0179023240316193e00c584998031616f200c581e980316079e00c582db803160d4600c582da8031616e600c58019803160e1a00c5864580316006a00c581e680316081200c5844c803160cfe00c5814b8031616f600c5833c80316194200c585048031610fe00c580358031606c600c5835d803160e0600c582dc8031617fa00c582e580316088e00c5833380316085e00c580518031605aa00c582bf80316054a00c5825280316069200c5805d80316157600c582688031614aa00c5801b80316058600c581638031607ba00c582b480316073a00c5811c8031602da00c5830880316122600c5855f803160d0200c580e880316072e051c805dc0f44017702a7005dc327c01770679005dc199c0177067f005dc2dec01770b73005dc322c01770447005dc15fc01770bfd005dc172c017705b9005dc2de401770151005dc041c01770c41005dc0f7c017701e5005dc206401770b71005dc29fc081500358357800d6006a06a8801bc19fc006f0297001bc2dec006f0679001bc21fc006f02a7001bc2dcc006f0667001bc10bc006f070d001bc028c006f02d5001bc15fc006f0abb001bc1344006f07a7001bc2954006f007f001bc1bbc006f03dd001bc0c74006f031b001bc311c006f03cd001bc1024006f0899001bc0264006f009d0267400ce193e00338499800ce052e00338035800ce16f60033816b800ce1916003385bb800ce171a00338661800ce07a200338019800de006e00bb81b3802ee079a00bb8355802ee0d5a00bb819f802ee06c600bb8501802ee010e00bb8426802ee109600bb80cb802ee098e00bb838e82942010f03730043c0dd41475006b864f801ae16f6006b85b9801ae05ae006b816a801ae1916006b815e801ae18aa006b8223801ae0afe006b85fe801ae0b96006b85bc801ae07a6006b81f4801ae02b6006b80358021e080e008782b28021e07a2008785bb8021e0cfa0087833f8021e0cce0087835d8021e0cf200878043802ee052600bb805d8031601d600c5815280316018a010d8427804360e26010d80868044e052a0113860e8044e1656011383438044e10be011381538044e03da0bc68086c327c021b0b7b0086c3154021b006b0086c1594021b03d10086c2ddc021b067f0086c2ff4021b05cb0086c322c021b02d50086c0b5c021b0b730086c111c021b057f0086c0fa4021b06670086c1aec021b00bb0086c03ac021b00c50086c1c4c021b067d0086c213c021b02a50086c19e4021b070d0086c2de4021b03d30086c101c021b08ad0086c056c021b00a30086c0af4021b0b270086c043402270b2b0089c1a1c0227085f0089c0a9c02270bc70089c2f2c02270a2905b64043618aa010d803580436164e010d864f8043616f6010d82b28043607a2010d85bb804360cfe010d85fe804360b96010d86458043605aa010d816b8043616e6010d8223804360afe010d81f4804360cce010d835d804360176010d807580436018a010d838980436054a010d8043804360ba6010d833c804360cfa010d85bc8043607a6010d820380436115a010d80ad804360146010d815e8043616ea010d84588043611d6010d847780436030e010d84c6804360d5a010d82428043601a2010d806a80436017e010d8633804360506010d8153804360a7e010d83f882db201d705b90075c111c01d7042f0075c056c01d70c5f0075c04441825) (ReplayFast.packedGroup 4 0x2570c9f0095c2dec025700330095c19e4025700290095c19fc025702970095c042c0257085d0095c0d9c0257070d0095c19f4025709330095c01ac02570b730095c322c02570b790095c0f4c025703cf0095c16dc025706a30095c16d402570bfd0095c1ad4025705690095c0314025701850095c331c025703cd0095c1024025708990095c0434025702a50095c1df4025703490095c3214025707570095c1674025706f50095c06fc1091010d815380436193e010d8035804361916010d835d804360e06010d82dc8043617fa010d82e580436088e010d85b9804360cce010d8217804360146010d816a804360176010d83d3804361576010d8268804360dde010d803f80436063a010d818d80436099e010d804e80262021700290085c327c021700330085c19e40217070d0085c199c0217067f0085c24cc021702970085c01ac02170b730085c0b5c021702d50085c322c021702bd0085c2ff4021705cb0085c16e4021704470085c2de4021703d30085c32fc02170c3d0085c210c021703cd0085c0cfc021703630085c0f44021704090085c00dc0217077d0085c1014021700c50085c0aac021702390085c2e840217065d0085c11dc0217040b0085c1134021701610085c041c021707110085c29fc021701770085c161416e100c5801b8031606c600c5819f8031606ce00c5833f803160d6a00c582eb80316030a00c583738218a006f0363001bc0cfc006f0367001bc19fc006f))
def a2 : List (Nat × Nat) := [(20,0x1ac41800ae0568270100021), (25,0x6b132f030015a021), (26,0x5d004e02400c2021), (27,0x32f87141f20ad054828013a099), (53,0x1ac41f00c0), (67,0x35418a0b8056827c13a099), (93,0x1ac4cbe5f90b8830017e0a004f80c005e00e), (98,0x65f0e283e41900ad0500274132090), (117,0x358997c18a07903881900c20540278114060020), (133,0x1ac41800ae0568278100021), (134,0x358997cbf20c005f828013e08002480c005e00e), (137,0xe5a6b131a95502f814e09d03fc1c80d4066830017e0b605802b414809f04c821010006e02f0170092037017807401c004), (149,0x1ac41900c005702b4100021)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b80bf8042e12a206b48019c327c0067006b0019c322c00670c550019c00a4006705650019c0f4400670b770019c1aec006707030019c19e4006706670019c19fc0067067d0019c2de4006703d30019c101c006702970019c2ff4006705cb0019c2dcc006700a30019c2dec006702d70019c0b54006702bd0019c111c0067057f0019c1a6400670b450019c00d4006707290019c24c40067087f0019c0a9c006700330085c213c021709850085c28c4021701ed0085c079c02170c1b0085c156402170b690085c0f7c02170b6d0085c272c021702e90085c0bcc0217014b0085c05340217014f0085c141c02170895037c400ce19160033862a800ce16f2003381e9800ce005200338203800ce006a0033864f800ce0aca003381e8800ce16ee0033833e800ce0cf2003385bd800ce0e520033814b800ce05ae0033833f800ce11620033844d800ce054a00338498800ce109a00338035800ce06c6003380c4800ce17fa00338591800ce12ae0033824d800ce0322003380198042e075a010b83c48042e0472010b84a88042e04a2010b821d8042e1096010b84958042e06ae010b82198042e0e8a010b83838146200670c9f0019c3154006700290019c1594006703d10019c2ddc0067070d0019c2dcc00670b790019c0f4c006704070019c22b40067065b0019c322c006700350019c19f4006706790019c2dec006707290019c0a5c006702d70019c19fc006708b10019c226c006702a50019c24c40067084d0019c21fc0067006b0019c111c0067057f0019c2ff4006705cb0019c2d3c006706b50019c0434006701570019c0564006703df0019c0f74006708510430400a6052e00298035800a61916002985fe800a60b960029864f800a616e600298051800a616f60029816b800a605aa00298223800a60afe002982dc800a616f2002981e9800a6126600298019800a60cfa0029833f800a60cce0029835d800a60cf200298217800a60e0600298085800a60052012b8427804ae0e26012b80958050615a2014180a08055619960155842e80556109a015581ef8055603c6015580f38055602aa015b81558056e1992015b832e8056e198e015b81e68056e080a015b857e8056e029e015b80a88056e089a015b837b8056e00a2015b80478056e0d060b2e80aac050402ab010b00aac00a402ab0c9f00aac2dec02ab003300aac19e402ab012b00aac19fc02ab029700aac217402ab01e700aac078c02ab044700aac15fc02ab093300aac332c02ab03df00aac213402ab067d00aac213c02ab006b00aac2b4402ab036700aac1c4c02ab05b900aac2ff402ab05cb00aac2dcc02ab066700aac10bc02ab0c8b00aac028c02ab02d700aac2de402ab03d300aac1ad402ab056900aac031402ab018500aac331c02ab0a8d00aac0f3402ab040500aac254c02ab0afd00aac03bc02ab095500aac054402ab04d500aac0d5c02ab02c70564405060256014181b380506193e014185bd8050600660141833f80506021601418014805060e260141833e80506109e0141833c8050612660141814b8050600d60141816b8050619160141815e8050610860141819f8050606c6014180628050617420141811c8050608ae0141823b80506065e0141828a80506040a01418101805060e22014181bf80506043e014180bb80506067a04b28095c042c025700290095c327c0257006b0095c322c025700330095c1aec025707030095c19e40257067f0095c24cc025702970095c2dec025702d70095c0b54025704470095c15fc02570bfd0095c172c025705b90095c2de4025703d30095c0f3c02570a090095c3284025700350095c28c40257087f0095c2134025703cd0095c0a9c025701ed0095c079c025703d10095c0f7c0257040b0095c2dc402570c3f0095c052c0257014d0095c053c025701510095c04ac028302ab00a0c19740283014100aac0a9402ab015300aac101402ab034902c9405060cce014185bd8050616e6014182bf8050614aa014182268050607ba0141851a81012025703cd0095c0f4402570b710095c2de40257040b0095c327c02570b7b0095c19fc025707130095c19f40257084f0095c01ac02570c8b0095c1aec025707030095c19e402570bfd0095c172c02570b730095c028c025702d70095c0b54025705b90095c111c025703d30095c1ad4025705690095c04ac0283014100aac054c02ab040500aac288c02ab0c7500aac26640e21015381748054e1916015385fe8054e0b960153864f8054e16e6015380518054e05aa015380288054e05e60153859d8054e0df201538283822520283066700a0c2dec02830b7300a0c0b540283057f00a0c2aec02830a5500a0c03bc028303dd00a0c28d40809012b8152804ae038a012b855d804ae01de04048085c327c021700330085c19e40217067d0085c24cc0217006b0085c2dec02170c8b0085c111c0217057f0085c2ff4021705cb0085c0b4c021701570085c0564021703df0085c0f74021708510085c215c0217076d0085c0e7402170c350085c28fc021708490085c28240217026b0085c1a440217084b0085c23ec0d690029864f800a600660029833c800a60e1a0029833f800a612660029814b800a600d6002985bd800a616e60029816b800a605aa00298645800a616f2002981e9800a6079e002982db800a60d46002982da800a617fa002980148042e06ce010b8085804ae0e3a012b842e804ae109a012b809580506055601418664805060cba0141866380506079a01418204805061132014180a08054e054a015383be8054e0692015381b08054e04a2015383388054e1002015383378054e0e32015380bb8054e123a015384028054e086e015383298054e0f16021e80a0c0a9c02830c9f00a0c01ac02830c8b00a0c1aec0283070300a0c111c0283067d00a0c199c028303fd00a0c16e402830bfd00a0c172c02830b7300a0c10bc028300a300a0c15fc028300bb00a0c261c028306ff00a0c0f74028306ef00a0c0fd4028305ef00a0c1db407bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3d30086c101c021b08ad0086c028c021b02d70086c15fc021b07dd0086c22c4021b08eb0086c1ad4021b09570086c0a94021b049b0086c05ac021b02510086c2284021b01730086c1d44021b02b70086c08b4021b084b0086c065c021b06e50086c11bc021b0b6d0086c0cd4021b08170086c1844021b00d90086c0d4c021b03570086c1dec021b04bf0086c0f74021b015903714042e0066010b864f8042e18aa010b80148042e0aca010b81e88042e16ee010b833c8042e0cfe010b833e8042e16f2010b81e98042e080e010b814b8042e00d6010b85bd8042e05ae010b86458042e17fa010b83a38042e125e010b84588042e0e2e010b84758042e067e010b860c8042e109e010b84ab8042e0936) (ReplayFast.packedGroup 2 0x86c3154021b00290086c2c8c021b0c9f0086c2dec021b05650086c0f44021b0b770086c19e4021b00330086c19fc021b02970086c042c021b085d0086c0a9c021b084d0086c1c74021b006b0086c322c021b06bb0086c1c0c021b05b90086c2ff4021b05cb0086c111c021b0b730086c199c021b042f0086c1c34021b067d0086c2de4021b))))
def a3 : List (Nat × Nat) := [(20,0x358830015a021), (25,0x3588300138021), (133,0x358830013c021), (134,0x6b106002b8122021), (169,0x6b10b004e826c0c005d02d813809004001fc0bc03e01d80dc062029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b85ba8042e16ee010b81e88042e0aba010b81e68042e0d56010b83548042e12c2010b80088042e02aa010b80868042e0956010b80b78042e02b6010b80858058607620161811c80586044a0161827d805861092016181628058602c2016d80b5805b60222016d855d805b6054a016d8409805b60692059280b5c2dcc02d702d500b5c0af402d709ed00b5c0ea402d709c100b5c0fe402d702b900b5c030c02d7039d00b5c0da402d7087300b5c158402d7026f0247405860586016183708058613f605628085c2ddc021703d10085c0f34021706a90085c1aac02170c9f0085c2dcc0217055d0085c0044021701550085c322c021702bd0085c0434021704ab0085c05bc0217015b0085c2dd4021709610085c22b402170bfd0085c172c021700ff0085c00a40217015f0085c0354021701110085c042c02c302a500b0c32f402c30ca304da4057e0052015f86458057e17fa015f82e58057e193e015f85b98057e0146015f85bd8057e05aa015f815e8057e16ea015f84f68057e14b6015f81d48057e1382015f82858057e07f2015f80618057e165a015f82b08057e0442015f80c08057e04aa069480adc01ac02b7036300adc327c02b70b7300adc2ddc02b7055d00adc0f4402b703cd00adc1aac02b7001100adc322c02b702bd00adc2dd402b7096100adc00a402b702d700adc111c02b7057f00adc2ff402b705cb00adc0dec02b7037300adc30bc02b7047f00adc035402b7011100adc0a3402b7099100adc176c02b70cbd00adc01dc02b70b6f00adc277407bd0155864f8055619160155815e8055616ea015585b98055612c2015585bb8055607a2015581e6805560d52015580148055600d6015585bd8055605aa01558223805560afe015585fe805560b96015581698055602ae015580ac8055607be015581ee8055606d2015583b680556138e015584248055610a20155812d8055602820155842b80556186a0155844080556147e0155835680556054e015581368055604d6015584b18055616de015584258055600620155836480556056a09a680a0c111c0283057f00a0c0f7c02830b7700a0c0f44028303cd00a0c01ac02830c9f00a0c2dcc028302d700a0c2dd40283037500a0c27f402830bc300a0c155402830c2d03564043616ee010d81e880436079a010d8354804360d56010d864f8043616f6010d85fe804360176010d80a080436021a0155822f8055602d201558112805560e2e0155839381c2202830c9f00a0c2dcc02830b7700a0c1574028303d100a0c0f34028306ab00a0c004402830c8b00a0c0af402830b7500a0c2584028306a900a0c22b402830bfd00a0c172c028300ff00a0c00a40283006b00a0c028c028302d700a0c111c0283057f00a0c1ab402830c2900a0c0344028300d500a0c04440283096300a0c1b1c02830cbd00a0c01dc0283006d00a0c157c028304d100a0c0f7c02830b6f00a0c0b1c0283095f00a0c2af40283056300a0c2f4407b9010d864f804361916010d815e8043616ea010d85b98043612c2010d85fe804360b96010d82ae8043601fe010d81e8804360052010d85bd8043605ae010d8095804360216010d808880436184e010c8095c0a94025708130095c24a4148d010b86458042e17fa010b82e58042e193e010b85b98042e0146010b816a8042e0b72010b82238042e1576010b8085804ae0586012b84fd8158a021b00290086c322c021b0bfd0086c172c021b0c9f0086c2dcc021b00a30086c2dec021b02d70086c0b54021b02bd0086c296c021b03a90086c2704021b050b0086c2cb4021b02b90086c0954021b07b50086c0884021b0181024b4042e00d6010b81b18042e1916010b85fe8042e0b96010b864f8042e16e6010b80518042e16f6010b816a8042e088e010b82bf8042e0b72010b832c8042e1576010b82688042e089a010b864e8042e0586010b80778042e0dc2010b81638042e07ba010b85968042e058a010b81ce8042e0766010b81108042e0302010b84248042e0d2a010b84258042e10c6010b81308125201770c9f005dc2dcc01770b77005dc1574017703d1005dc0f34017706ab005dc004401770029005dc0b5c017702d5005dc322c01770447005dc15fc01770bfd005dc172c01770b75005dc0acc017708e1005dc07dc017701f5005dc30bc01770923005dc035401770111005dc00cc01770c03005dc32f401770077005dc01b4017703df005dc277416dd0033864f800ce16ea0033816a800ce05ae003380fa800ce03ee00338491800ce03f200338470800ce06de00338645800ce057a003385b9800ce16ee003381e8800ce079a00338355800ce12c200338456800ce005200338035800ce06c600338301800ce0e7a00338146800ce065e0033826d800ce09ba003382ed800ce0a2a00338153800ce13560b6e8014c01ac00530c9f0014c2dec00530c8b0014c315400530b790014c0f4c005302970014c00a4006704070019c1594006703d10019c2ddc0067067f0019c19e400670033005dc042c0177085d005dc02ec021b01ed0086c043402570b2b0095c314c0d4d010d864f8043618aa010d8014804360aca010d81e88043616ee010d833e8043617fa010d82e580436088e010d82bf804361916010d833c804360216010d805d8043616f6010d8427804361836010d8019804360cfe010d814b8043610ba010d81538043600d6010d835d804360e06010d83338043603da010d81ef804361896010d80a88043616e6010d816b804360b72010d85bc8043607a6010d83ee804361162010d84c28043616a2010d85ed80436089a0558805dc327c01770b7b005dc315401770029005dc1594017703d1005dc2ddc01770679005dc00cc0177067f005dc0a5c0177010b005dc21740177070d005dc199c01770b79005dc0f4c01770407005dc22b40177006b005dc2dcc01770c8b005dc111c0177057f005dc2ff4017705cb005dc2c8c0177065b005dc043401770b2b005dc013c01770c53005dc02ec025703dd0095c056414a9) (ReplayFast.packedGroup 3 0x2b900b0c0da402c30c3300b0c2ad407bd015b855d8056e0586015b84fd8056e080a015b80778056e089a065c8086c327c021b006b0086c322c021b010b0086c1aec021b07030086c19e4021b070d0086c199c021b067f0086c19f4021b00290086c2ff4021b05cb0086c2dcc021b00a30086c2dec021b02d70086c0b54021b04470086c15fc021b05b90086c1aac021b06a90086c30ac021b00d50086c0444021b0c230086c2aec021b0a550086c0a9c021b02c30086c0f74021b08810086c27ec021b03df0086c01dc021b0b210086c03bc021b044d032e4042e0052010b80358042e1916010b85fe8042e0b96010b864f8042e16e6010b80518042e16f6010b816a8042e057a010b82dc8042e088e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc8b0086c042c021b06bb0086c1c0c021b06790086c199c021b00290086c2ff4021b05cb0086c2dcc021b00a30086c0b5c021b02d50086c111c021b057f0086c16e4021b0b790086c0f4c021b010d00adc0f3402b7040900adc056c02c3015100b0c041c02c3011100b0c260402c30bbd00b0c30ac02c303a900b0c0adc02c303dd00b0c2d7402c3) (ReplayFast.packedGroup 0 0x86c01ac021b03630086c327c021b))))
def a4 : List (Nat × Nat) := [(20,0x1ac4180021), (25,0x1ac4cbc11e06a830015a0a004f026403a00e), (93,0xd6265e06a830015c0ad050027810001d), (133,0x35899781800ae0568278138091), (134,0xd620c005702b413c09c04c8244100030), (149,0x18d01a80cf06282b815a0a004c82440e2031), (160,0xd6265e08003f41ec0d506001f803e01d), (170,0x35899781800ad04e020403e00e), (175,0xd6216006a03201800ad04882000bc01d), (181,0x1ac4cba1c50b003e41d60e606a02b410006102f014004001d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17185b9805c602160171805d805c60e1a0171861e805c600d601718645805c60d7601718381805c60b72017185fe805c60b9601718223805c60cce01718217805c60cf201718014805c601460171816b805c605aa017185bc805c607a6017181e7805c6021a017181e6805c60812017180b8805ce1706017385ae805ce0c1601738302805ce176a017383dd805ce019e01738080805ce0cba017381d4805ce011e04d080b8c322c02e30c9f00b8c0b5402e302d700b8c2dcc02e3002900b8c042c02e300bb00b8c1aec02e3067900b8c01ac02e3070300b8c1c3402e30c3d00b8c043402e3067f00b8c007c02e3051300b8c199c02e30bfd00b8c172c02e300a300b8c111c02e3057f00b8c16e402e30b7900b8c0f4c02e30c2b00b8c035402e300cf00b8c044402e300e100b8c295402e3016100b8c318402e303dd00b8c101402e30b3700b8c329c02e3039d00b8c31dc1965001f864f8007e0176001f833c8007e0e1a001f835d8007e0cfe001f80858007e0052001f80358007e16e6001f816b8007e05aa001f86458007e17fa001f82e58007e16f2001f80b88007e054a001f86628007e172a001f83be8007e0e16001f86158007e0692001f80998007e01aa001f82c98007e0d6a001f800f805ce079a01738204805ce009e017385cc805ce166e0173803981f52003f0c9f000fc2dcc003f070d000fc30f4003f006b000fc322c003f06bb000fc1c0c003f067f000fc00a4003f08ad000fc1aac003f06af000fc278c003f075f000fc2dc4003f001f00b9c1dd407e10171864f805c616e601718386805c6187a01718035805c619160171835d805c60e060171833c805c60cce0171833e805c60052017185fe805c60b9601718051805c616f60171816b805c605aa01718223805c60afe0171834c805c616f2017181e9805c6079e01718086805c6079a01718204805c602e2017385ae805ce0c1601738632805ce07be017380b6805ce07ba017385de805ce02220a5480b8c327c02e30b7300b8c1c3402e30c3d00b8c01ac02e30c8b00b8c1aec02e3070300b8c19e402e3066700b8c19f402e3002900b8c2dec02e302d700b8c0b5402e3044700b8c15fc02e30bfd00b8c172c02e30c2b00b8c053c02e300cf00b8c044402e300d900b8c295402e303dd00b8c05b402e303df00b8c30cc02e30b8100b8c2bd4166d016d813f830d2021b06a90086c1abc021b0aef0086c033c185500bb8645802ee057a00bb8085802ee08ea00bb8014802ee17fa00bb82e5802ee193e00bb85b9802ee014600bb85ba802ee16ee00bb85c6802ee196200bb81e8802ee0aba00bb81e6802ee0d5200bb805d80436021a016d85dd805b6019e0c288086c327c021b0b730086c2dd4021b0b770086c0f44021b03cd0086c322c021b00290086c0af4021b06ab0086c2584021b09d70086c0b54021b04470086c15fc021b010d00b6c040c02db010100b6c044402db09d300b6c056c02db007701ef4043600d6010d81b180436193e010d85b98043616ea010d85bb8043607a2010d81e6804361916010d801480436057a010d83558043612c2010d84eb80436115a010d80078043617fa010d82e5804360146010d85bd8043605aa010d8223804360afe010d834c804360b72010d855d804360cb2010d81618043618ca010d81ef8043610a2010d842b80436021a016d82b1805b60692016d80ad805b6019e016d85d5805b60bd2016d8153805b600e6016d8036805b60506016d8380805b60abe016d85b7805b60946016d813a8216a02b7002900adc01ac02b70c8b00adc2ff402b705cb00adc327c02b70b7300adc028c02b70b7b00adc0b5402b702bd00adc270402b709df061a404360052010d8035804361916010d85fe804360b96010d864f8043616e6010d80518043616f6010d816a80436057a010d8223804360afe010d82dc8043617e2010d864e80436019e010d81ee8043613be0c348085c01ac02170c9f0085c2dec021702d70085c322c021702bd0085c111c0217057f0085c2ff4021705cb0085c042c021b067d0086c19fc021b06790086c1cdc021b07170086c043402b702d300adc055c02b7015900adc0f7c02b703dd00adc214402b7085700adc1db402b7088100adc0e7402b70c3500adc28fc02b7084900adc12ac02b7026d00adc23dc02b704bb00adc087c02b7057900adc240c02b7020d026140436193e010d8035804361916010d8085804360d76010d8381804360b72010d85fe804360b96010d82238043616e6010d833380436085e010d85bd804360cfe010d838b804360e6e010d833c804360e1a010d833e804360052010d80518043605ae010d816a80436057a010d82bf8043616f2010d81e980436021a015b82558056e0e6a015b83938056e054a015b83848056e0506015b80ad805b6079a016d8202805b60812016d80b0805b602a2016d8083805b60222016d85de805b61856016d81ee805b61706016d85ae805b6132e016d8619805b6054e016d844080f7a02c30abb00b0c113402c300ef032e4056e193e015b80358056e1916015b835d8056e0e06015b833c8056e0e1a015b83338056e0cfe015b833e8056e0052015b85fe8056e0b96015b85b98056e0146015b85bd8056e088e015b82bf8056e16ea015b84568056e0d56015b83548056e0d5a015b86148056e05c2015b80688056e01aa015b80888056e118a015b86338056e14aa015b81538056e07ba015b84408056e06d2015b81ef8056e00ee015b80388056e0aba015b85908056e16d6015b85b88056e05ee015b863981f7a021b0c9f0086c01ac021b0c8b0086c042c021b06bb0086c1c0c021b0b7b0086c19fc021b07170086c1cdc021b070d0086c0f5c021b00290086c2ff4021b05cb0086c2dcc021b00a30086c0af4021b0b790086c043402b702a500adc328c02b7042300adc1ad402b7056700adc0a1c02b7072100adc05d402b7023900adc1d1402b7025100adc204402b708ad00adc1aac02b706a900adc0fc402b700c700adc007c0ea9) (ReplayFast.packedGroup 3 0x7700bfc16b402ff034d00bfc0f7c02ff079f0424405e6193e0179816a805e601760179833c805e616e601798645805e60d7601798014805e605ae01798085805e617fa017982e5805e602e2017985ca805e618560179806a805e601a201798069805e6003e01798670805e60efa01798662805e60cfe01798289805e600d601798381805e60e1a0179833e805e60146017985bd805e6088e017982bf805e616ea01798456805e60d5601798357805e6184601798153805e602e6017981ee805e6073a01798440805e607be017985e2805e618f601798099805e618ee0b7080b9c0b8402e702d700b9c0b5402e705df00b9c1dcc02e707a100b9c2b5402e7065d00b9c294c0e950171800f805c6193e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d5000fc322c003f0447000fc15fc003f0bfd000fc172c003f0b79000fc02ec003f067d000fc1aec003f070d000fc19e4003f0703000fc30f4003f001f00b8c05c402f302a500bcc2e5402f3077d00bcc30ac02f3034900bcc035402f3017900bfc0f3402ff040900bfc013c02ff0b9900bfc2cdc02ff0ca700bfc17f402ff0cb300bfc0a9c02ff) (ReplayFast.packedGroup 0 0x3f010b000fc00a4003f006b000fc327c003f0b73000fc0b5c003f))))
def a5 : List (Nat × Nat) := [(15,0x1ac41800ae0568278138080), (133,0x1ac41800ae0568278138091), (134,0x358997cba00d4062827012008003081780a804f02280c004000e), (173,0x6b10b003fc1c80d4060026410001d), (176,0x756381997c2e00c504001c40c80500278114060029), (182,0x7f83f41f20e406a033c180099), (185,0xcbe65d2e8155038a11c08c027010007d03081780a002000f8074032011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5000ac319c002b02a7000ac04fc002b00d1000ac19e4002b070d000ac19f4002b0b7b000ac2dcc002b02d7000ac0b54002b0447000ac15fc002b0857000ac2054002b0881000ac1c04002b03dd000ac0b3c002b061f000ac1974002b00bd000ac12dc002b0015000bc005c005b002d0044c10f4011306db0044c235c01130089029b4042e0176010b806c8042e0222010b80a78042e193e010b80008042e0e1a010b833f8042e16e6010b83828042e0d56010b800f8042e02fa010b80358042e1916010b835d8042e0e06010b82dc8042e17fa010b82e58042e088e010b83338042e085e010b81b38042e0146010b816b8042e05aa010b82bf8042e16f2010b855d8042e09a2010b852a8042e02c2010b81618042e058e010b81ee8042e0a56010b82b18042e1642010b86198042e11e2010b81ef8042e0a46040a805dc007c0177017d005dc327c0177006b005dc322c01770001005dc1aec01770703005dc19e401770367005dc00a401770bfd005dc172c01770b73005dc028c017702d7005dc0b5401770447005dc15fc01770981005dc2ef4017703a9005dc0adc017703dd005dc0ae401770171005dc10ac017703df005dc2a3c0d590001800f8000606ce000180148000600d6000186458000617fa000182e580006193e000185b98000601460001816a80006057a000182dc80006088e000185ba8000616ee000181e8800060aba000181e680006115a000183558000612c200018008800060176000185c6800061962000180858000602fe00018356800060f76000180bc8000601aa0001806780006022200018363800060b06000182c8800060bd20001855d800060abe000184e880006050600018484800060002019181618064606be019181a480646078a019180d68128a02ff0b7700bfc157402ff03d100bfc0f3402ff06ab00bfc042c02ff0c9f00bfc2dcc02ff001100bfc00a402ff006b00bfc322c02ff02bd00bfc111c02ff057f00bfc2ff402ff05cb00bfc2dd402ff033f00bfc05fc032300cf00c8c2eac032305e900c8c0a9c0323007300c8c01dc0323006d00c8c0a0c0323055f00c8c0f7c03230b6f00c8c2aa40323034d055b405fe193e017f8645805fe057a017f85ba805fe16e6017f84b0805fe17fa017f82e5805fe01fe017f8014805fe0146017f816a805fe088e017f82bf805fe13da017f84c0805fe0752017f80bf8064607be0191803b806460f9a019182bd8064606160191857b80646029204e080bfc322c02ff0bfd00bfc172c02ff0c9f00bfc2dcc02ff00a300bfc00a402ff02bd00bfc2dd402ff096100bfc0ea402ff02b900bfc0b5402ff098100bfc0adc02ff09ed00bfc0fe402ff006b00bfc0d8c02ff033f00bfc004402ff0b7b00bfc0b5c02ff044700bfc15fc02ff05b900bfc215c02ff0ab500bfc0f7402ff08d700bfc1c8c02ff030300bfc05fc0323010300c8c0404032304dd00c8c303c0323029100c8c0a1c0979017f85b9805fe0022017f807f805fe16f6017f816a805fe0cb2017f855d805fe09a2017f8605805fe07fa017f8079805fe0b62017f8428805fe07ea017f818b805fe04e6017f8322805fe054e07008085c327c02170b730085c004402170c8b0085c0af402170b750085c258402170b770085c0f44021703cd0085c22b402170bfd0085c172c021700ff0085c00a4021700a30085c0b5c021702d50085c111c0217057f0085c1a64021705b90085c2384021701f70085c07e4021701f50085c22e4021709230085c313c02170c650085c2fd4021703df0085c277416dd00bb864f802ee16e600bb85bb802ee0aba00bb81e8802ee079a00bb8355802ee002200bb8645802ee057a00bb85ba802ee12c200bb800f802ee06ce00bb8014802ee00d600bb85fe802ee0b9600bb8051802ee05ae00bb816a802ee02fa00bb805d8042e0216017f8356805fe02f2017f806a805fe029e017f8088805fe01b2017f8363805fe0abe017f80bf80646054a0191840980646009a019183fd806460692019184af806460b52019184b5806460dea019180df8212202ff00ff00bfc028c02ff044700bfc15fc02ff05b900bfc196402ff0abb00bfc134402ff0c3300bfc0b0c02ff02c700bfc0f7c02ff052300bfc14ac02ff03dd00bfc32740ac50179864f805e619160179815e805e616ea017985b9805e607a2017981e6805e60d56017984b0805e617fa017982e5805e60aba0179807f805e6005201798051805e605aa01798223805e60afe017984f6805e61302017981d4805e6056e0179805c805e60572017982bd805e611ae01798185805e6061a017981ee805e602e2017981ef805e60c420179803b805e6029204e080b8c01ac02e30c9f00b8c2dec02e302d700b8c15e402e3055500b8c1bc402e304bb00b8c0e2c1101010b80d38042e0856010b82168042e11a6010b815c8042e0522010b82af8042e0752010b806a81d7a01770c9f005dc2dcc01770011005dc322c017702bd005dc2dd401770961005dc2ddc017703d1005dc0f3401770029005dc01ac01770bfd005dc172c017700a3005dc0b5c01770447005dc15fc01770345005dc0dd4017705c7005dc10ac01770291005dc1ab401770c31005dc0354017709e9005dc13740177075f005dc1884017702a7005dc01b40177028d005dc157c017703df005dc2dbc0177034d050a4007e00d6001f864f8007e16f6001f816b8007e1916001f815e8007e088e001f82bf8007e17fa001f82e58007e0216001f800f802ee05a600bb80ab802ee02b200bb81ef802ee07ba00bb81ce802ee06d200bb83b6802ee138e00bb8424802ee10a200bb812d802ee01760171833c805c610ae0171851f805c6179201718135805c606be0171847a805c60d6601718291805c61096017182e8805c6094a017181ca805c606fa0171835a805c60da60171812a805c60986017181a7805c6042a0464805dc007c0177010b005dc327c01770b73005dc2ddc01770b8d005dc0f440177055d005dc003c017703cd005dc05540d55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbbd0016c0ea4005b02b70016c0f74005b02b90016c10ac005b01710016c0f7c005b0a8f0016c01dc005b05ef0016c270c005b05c30016c2be4005b05eb02a64005e193e001780008005e0cfe001785bd8005e0e2e0017839b8005e003e001780be8005e00d6001786458005e0d76001783818005e0cf2001781b38005e0052001782238005e0afe001785fe8005e0b96001785bc8005e115a001783558005e0176001780688005e01aa001780858005e054a001784778005e090a001783568005e0506001786338005e054e0017800a8005e07be001785e28005e00ee001780388005e0ad6001785b38005e069a001784668005e18de001783958005e096e0017805e815a2002b06bb000ac1c0c002b) (ReplayFast.packedGroup 2 0x5b0c9f0016c2dcc005b0b790016c005c005b03cd0016c1024005b00110016c007c005b017d0016c01ac005b0c8b0016c0004005b06bb0016c1c0c005b06790016c199c005b067d0016c0d9c005b00290016c2ff4005b05cb0016c028c005b02d70016c0b54005b04470016c15fc005b05b90016c0f4c005b03cf0016c2604005b))))
def a6 : List (Nat × Nat) := [(0,0x1ac4cbc0c005702b413c080), (10,0xd6265f2aa07142c20ff07c81c40c2031010007c032008), (11,0x35897401800ae0568278122080), (15,0xd620c005702b413c09c), (22,0xd6216006002b815a09e048820006001f), (184,0xd620ff07e83701b00d406002b815a09e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38001804ce171a01338658804ce17ee01338428804ce10920133812d804ce02160133842b804ce1096013380bc804ce17920133847d804ce11fa01338252804ce116a036c8085c01ac02170c9f0085c0b5c02170c8b0085c0af402170aab0085c27f40959000385fe8000e0b960003864f8000e16e6000382ae8000e01fe000381e88000e079a000382238000e0afe000381ef8000e00d6000381ce8000e0ef2000383b68000e06ce000380148000e16f60003816b8000e1916000385ba8000e02fa0003800b8000e0d5a000380018042e054a010b84098042e0ff6010b81b08042e108a010b8230805e20007017d0001c0f44000704470001c15fc000703df0001c0e74000707790001c1a44000703670001c2dec000702d70001c000c0217084b0085c09740217010b0099c158c026701cb0099c1fec02f1010b85b98042e0022010b815e8042e12c2010b81e88042e079a010b84568042e16f6010b816b8042e05aa010b82dc8042e088e010b81ea8042e07b2010b83e48042e05ee010b82af8042e06be010b84bd8042e0ba2010b838d8042e06da010b845c8042e1246010b846f8042e054e010b85eb8162a002f033f000bc069c002f0363000bc218c002f0959000bc28140c9d000385b98000e00220003815e8000e12c2000381e88000e079a0003816b8000e06e6000381ba8000e17860003855a8000e0856000382af8000e06c2000383568000e0f9605628000c007c000300290000c01ac00030c9f0000c2dec00030b730000c322c000304470000c15fc00030bfd0000c172c00030b790000c00040007067d0001c19fc000706bb0001c1c34000706790001c1c0c000700170001c30f4000700030085c0f34021704090085c05c4021702a50085c1df40217004f0085c042c026703490099c2e6402670b370099c03540267013300bfc2cbc02ff0cb300bfc319c02ff05ad00bfc0a9c02ff0c6d00bfc01b402ff084900bfc0f7c02ff0b3900bfc095c02ff027500bfc215c0e01017185bc805c60006017181e6805c608120171864f805c616e601718000805c60e1a0171800b805c6187a01718035805c619160171835d805c60e06017182dc805c617fa017182e5805c6088e01718333805c6085e0171833c805c60cfe0171833e805c6003e01718014805c60146017185bd805c605ae0171816a805c60afe017181e9805c602e2017f80a7805fe019e017f8088805fe01b2017f8070805fe14aa017f80b0805fe07ba017f8202805fe02f2017f81ef805fe1866017f85c0805fe17660b3680bcc215c02f30851061b405c616f201718001805c6079a01718204805c6193e017185b9805c6000201718386805c6002e0171861e805c600d601718645805c60d7601718381805c60b72017185fe805c60b9601718223805c60cce01718217805c60cf20171833f805c6005201718051805c605ae0171816a805c60afe017184c0805c6177a017181d4805c6005a0171815b805c607ba0171815c805c602a201718080805c6020e01718087805c602e2017981ef805e61866017985c0805e617660b368001c327c00070b730001c00040007070d0001c005c00070c3d0001c01ac00070c8b0001c1aec000707030001c16e400070bfd0001c172c000704470001c199c0007042f0001c19e40007067f0001c19f40007001f0001c00a400070b7b0001c0b5c000702d50001c15fc000708ad0001c1aac000706af0001c02ec000702a50001c1df40007004f0001c042c000700d50001c04fc000701330001c1ab400070c670001c0a9c00070c7d0001c0f7c000708570001c2054000708810001c0054000707010001c0f740007000300bcc0b3c02f3061f032e404ce17fa013383be804ce069201338152804ce193e01338035804ce19160133835d804ce0e06013381b3804ce00520133816b804ce0b960133819f804ce0e16013382c9804ce02660179835a805e60ebe017980c2805e6052201798232805e6042607808085c01ac02170bfd0085c1df4021703610085c0d24021702a50085c327c02170c8b0085c1aec021707030085c0d9c021700290085c172c02170b730085c028c021702d70085c0b54021704470085c15fc021709810085c2ef4021703a90085c0adc021703dd0085c0ae402170ab50085c0f7c02170a8f0085c3384021705930085c1ad4021701850085c0954021706750085c19cc092d00bb8044802ee005a00bb8067802ee01c20c628016c028c005b05b90016c111c005b09810016c00b407510089808080226021e0c628016c2aec005b04d10016c0204005b008f032e4005e0b72001785fe8005e0b96001782238005e193e001785b98005e0002001783338005e085e0017800f8005e06ce001786458005e01460017816b8005e05aa001785bc8005e07a6001780be8005e002e002d8044800b6005a00bb8088802ee09a200bb80b0802ee058e00bb829581012005b00890016c00b40177001f005dc05f401770c9f005dc01ac01770c8b005dc0004017706bb005dc1c0c01770679005dc0d9c01770029005dc2ff4017705cb005dc2dcc017700a3005dc0b5c017702d5005dc111c0177057f005dc2de4017703d3005dc0f3c01770981005dc2ef4017703a9005dc0adc017703dd005dc0ae40177042b005dc05c401770607005dc2a3c07bd008985bc80226002e008981e68022608120089864f8022600020089833f8022616f60089838b802260e6e0089800f8022602fa0089833c802260cfa008981b3802260052008980358022605ae0089864580226057a008985fe802260b96008981528022610220089824280226069200898221802260e3e00898433802260ea600898442802260b5a0089842b8022617a60bd48016c005c005b001f0016c05f4005b05b90016c2ff4005b05cb0016c111c005b0c9f0016c2dcc005b00010016c199c005b042f0016c0d9c005b0c8b0016c028c005b02d70016c0b54005b0b790016c0f4c005b002d0044c0444011304d10044c0584011302c70044c14ac0809) (ReplayFast.packedGroup 3 0x380fc8000e03ea000386178000e132a000384918000e01aa000380a78000e054e000383828000e12ba000382f08000e18420b6e8000c01ac00030c9f0000c322c000304470000c15fc00030bfd0000c172c0003001f0000c0004000702d30001c055c000701590001c0f7c000703dd0001c0e740007076d0001c1a44000707790001c000c0267067d0099c19e4026706b50099c2124026708fb04254000e088e000382bf8000e17fa000382e58000e1916000380008000e02b2000381ee8000e003e000381698000e02ae000381ef8000e00d6000381ce8000e0ef2000383488000e0eda000381b38000e00520003864f8000e16f60003816b8000e16ee000381e88000e0aba000381e68000e0d56))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x386458000e057a000385ba8000e16e6000383558000e12c2000380148000e16f60003816b8000e05aa000382238000e0afe000385fe8000e0b96000381598000e11c2) (ReplayFast.packedGroup 0 0x380008000e038e000386518000e16ee000381e88000e079a000383548000e193e))))
def a7 : List (Nat × Nat) := [(0,0x6b106002b815a09e), (1,0x6b132f03541800ad04f0270122080), (11,0x10007c83d01e00da0628274132091), (22,0xd6265f0b8058018a08003881b80c205e0278114060020), (68,0x358997cba0171062827810806e02a013c08a030010004401c004), (93,0x1ac4cbe5d0062827810808003881b80c205e02a013c08a030010004401c004), (133,0xd6210007f83f41ec0d5060027813a090), (188,0xff07e83e41c80d4067831415209d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14786458051e057a014785ba8051e16e6014784b08051e16ee014781e88051e079a014784568051e00d6014785fe8051e0b96014780518051e088e014782bf8051e0b720147842b8051e02da014781ee8051e0266014784928051e16de0147864c8051e1772014783df8051e054e014781678247a026702a50099c071402670c9d02b1401c6193e00718645801c6057a007185ba801c616e6007185bb801c607a2007181e6801c60d56007184b0801c6005200718035801c617fa007182e5801c60146007185bd801c605aa0071862a801c6088e007182bf801c613da007184c0801c6075200718614801c61382007181fc801c6057200718061801c6051e007180b6801c61572007182bd801c60ac2007181ef801c600a200718180801c601fa007183e6801c600e20133861282dba006700030019c322c006702bd0019c11d400670b770019c0f44006703cd0019c1aa400670c9f0019c2dcc006706ab0019c2e340067000d0019c0004006700290019c2dec006702d70019c0b5400670bfd0019c172c00670b750019c0acc006708e10019c07dc006701f90019c07d400670c2f0019c248c006700d50019c033c006700330099c2a5c02670c030099c0a94026702a704474000e193e000386458000e057a000385ba8000e16e6000385bb8000e07a2000381e68000e0d56000384b08000e115a000380008000e0052000380358000e17fa000382e58000e0146000385bd8000e05ae0003816a8000e18aa000382238000e0afe000382dc8000e038e00038001804ce06ce013380be804ce125a013383fd804ce034e013380b5804ce07be0133807e804ce02660147806a8051e029e014780888051e028e018b81408062e0a92018b822f8062e1072018b84498062e11be018b85b78062e00e2098280a3c213c028f017d00a3c062c028f01c700a3c295c028f099500a3c158c028f02a700a3c1bdc028f04e100a3c0b1c028f031300a3c0c64028f07e300a3c0ff4028f01bb01fa404ce16e60133807e804ce0146013381e8804ce079a01338456804ce0d56013380e3804ce05ae013385bd804ce125a013380d3804ce0d5a013380998051e06ce014780be8051e0ff6014784278051e0526014780c58051e057a014784b08051e05aa014784c08051e0752014782848051e14e2014784738051e1056014783f48051e13a2014781868051e14ae014784ca8051e0ac6014781538051e05ee014782708051e028e019180a48064602a2019184ba80646075e0191837b806460abe0191814680646058e019180da8064606be019181328064603aa019181a78263a02d70b7500b5c322c02d70c9f00b5c2ff402d705cb00b5c2dcc02d700a300b5c00a402d7000100b5c2ddc02d703d100b5c0f3402d708ad00b5c1aac02d7000300b5c071c02d702d700b5c2dec02d7092d00b5c069c02d706ad00b5c04cc02d7036700b5c05f402d707fb00b5c213c02d702bd00b5c258402d7006b00b5c249402d70cb700b5c2dbc02d7015d00b5c034402d700d500b5c044402d7016b00c8c0a040323034b00c8c15240323032700c8c2a7c03230cb500c8c13140abd016b8427805ae0316016b80e3805ae07a2016b852b805ae132a016b84b7805ae0ac6016b8153805ae0abe016b83d182a1202bb0b7b00aec2dcc02bb02d700aec0b5402bb02bd00aec111c02bb057f00aec27b402bb098100aec0ea402bb050900aec02e402bb08d700aec15ec02bb03dd00aec030402bb09d10608404ce06ce0133816b804ce038e013380be804ce0ff60133815e804ce16e6013384b0804ce16f60133816a804ce11c2013381a2804ce03ee013380fa804ce06ea01338618804ce132a01338491804ce0b8e0133806a804ce054e01338449804ce052204d88001c0004000701c70001c327c00070c8b0001c0af400070b750001c2dcc00070b770001c0f44000703cd0001c1aac000709610001c00a400070b7b0001c0b5c000704470001c15fc000706a90001c328c000700030099c007c026700d30099c03540267013300aec0f7c02bb017f00aec2dbc02bb01b700aec057402d7036500b5c1b7402d704ab04c54057613f2015d80db80576193e015d85b98057617fa015d82e580576088e015d82bf8057616ee015d81e880576079a015d864580576057a015d85ba8057612c2015d800f8057601a6015d806a805760266015d81ef8057601fa015d80888057616f6015d80c580576038e015d8035805760146015d816b8057618aa015d81478057602d6015d81ee8057606d2015d855c805760dee015d8163805761286015d836e8057606da015d80ae80646109e017080bfc1aac02ff08ad00bfc2dcc02ff02d500bfc01c402ff002100bfc0bec02ff06c900bfc26b402ff03c10611405c606c6017180e3805c613f2017183c1805c61286017181de805c606da017181ab805c6066a0171811c811fa02d7044700b5c15fc02d70b7700b5c0f4402d703cd00b5c327c02d70c8b00b5c0af402d70b7500b5c2dcc02d7096100b5c007c02d700d300b5c035402d7013300b5c0f7c02d7013f00b5c053c02d701c700b5c01ac02d70b7b00b5c0b5c02d70bfd00b5c172c02d705b900b5c0bf402d700c900b5c27cc02d706d900b5c2dbc02d7036500b5c06dc02d709f900b5c1b7402d7036d00b5c213c02d708b100b5c265402d70bb100b5c05a402d7023900b5c13ec02d702a700b5c157c02d705cd0325404ce193e013385bd804ce0316013380e3804ce19160133815e804ce16ea013385b9804ce12c2013385bb804ce07a2013381e6804ce115a01338014804ce05aa0133812c804ce124a013385b7804ce00420133817d804ce078201338449804ce153e013384b3804ce0abe01338153804ce0dd6013381da804ce0376013380dc82342003f0029000fc01ac003f0c8b000fc2ff4003f05cb000fc327c003f0b73000fc028c003f0b7b000fc0b54003f0b75000fc2604003f0c29000fc057c003f02b7000fc05a4003f03b1000fc0894003f04fb000fc05ac1091) (ReplayFast.packedGroup 3 0xa30019c0b5c006702d50019c1aa4006700330038c0e0c00e303850038c0ecc00e30b930038c0e2c00e301fb0038c0e3c00e309d70038c0a9400e300510038c322400e307830038c158c00e309c10038c2dbc00e309270038c035400e309e302af400ce0066007185bb801c607a2007181e6801c60d5200718001801c6171a00718355801c6115a00718000801c6005200718035801c6193e007185bd801c616e600718645801c6088e007182bf801c617fa007182e5801c6109e007180388051e01a6014780678051e02d6014782b18051e038a014784418051e07ba014783538051e0192014780a38062e124a018b83568062e0efe0b6e80b5c014417e1014780888051e193e014785bd8051e109e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7185ba801c611c2007180fb801c603ea00718568801c6117200718491801c60ac600718217801c600a200718627801c6089a0071855d801c601de09cc8019c000c00670b8d0019c327c00670c8b0019c0af400670b750019c2dcc00670b770019c0f44006703cd0019c1aac006709610019c22b4006700010019c00a400670bfd0019c172c0067) (ReplayFast.packedGroup 1 0x1c6079a00718456801c6005200718035801c61916007185fe801c60b960071864f801c616e600718051801c616f60071816b801c605aa007182dc801c6088e))))
def a8 : List (Nat × Nat) := [(1,0x1ac4cbc0c00568278122080), (15,0xd625d00b003501800ad04882000bc01d), (25,0x1ac4cbc0c00568278138080), (56,0x1ac4bf00ee06a830015e0ad04e82000bc011), (153,0x3ab1c0cbf017005882bc15a08003e81c40a004f), (174,0x6b132e87142c00ff07c83901a80af04e824410006102f0140040019), (181,0x55408801c40c204f014808003a011), (184,0x1f20ee07603901a80cc06282ec15e0ad04c824411c088), (191,0x6b132e974038a11e08e035013c07f02f00ec04001d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa230004c0f74001307110004c2874001308490004c1874001305670004c0024026700f703de4040e079a0103864f8040e16f60103833f8040e0e260103833e8040e109e0103835d8040e0546010380148040e00d6010385b98040e19160103815e8040e18aa010385bc8040e07a601038081804ce01aa01338088804ce0266014782028051e1112014780e28051e1106014781538051e17aa014784928051e12de0bac8099c327c0267006b0099c322c026706bb0099c1c0c026706790099c1c34026706670099c19fc0267067d0099c00a402670bfd0099c172c02670b730099c028c02670b7b0099c0b5c026702d50099c16e4026704470099c0584026702a50099c01440267088f0099c2cec02670b990099c0a9c0bf90103864f8040e00d6010386458040e0d76010383818040e0cf2010383868040e0cce0103833e8040e0052010385fe8040e0b96010385b98040e01460103816b8040e05aa010382238040e0afe010382dc8040e16f2010381e98040e079e010385de8040e1856010381ee8040e1706010383058040e1106010382028040e00a20103858e8040e02020160804dc327c0137006b004dc322c013706bb004dc1c0c013705b9004dc2ff4013705cb004dc111c01370b73004dc199c0137042f004dc2dec01370001004dc19fc01370713004dc19f40137084f004dc19e4013703d7004dc00a4013702d7004dc0af40137057f004dc1cdc013701c7004dc262c01370995004dc108c01370ca3004dc12ac0137016f004dc1c840137036d004dc159c013707a9004dc282c01370239004dc1204013704fb004dc0b0c0137062b004dc0f740137016d004dc21cc01370171025c400ce115a00338355800ce0e0a00338354800ce18560033806a800ce0bfa00338153800ce132a00338447800ce054a010c8001c0004000700290001c01ac00070c8b0001c2ff4000705cb0001c327c00070b730001c028c000702d70001c2ddc000703d10001c0f34000708ad0001c1aac000700030019c2e340067000d0019c00cc01370367004dc026c0207038b0081c0e3c02070ac90081c0a1c020701030099c033c02670a650099c1334026705630099c0a940267036104014040e193e0103816b8040e071e010381c58040e1592010381438040e0b72010382238040e05b6010385b98040e070a010385fe8040e0b96010381c18040e0baa010381c68040e16ea010383f98040e0766010381d88040e19160103815e8040e12c2010381e68040e115a010380148040e00d6010380518040e16f60103816a8040e18aa010382bf8040e1302010381d48040e17820103815b8040e0572010381ee8040e091e010383788040e059e010381ef8040e152a010383568040e1572010381b18040e14ca010383a08040e028a01038165813d201370033004dc0d9c01370c9f004dc2dcc01370b77004dc0f44013703cd004dc1aac01370003004dc2e340137000d004dc322c013702bd004dc2dd401370961004dc000401370029004dc01ac01370bfd004dc172c013700a3004dc2dec013702d7004dc213c01370071004dc026c020700d50081c033c020701110081c040c026704ad0099c1ab40267066b0099c158c026701c50099c2b4402670839050c4040e193e010385b98040e001a010386458040e057a010385ba8040e12c2010385bb8040e07a2010381e68040e115a010380148040e00d6010385fe8040e0b96010380518040e16f60103816a8040e18aa010382238040e0afe010381478040e0206013381ef804ce0d4e0133807e804ce15720133837b804ce077e01338532804ce058e013382d1804ce050e013384f3804ce050a01338564804ce054e01338602804ce11b2013381a7829ca02070c8b0081c2ff4020705cb0081c327c02070b730081c028c020700290081c0034020702d50081c2ebc02070b7b0081c213c020702bd0081c2dd4020709610081c2ddc020703d10081c0f34020708ad0081c01ac020702d70081c111c0207057f0081c16e40207016d0081c0f74020701330081c249402070b6f0081c278c0207055f0081c26fc0207096f0081c158c0207005104f84026e16ee009b81e88026e193e009b86458026e057a009b85ba8026e16e6009b84b08026e171a009b85bd8026e109e009b80388026e06ce009b80068026e079a009b80148026e00d6009b85fe8026e0b96009b80518026e05aa009b82238026e0afe009b82dc8026e13da009b84c08026e0752009b815b8026e0572009b80a38026e07ba009b80818026e1106009b83568026e1212009b82b18026e0172009b81df8026e00a2009b817b8026e0ab6009b82bd8026e005e009b801c8026e0136018b80808062e0ae2018b81848062e061a018b855d8062e085e018b804c8062e0ebe018b81618062e01ce018b81548062e0abe018b83fa8192a0207006b0081c0e7402070c9f0081c2dcc0207000d0081c2ddc020703d10081c0f34020708ad0081c00a402070c8b0081c2ff4020705cb0081c028c02070b7b0081c0b5c020702d50081c3154020704470081c15fc02070b750081c0a3c0207033f0081c0d8c02070ab90081c2ad4020700510081c0f7c0207018b0081c040c0323010100c8c2ebc032303bf00c8c16040323028300c8c27c4032303d100c8c0f34032308ad00c8c3004032303c500c8c27bc0abd018b864f8062e16e6018b85fe8062e0b96018b807e8062e00a2018b80068062e1916018b815e8062e16ea018b84b08062e0052018b80358062e0146018b816a8062e0b72018b82238062e0dee018b855d8062e0cb2018b81618062e0dc2018b80738062e092a018b818c8062e0c96018b81658062e09ea018b81318062e028a018b85d782c02028f0b7300a3c028c028f02bd00a3c2584028f03a900a3c0b54028f098100a3c0034028f03cd00a3c22b4028f0b7b00a3c16e4028f044700a3c2efc028f08d700a3c2b44028f030300a3c158c028f005100a3c3274028f010300a3c0404028f04dd00a3c0efc028f0a6500a3c0b740b45) (ReplayFast.packedGroup 3 0x9b85bd8026e05ae009b833c8026e0cfe009b833e8026e109e009b839b8026e1832009b835d8026e0e06009b85b98026e05aa009b82238026e0afe009b84568026e0d56009b83568026e18ce009b806a8026e151e009b80ae80f7a00130c9f0004c01ac00130c8b0004c000c001306bb0004c1c0c00130b7b0004c00040013067f0004c1c4c0013067d0004c213c001306790004c1c34001303d70004c00a400130b730004c0b5c001302d50004c111c0013057f0004c2ff4001305cb0004c2de4001303d30004c00cc0013009b0004c30f4001301030004c2e0400130b370004c2d7400130c2b0004c034c001300cf0004c04fc00130af50004c05ac001302a50004c1014001303490004c220c0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4470081c2dcc020706670081c10bc0207070d0081c00a4020700a30081c0b54020702bd0081c15fc02070b790081c0f4c020703cf0081c2ef4020703a90081c0f7402070c110081c0f7c02070c4b0081c2a3c020701490081c0544020709c30081c1bdc020708930081c0b1c0207008f0081c1364020705310081c2d2c020702910081c0d5c1545) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb7b0081c19fc020709950081c0a9c020702d70081c19e40207084f0081c01ac020707370081c306402070c8b0081c1aec020707030081c16e402070bfd0081c172c0207) (ReplayFast.packedGroup 0 0x2070c9f0081c19f40207))))))
def a9 : List (Nat × Nat) := [(1,0xd6265e06002b413c080), (4,0xd620c00568278138080), (25,0x358997cba00e406a033c18a0af056827813808404001840bc0540278114040004), (77,0x1ac4cbe65d2e807141f20af04f0274122080030814007c020), (129,0x358997cbf216006002bc15a09d048820005201f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x980ac8002607be000981ee8002604b2000983b680026073a00098004800360cfa000d833f800360cf2000d84248003610ae000d847b80036147e000d8135800361096000d847d800360d6a000d84a98130a001304470004c15fc00130bfd0004c172c00130c8b0004c000c001301590004c0f74001303690004c01ac001301570004c0f7c0013076d0004c327c00130b7b0004c0004001302590004c0b4c00130b730004c0b5c001302d50004c0af4001302db0004c16e400130b750004c2ddc001303d10004c0f34001308ad0004c1aac001309610004c0024001b03830006c0ec4001b03b30006c2e4c001b038b0006c07ec001b038f0006c271c001b097b0006c2784001b05d50006c2df4001b05310006c2b44001b055f0006c2e34001b05630006c014418a1000985bb8002607a2000981e6800260d5600098223800260afe000985fe800260b9600098645800260006000980ac8002607ba000980358002602ae000981ef800260eda0009864f8002616f6000980008002604b2000981698002616e600098441800261092000982b18002604b60009800480036001a001785c68005e0216001780288005e10ae001783ce8005e02da001784e28005e054e001784848005e0d5a001784038157a001b039d0006c1de4001b0cbb0006c0da4001b0b7b0006c0964001b02d70006c071c001b017d0006c005c001b09250006c32dc001b04450006c003401370325004dc0d2c013708e1004dc107401370531004dc215c013704bd004dc09ec147d000d80e3800361106000d81b6800360c9a000d82ff80036086a000d80dc81072001304470004c15fc00130bfd0004c172c00130c8b0004c000c001301570004c0f7c0013006b0004c0564001303dd0004c1db4001308490004c096c00130b770004c0f44001303cd0004c1aac001302d30004c000400130c9f0004c2dec00130b730004c0b5c001302bd0004c0554001306a90004c0034001301410004c2e340013016d0004c12ac1315000380008000e0052000380358000e1916000385fe8000e0b960003864f8000e16e6000380518000e16f60003816b8000e05aa000382dc8000e088e000385bc8000e07a600038001800260cfa0009833f800260cce0009835d800260e1a0009842780026085e00098381800260012009b85688026e013600f3861e803ce01e6014781e68051e080a014780a3805761702015d859b8057600a2015d80b0805760202015d808782eca028f0c9f00a3c01ac028f0c8b00a3c1aec028f070300a3c1c34028f066700a3c19fc028f067d00a3c00a4028f0bfd00a3c172c028f0b7300a3c028c028f0b7b00a3c0b5c028f02d500a3c111c028f057f00a3c16e4028f014700aec035402bb014f00aec044402bb016100aec0a9402bb005100aec223c02bb0b9900aec0a9c02bb07d500aec312c02bb045500aec07a407bd014781b38051e193e014780358051e19160147835d8051e0e06014782dc8051e17fa014782e58051e088e014785b98051e0cce014782178051e0cf20147833f8051e0cfa014780148051e0146014785bd8051e05ae0147816a8051e0afe014784c08051e177a014781d48051e056e014781ee8051e0206014781ef8051e151e014780998051e0292014780a88051e005a0147837b8051e054a014780288051e011e014786368051e166a0147826c8051e030a014781488051e0fee0b2e8099c327c0267006b0099c322c026707030099c31141895010381ce8040e0eda0103813f8040e1976010384248040e0d8a036c8079c327c01e70b730079c000c01e7070d0079c026c01e70c3d0079c2dec01e7067f0079c000401e7067d0079c213c01e7006b0079c002401e70ad10079c322c01e706bb0079c1c0c01e705b90079c2ff401e705cb0079c111c01e706670079c10bc01e700290079c0b5c01e702d50079c15fc01e70b790079c22b401e706ab0079c1abc01e700bb0079c0a9401e700510079c223c01e705630079c0a9c01e700f30081c03540207014f0081c1f5402070c4b0081c102c020701e901ef403ce193e00f385bd803ce000600f3833e803ce0cfe00f38000803ce17fa00f382e5803ce191600f3816a803ce05ae00f385b9803ce005200f38386803ce013600f3861e803ce0b7200f38223803ce0cce00f38217803ce00d600f3835d803ce0e0600f38357803ce017600f38152803ce111e00f38153803ce109e00f38004803ce15a200f38028803ce0ac600f38355803ce014600f382bf803ce130200f381d4803ce01e6010381ef8040e1896010383e68040e02920103836d8040e061a04d88079c322c01e70bfd0079c172c01e70c9f0079c2dcc01e700a30079c00a401e7006b0079c000c01e706bb0079c1c0c01e703a90079c0ae401e704470079c15fc01e702d70079c0b5401e70bbd0079c0f7401e709810079c0adc01e7009b0079c1abc01e7067f0079c1c3401e70c3d0079c16e401e706670079c10bc01e700bb0079c014401e702a50079c1aac01e70b7b0079c000401e7067d0079c213c01e700090079c2b4401e706790079c0a8c01e7016d0079c155401e70579063c4026e193e009b85bd8026e0006009b833f8026e0002009b833e8026e109e009b80358026e0012009b85688026e1916009b835d8026e0e06009b833c8026e0cce009b80148026e17fa009b82e58026e16e6009b80518026e05ae009b816a8026e057a009b82238026e0afe009b85bc8026e07a6009b81e78026e16ea009b839b8026e132a009b860c8026e054e009b804d803ce079a00f38202803ce01e6010385de8040e0206013381ee804ce0c0e01338608804ce151e03de8079c327c01e70b7b0079c265401e702a70079c05f401e701c70079c01ac01e70c8b0079c1c0c01e704470079c0ff401e705b90079c2ff401e705cb0079c2dcc01e7042f0079c028c01e702d70079c0af401e7057f0079c053c01e701110079c312c01e706f70079c0f7c01e702c70079c304401e707e30079c0f7401e701bb0079c03cc07e9) (ReplayFast.packedGroup 3 0xc9f0001c2dcc0007055d0001c2dd4000702d50001c0b5c000701f70001c07d4000709230001c196c00070bfd0001c172c00070c8b0001c00a400070c2f0001c04fc000700e10001c0444000700d10001c034c000708b90001c1174000702b30001c03fc000700010001c028c000702bd0001c16e4000704470001c2624000702fd0001c0324000702a50001c204c000703490001c333c000706ad0001c0b84000705df0001c13f4000703f10001c10f40007052f0001c2dbc00070a6d0001c269c0007007d0001c186c000700990001c023413990001803580006193e000185bd8000605ae0001864580006057a00018223800060afe000185fe800060b96000180008000e0006000981698002602ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3816a8000e1916000382238000e0afe000385fe8000e0b96000382dc8000e16ea000380fb8000e03ea000381b98000e06ea000386178000e12460003845c8000e01b20003832d8000e0006000981ee8002606d2000982bc800260aaa0009855a800260abe000985b78002606c200098409829fa00070b770001c0f44000703cd0001c22b40007) (ReplayFast.packedGroup 1 0x385bb8000e0aba000381e88000e079a000384568000e0052000380358000e193e000385b98000e05ae))))
def a10 : List (Nat × Nat) := [(0,0x358830015a09e), (1,0x1ac4cbc0ff06a830015c0ad048821010001d), (129,0x3fc1fa0f907203601a80c505782b413a084), (153,0x35897e42fc0fd072030015e08003f81900a801f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4381b38010e16f60043816b8010e0fba004380d08010e02fa0043821c8010e129e004380ca82a0a002f0b73000bc0af4002f09ed000bc1c0c002f02d7000bc30c4002f06ad000bc0d8c010d000385fe8000e0b960003864f8000e16e6000385bb8000e0aba0003807f8000e07a2000381e68000e115a000380148000e1916000380518000e05aa000382dc8000e088e000380018005e171a001786588005e001e0017800b8010e019e004380888010e01b2004380b58010e181e0043847c8010e089e004382b18010e050e0043826b8010e09e2004381638010e06920043814f8010e008600f38231803ce06ca0b6e800bc0004002f0c9f000bc2dec002f0b75000bc2ff4002f05cb000bc322c002f0029000bc2ddc002f03d1000bc0f34002f08ad000bc000c002f0b8d000bc32c4002f0b73000bc1574002f000f000bc0034002f084d000bc03fc002f006b000bc028c002f02d5000bc0af4002f0447000bc15fc002f09ed000bc2604002f09c1000bc296c002f0c29000bc15b4002f0703000bc0fe4002f02b7000bc0e74002f016d000bc2744002f03a9000bc0f7c002f02b9000bc030c002f057b000bc1584002f02ff000bc0c04002f00170079c03cc0283015100a0c043c0283053500a0c13d40283009900a0c01bc028302cf00a0c0ab40283059705b7403ce16ee00f382ae803ce00d600f38645803ce17fa00f382e5803ce193e00f385b9803ce014600f385bd803ce05aa00f3834c803ce088e00f381d5803ce0cb200f38161803ce153600f383f2803ce054e00f38037803ce0d2600f3848282dba002f0447000bc15fc002f0c9f000bc2dec002f006b000bc00a4002f02d5000bc322c002f0bfd000bc172c002f0b73000bc028c002f02bd000bc2704002f0b75000bc2ddc002f03d1000bc0f34002f08ad000bc000c002f0b8d000bc32c4002f055d000bc003c002f000d000bc30a4002f016d000bc0f7c002f0a5b000bc27b4002f056d000bc2744002f0563000bc05ac002f0145000bc04040135000d85b98003605ae000d816a8003603ee000d80fa80036185e000d80678276200070b770001c0f44000703cd0001c01ac00070c9f0001c2dcc000702d70001c322c000704470001c15fc00070bfd0001c172c000705b90001c2dd4000700030006c0f7c001b00cb0006c0034002f0369000bc005c01e7001f0079c053c01e701110079c03cc0283010b00a0c072c0283007d045a4042e112e010b82ae8042e07a2010b85b98042e1026010b82b18042e0756010b82268042e01de09d08079c01ac01e70c9f0079c0b5c01e7009b0079c072c01e703610079c1d4c01e704430079c0db401e7025103374026e0002009b864f8026e16f6009b84268026e16e6009b86458026e0196009b85fe8026e0b96009b85bb8026e0aba009b807f8026e07a2009b80358026e0146009b816a8026e0b72009b82238026e1026009b82b18026e0756009b82278026e0cb2009b83148026e0dc2009b83258026e0632009b82708026e054e009b803a8026e00de009b83498026e10ee009b85b78026e1366009b80ce8163a002f000d000bc327c002f0b73000bc322c002f0447000bc15fc002f0003000bc0f7c002f00cb000bc2ddc002f055d000bc0f44002f03cd000bc0004002f0029000bc01ac002f02d7000bc0b54002f02bd000bc2ff4002f05cb000bc16e4002f0b75000bc0acc002f01f7000bc07d4002f0c2f000bc22e4002f00d3000bc053c002f0111000bc005c01370ccf004dc1ab40137007d004dc2dbc0137006f004dc191c013708cf004dc269c0137011702e1401f606c2007d80e5801f60692007d841a801f6049a0a00800bc0b54002f02d7000bc07dc002f01f5000bc22e4002f055d000bc0f44002f0b73000bc204c002f0563000bc0eac002f044d000bc03bc1399000d8223800360afe000d80018003607be000d85fe800360b96000d864f8003616e6000d85bb800360aba000d807f800360002000d80148003600d6000d8645800360146000d85bd8003605ae000d816a80036057a000d82dc8003607ba000d84e0800360962000d8535800360222000d85b7800360012000d84af800360396000d81b080036143e000d832880036109a000c8001c2ddc000703d10001c0f34000700010001c01ac00070c9f0001c2dec000702d70001c0b5400070c8b0001c111c0007057f0001c2dd4000708510001c092c00070003000bc1524002f045f000bc2384002f08df000bc1c0c002f03f9000bc057c002f00d3000bc005c00fb027f003ec28fc00fb016d003ec259400fb026b003ec1ab400fb0b6f003ec1dbc0ac10017864f8005e00060017822f8005e11c2001780358005e1916001785ba8005e05aa001782a48005e05ae0017846f8005e0e06001780af8005e027e001780888005e01a6001781fc8005e064e001781a58005e16f6001780008005e0496001784288005e17fa001782e58005e16e6001785bb8005e0aba0017807f8005e0052001780518005e057a001782238005e0afe001782dc8005e07ba001780048005e0396001781b08005e0a52001783288005e1092001780f58005e12be0017848f8005e04e6001785b78005e0c5a05608001c327c00070b7b0001c00040007024b0001c214400070bfd0001c172c00070b730001c2ddc0007055d0001c03fc000703d10001c0f34000700290001c01ac00070c8b0001c028c000702d70001c0b54000704470001c15fc00070b750001c000c002f000d000bc09fc002f0a3f000bc1ecc002f016d000bc28dc002f026b000bc0a9c002f0c29000bc212c002f0a41000bc204c17b1000d8458800360312000d82ae8003601fe000d81e880036079a000d8456800360146000d815e80036088e000d82bf800360b72000d81ee800361382000d817e800360192000d8069800360222000d8281800360012000d80e58003612fe000d80d1800360d5a000d81708003609fa000d81f880036110a000d82218003602ea04848004c0f44001308130004c19540ac5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcb10079c0d9c01e705b90079c111c01e705630079c050401e701010079c042c01e501418014805061916014185fe805060b960141864f8050616e601418051805060cd601418607805060d5a0141814381a5a01e70c9f0079c2dcc01e70b770079c157401e700010079c0f4401e703cd0079c000c01e706a90079c322c01e70bfd0079c172c01e700a30079c00a401e7006b0079c0af401e70b750079c27b401e707030079c0ea401e702b90079c005c01e700430079c2e3401e7000f0079c32c401e700ff0079c0b5401e704470079c15fc01e706990079c16e401e7044f0079c196401e700090079c0b1c01e7008f0079c0f7401e706f10079c0f7c01e7009b0079c2a6c01e701450079c0a9c174d) (ReplayFast.packedGroup 2 0x79c327c01e70b730079c2ddc01e7055d0079c000401e703d10079c0f3401e700030079c1aa401e70c8b0079c2ff401e705cb0079c028c01e700290079c01ac01e702bd0079c2dd401e709ed0079c1c0c01e703a90079c0ae401e700170079c010c01e70b8d0079c003c01e7))))
def a11 : List (Nat × Nat) := [(1,0x35899781c80c005702b410001d), (4,0x1d58e066340b802b815008003e81c40dc050), (6,0x6b132e955038a0d504001c40c2030010007402200e), (11,0xd6265d2e807142c00f906a82b413e09d04001840a0020), (33,0xe283901b80d4056827c13a091), (62,0x3f41f20e405d82b4152091), (77,0x6b132f05f82e00e406a030015c0ad054021010007f), (121,0x6b132f05801c80c005702b4150080), (133,0x3ab1c0ccba6340e285c015c0a804282000e2061)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23b000cc157c003302a5000cc212c00330a7f000cc0974003300d9000cc2024003302b701d34003e193e000f80358003e1916000f85ba8003e0006000f83f98003e0e06000f85bb8003e07a2000f81e68003e115a000f85b98003e0aba000f85c98003e0cb6000f816a8003e05ae000f80fd8003e0766000f81d88003e057e000f85fe8003e0b96000f807f8003e0052000f80518003e0b72000f82238003e001e001985c6800661962001986278006617fe001981d5800660032001f80678007e01c2001f86078007e17f20ab2800cc327c0033006b000cc322c00330b75000cc1fcc00330703000cc0ecc003303b1000cc00a400330bfd000cc172c00330b73000cc028c003302d5000cc2604003303a9000cc02040033008f05964003e0002000f864f8003e16f6000f816a8003e05ae000f80018003e03f6000f838e8003e03f2000f84268003e16ee000f81e88003e079a000f84568003e16e6000f82ae8003e1726000f832d8003e0766000f81d88003e057e000f85fe8003e0b96000f807f8003e052a000f800c8003e0d52000f85e78003e135e000f844f8003e054a000f80e58003e17e6000f80838003a00330c9f000cc01ac00330c8b000cc2dd400330003000cc1fcc00330703000cc0b5c0033038f000cc0e24003302d5000cc07ec003301f9000cc2e4c003303b3000cc0ec4003302bf000cc2ddc003303d1000cc0f34003308ad000cc00a4003302bd000cc007c003300d3000cc034400330111000cc003c00330361000cc072c003309fb000cc280400330533000cc19bc003306ad000cc2dbc003303c5000cc0a0c003309a7000cc22ac00330019025b4003e0aba000f81e88003e193e000f85b98003e1916000f85fe8003e0b96000f82dc8003e088e000f84098003e0ac6000f81d58003e089a000f807782cb200070bfd0001c172c00070c9f0001c2dcc00070b770001c1574000700ff0001c0f44000703cd0001c0004000700290001c01ac00070c8b0001c028c00070b7b0001c0b5c000704470001c15fc000700030007c0b4c001f01570007c0564001f03df0007c0f74001f08510007c092c001f0a3f0007c1db4001f026d0007c09ac001f08490007c2dbc001f025b0007c11cc001f02a70007c07ac001f055f0007c0ba4001f000f0032c0194010b016d0042c212c010b06ad0042c2904010b06b102b140196079a006581b98019613fa00658429801960d5a006583588158a001f0c9f0007c0b5c001f0c8b0007c0af4001f006b0007c0e74001f0b7b0007c1db4001f08490007c23dc001f08510007c111c001f057f0007c0004001f024b0007c28fc001f026b0007c09b4001f03690007c0f34001f01890007c003c00cb06a90032c05f400cb0aed0032c212c00cb00430032c23ec00cb027b0032c005c00cb057d0032c0c940a35000f864f8003e16f6000f80008003e0312000f81258003e10a2000f80358003e0eda000f84248003e04b6000f82398003e054e000f816b8003e1916000f815e8003e073a000f847b8003e0582000f82238003e0afe000f851f8003e04d6000f81368003e059e000f85fe8003e0b96000f85b98003e01fe000f81e68003e115a000f816a8003e16ea000f817d8003e001e006580b6801961096006583568019611f60065800b801960a920065844b8019611be0065861c80ff2002f0b7b000bc0b5c002f08b1000bc0db4002f021f000bc08340985000f85b98003e05ae000f816a8003e03ee000f80fa8003e06e6000f84918003e1202000f84298003e0cb6000f80208003e0ac6000f837e8003e00d200648001c2ff4000705cb0001c327c00070b730001c2ddc0007055d0001c03fc000703d10001c0f34000708ad0001c0004000700290001c01ac00070c8b0001c028c000702d50001c16e4000704470001c2dd4000700030007c1aa4001f03670007c005c001f00cf0007c0444001f00d90007c026c001f0b8d0007c32c4001f000f0042c303c010b0ab30042c0eac010b044f0042c1964010b02870042c0244010b02830042c021401e702c30079c0b1c01e709d10079c03cc0283034900a0c0d840283046300a0c128c0283029f00a0c0a6c09ad00f385b9803ce0aba00f38007803ce05aa00f385d7803ce07a200f381e6803ce115a00f382dc803ce088e00f382b1803ce174e00f3815381d8201370b77004dc0f44013703cd004dc000c013706a9004dc005c013700cf004dc0384013700f3004dc04440137014f004dc2ff4013705cb004dc327c01370b73004dc1574013700ff004dc00040137006b004dc322c013700a3004dc2dec013702d7004dc0b5401370447004dc15fc013705b9004dc2dd4013707dd004dc068401370189004dc26bc013702a5004dc072c013703ab004dc196401370563004dc00240137010b004dc039c013703dd004dc026c028308b100a0c0db40283064b00a0c0f7c0283070900a0c081c0f0d00f385fe803ce0b9600f3864f803ce16e600f385bb803ce0aba00f3807f803ce07a200f381e6803ce115a00f38000803ce005200f38645803ce014600f3816b803ce05aa00f385ba803ce11c200f381a2803ce08ba00f380fb803ce03ea00f381ba803ce124600f3832d803ce01e6014185c6805061962014186078050617f205f88079c06840eed001785bb8005e07a2001781e68005e0006001783548005e17fa001782e58005e193e001785b98005e0aba0017807f8005e0002001780148005e00d6001786458005e0146001785bd8005e05ae0017816a8005e057a001782238005e0afe0017834c8005e16ea001784f68005e1302001783818005e056e001781d48005e05720017800b803ce008600f385c6803ce196200f3807980506147a01418356805060172014182ad8050611ae014182bd8050607ba0141818580506073a014180bc8050607be014180a08051e02a2014782708051e00de0147803a8051e0d260147830b82dba0283055d00a0c028c028303ab00a0c1964028302c300a0c2a6c028307e500a0c09940d25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf84278003e0002000f80c68003e16ee000f81e88003e079a000f80148003e1916000f85fe8003e0b96000f85b98003e0146000f816b8003e05aa000f815e8003e16ea000f80e38003e135e000f82cd8003e0d52000f85b78003e001e001984c580066034600198614800660d5a001980698006601a2001980a78006605c2001983b7800660032001f81928007e0a92001f822f8007e11be001f84d38007e0a02001f82af8007e03ce001f82208007e076a001f80dd82342003301c7000cc111c0033057f000cc320400330995000cc25c4003303df000cc0a9c0033055f000cc03f4003300cb000cc1edc00330a81000cc01e40af5000f81e88003e079a000f816b8003e16f6000f80e38003e135e000f83548003e16e6000f816a8003e088e000f82bf8003e0566000f84708003e08ba000f80fb8003e03ea000f86178003e1902000f84ca8003e12e2000f845c8003e0e7e000f80a78003e07be000f81538003e0e1e055e8001c2ddc000703d10001c0f34000708ad0001c00a40007006b0001c322c00070bfd0001c172c00070c9f0001c2dcc000700a30001c0b5c000702d50001c0af4000704470001c15fc000705b90001c2dd40007055d0001c000c001f02bf0007c2e4c001f07f30007c0e2c001f01f90007c0e24001f065b0007c1c0c001f000f000cc0b4c00330157000cc0564003303df000cc0f74003309e1000cc1bc400330523000cc0da4003309c7000cc2dbc0033080d000cc0ae40033) (ReplayFast.packedGroup 0 0x3e0006000f864f8003e16f6))))
def a12 : List (Nat × Nat) := [(1,0x6b132f030015c0ad), (7,0x1ac4cbc0e406002b4122080), (11,0x38a10007e83d01dc0e406f03501900c6056824411c084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1981d9800661726001983f9800660716001980fd80066071e0019800c8018e0d52006384c78018e06ce006385c68018e1592006382c48018e050e0063803180196019e006582668019609c6006581528019600a200658141801960dba006582b1801960c1a006580e18295a00c701770031c327c00c7006b0031c322c00c707030031c000400c700290031c2ff400c705cb0031c2dcc00c700a30031c0b5400c704470031c15fc00c70b750031c260400c70bc10031c0ea400c702b70031c0f7400c702b90031c1bc400c703df0031c2a5400c706ad0031c0cfc00c7019f0031c0d8c0e5d0019864f8006600d6001986458006616ea00198007800660fe600198381800660b72001982238006605b6001985b980066070a001985fe800660b96001981c1800660baa0019816a8006605ae001980fc800660716001981d98006607620019815f800660006001981518006616ee001981e8800660002001985bd8006618aa001982bf800660032006380a78018e022200638031801960ac6006582ca80196038a006581b080196137a006585b7801961006006582af8019606d2006581ee801961312006581e180196139e03de8031c327c00c7000f0031c0ec400c703b30031c2dd400c707f30031c0b5400c702d70031c07e400c700190031c04fc00c700db0031c044400c700cf0031c034400c700d30031c01ac00c70c8b0031c1c0c00c705b90031c111c00c702db0031c2dcc00c703850031c2ff400c705cb0031c0e0c00c705d50031c0e3c00c701fb0031c0e3400c7038b0031c2e4c00c702bf0031c000c00c70b770031c0f4400c703cd0031c22b400c700010031c00a400c700a30031c15fc00c7016b0031c1bdc00c70b8d0031c071c00c707830031c2dbc00c702fb0031c019400c700710031c0f7c00c700850031c0f7400c703690031c209c00c707fb0031c0a7c00c701b90031c0a1c00c703f10031c008c00c707550031c132400c702b90031c0bac00c7048f0031c0b3c00c5008582dc80216088e00858064802160b6200858096802160c5a008583d580216022e057a8038c071c00e303d10038c0f3400e30b7b0038c0af400e301ed0038c096400e30a2f0038c1bac00e307310038c068c00e301b90038c234400e306ad0038c157c00e302e10038c1404134d006586458019617fa006582e580196193e006585b98019601460065816a801960b7200658223801961576006582268019601de0b2c800cc00a400330c9f000cc2dcc003302d5000cc322c00330a5b000cc15b41659000f80018003e16ee000f81e88003e079a000f80008003e0052000f80358003e1916000f85fe8003e0b96000f864f8003e16e6000f80518003e05ae000f816a8003e0b72000f82238003e16ea000f800c8003e0696000f82a48003e08be000f844b8003e0652000f846f8003e085e000f83818003e001e006583548019606ce0065856480196058e0065800f801960572006581d48019602220065837b8019609aa00658268801960ac60065816180196054a006581b082482003f0329000fc0cac003f094f000fc066c0979000f800c8003e001e001f85c68007e0006001f85bb8007e07a2001f81e68007e115a001f80008007e0052001f80358007e193e001f85bd8007e16e6001f86458007e18aa001f85fe8007e0b96001f85ba8007e003e006580678019613aa006580b580196139e006582b180196110606a6800cc003c00330b8d000cc000c00330b77000cc0f44003303cd000cc22b400330001000cc00a40033006b000cc322c00330bfd000cc172c00330c9f000cc2dcc003300a3000cc0b5400330447000cc15fc003305b9000cc006400cb00cf0032c044400cb00650038c158c00e3016b0038c014400e306a90038c2acc00e30c9d0038c242400e300790038c0f7400e3076904314019600020065803580196193e006585bd80196038a0065844180196190206a6800cc006400cb000f0032c2e3400cb00030032c327c00cb0b7b0032c213c00cb00010032c063400cb0b770032c0f4400cb03cd0032c22b400cb00290032c01ac00cb0c8b0032c2ff400cb05cb0032c2dcc00cb00a30032c0b5400cb02bd0032c111c00cb057f0032c2dd400cb09ed0032c260400cb07030032c0adc00cb03a90032c0ae400cb001f0032c1aa400cb0a570032c158c00cb00510032c019400e303df0038c1ae400e300790038c2acc00e301010038c196400e100798141801e613d609088038c2dcc00e300fd0038c014400e30b7b0038c213c00e308ad0038c028c00e302d70038c0b5400e305b90038c111c00e306f70038c2aec00e3044d0038c0b1c00e302c30038c1b8400e300e70038c0c6400e3064b0038c01c400f30287003cc061400f30177003cc2b5c00f3036d003cc1c4400f30145003cc07fc00f301b1003cc13d400f302cb024f401c606ce0071815b801c60d2e00718564801c60d5a007181a8801c60fd2007181308125200cb06a90032c0adc00cb02d70032c0b5400cb04470032c15fc00cb0ba30032c040c00cb00b90032c235c07b9001f86458007e17fa001f82e58007e193e001f85b98007e0146001f80148007e00d6001f815e8007e16ea001f84f68007e0e06001f81d48007e05aa001f84c08007e0032001f80078007e171a001f80018007e16ee001f81e88007e079a001f84568007e088e001f82bf8007e0b72001f84e08007e1852001f80618007e1106001f80ad8007e0af6001f82b18007e07be001f81808007e02d6001f80288007e01fa001f80a28007e0202001f832c8007e17fe001f855d8007e09ea001f818c81b820033000f000cc2e3400330003000cc327c00330b7b000cc213c00330b77000cc0f44003303cd000cc22b400330001000cc00a40033006b000cc2dcc003302d7000cc0b5400330c8b000cc2ff4003305cb000cc2dd4003308e1000cc1174003301f7000cc07d400330071000cc248c003306a9000cc16240033000d000cc0a9400330051000cc320400330563000cc220c0d4d) (ReplayFast.packedGroup 3 0xf83778003e07ea000f853c8003e0522000f81b48003e0582000f817d8003e16ce000f841a8003e037a000f81388003e069e01de8001c00040007006b0001c327c00070b7b0001c0b5c000702d50001c322c000704470001c15fc00070bfd0001c172c000700030007c003c003302d3000cc055c00330159000cc0f7c003303dd000cc07b400330259000cc092c00330701000cc1db400330473000cc09ac0033025b000cc097400330849000cc07e41095000f864f8003e16f6000f80008003e0006000f80c68003e16ee000f81e88003e079a000f84568003e0052000f80358003e1916000f85fe8003e0b96000f85b98003e0146000f816b8003e05aa000f862a8003e16ea000f8007800660762))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf80678003e00d6000f83818003e088e000f833e8003e0cce000f81fe8003e0b72000f85fe8003e0b96000f82178003e0002000f80518003e16f6000f82bf8003e02d6000f837b8003e02c2000f83578003e054a000f83f58003e009a000f839a8003e167e000f80d18003e0122000f80478003e01ee000f807a8003e163e000f83aa8003e07ba) (ReplayFast.packedGroup 1 0xf84568003e193e000f816a8003e0006000f833c8003e16e6000f86458003e0d76000f80148003e05ae000f86158003e0222))))
def a13 : List (Nat × Nat) := [(1,0x35899781800ad), (7,0x35897401800ae056820005201d), (15,0x1b80c505e027c13a085), (60,0x2fc03e41b00a804f8274120009), (66,0xd6217c08e02000fe07d03881b40c205402780ec04001d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf833e8003e0052000f80358003e16e6000f816b8003e05aa000f86458003e16f2000f81e98003e079e000f82db8003e0d46000f85fe8003e0b96000f82da8003e1856000f80078026607a20099820480266016e009981a48026606c20099803f80266054a0099803180266009e0099844c80266013200b9805c8030e06d200c383ab8030e00e200c3840a8030e0f1600c381cd812ba01730c9f005cc0b5401730003005cc19e401730b73005cc322c017306bb005cc00a4017302d7005cc30ac0173014f005cc0a4c01730001005cc2dec0173084d005cc0fe40173006b005cc1c0c017305b9005cc2ff4017305cb005cc111c01730667005cc10bc0173067f005cc1c74017300a3005cc0af40173057f005cc0f74017300b90061c0f7c01870bd50061c29ac018700750061c0a9c01870b390061c115401870af3063f402e6191600b98064802e605fa00b98001802e6193e00b9816b802e605aa00b98157802e60cba00b985cc802e60e1a00b985bc802e607a600b981e7802e60b6e00b98351802e60b6a00b985b9802e6113200b981a4802e60cf200b9835d802e6005200b98615802e6027e00b98070802e601b600b98069802e6052600b98000802e616f600b98426802e607f200b98035802e60e0600b98223802e60cfa00b98333802e607fa00b982dc802e617fa00b982e5802e6085e00b9833f802e60e3a00b98428802e600e200b981b2802e6167200b98316802e60aee00b982b0802e607ea00b98139802e60c3a00b98380802e607e200b980f5802e609fa00b9822a802e6022607ee804cc01ac01330361004cc0d2401330c9f004cc0b5401330003004cc19e401330b73004cc322c013306bb004cc00a4013302d7004cc30ac0133013f004cc0384013300df004cc053c013300d1004cc034c01330293004cc000401330b7b004cc213401330703004cc16e401330bfd004cc172c01330447004cc199c0133042f004cc19fc0133067d004cc0f5c0133057f004cc2de4013303d3004cc0f3c013306b5004cc159c01330251004cc1b2c01330593004cc128401330609004cc144c01330207004cc022c013303dd004cc0e7401330369004cc023401330ca5004cc1f940133035b004cc0f7c013301cf057e401fe01c2007f8088801fe0d76007f8381801fe0b72007f8223801fe16e6007f8333801fe085e007f8386801fe0146007f816b801fe05aa007f81e9801fe079e007f82db801fe0d46007f82bf801fe0b6a007f852a801fe17fe007f855d801fe07ba007f805c801fe055e007f83a9801fe0cba007f844c801fe0f4e007f803f802660dde0099818d8026201730447005cc15fc01730111005cc199c01730a55005cc0f74017305b9005cc0b5401730b73005cc2aec0173014f005cc10bc01730679005cc1c34017306bb005cc19f4017303d7005cc2dec017302d7005cc0f4c017303cf005cc16dc017306a3005cc16d4017306b5005cc159c0173008d005cc0064017303df005cc226401730075005cc1cdc017301cb005cc31c4081500b785bc802de001e00b78204802de07a200b7864f802de05aa00b78001802de0cf200b785b9802de191600b7835d802de005200b7816b802de185600b7809f802de01c200b780a7802de01a200b78069802de000200b785bd802de109a00b78035802de0e0600b782dc802de17fa00b782e5802de088e00b78333802de085e00b78386802de0cfe00b7833e802de07ae00b782bf802de00f600b78152802de0efa00b78408802de0e6a00b783f5802de115a00b780d1802de0d6a00b782b3802de0cb600b78356802de011600b781ee802de011a00b781ef802de00ea00b78205802de0c3200b78425802de013600b785b8802de033209b2804dc2dcc0137006f039d401d600ea070e8046c2144011b076d0046c28fc011b027f0046c2124011b026b0046c23ec1095008b81708022e16e6008b80518022e05aa008b817e8022e0f5e008b82ee8022e0c3e008b83d08022e011a008b81768022e0622008b804c8022e11aa06da803dc038400f70111003dc327c00f7006b003dc322c00f706bb003dc1c0c00f705b9003dc2ff400f705cb003dc111c00f70b73003dc199c00f7042f003dc1c3400f700a3003dc0b5c00f702d5003dc058400f70bff003dc2aec00f70b87003dc196c00f70019003dc197400f707a7003dc01fc00f706ef003dc0c6c013100198070800660222001985b98006605aa0019837f8006601160019837780066062a00988007c327c001f02d50007c000c001f06790007c2dcc001f0c8b0007c1aec001f00290007c0b5c001f0c2b0007c0444001f00cf0007c0004001f0b7b0007c2134001f067f0007c1c74001f070d0007c19f4001f006b0007c2ff4001f05cb0007c028c001f03cd0007c22b4001f000f000cc158c00330349000cc0d8400330019003dc0a9400f70063003dc331400f706af003dc162400f70065003dc0abc00f7065d003dc01ec01370757004dc01c401370815004dc1e2c0137039b0257401ee193e007b816a801ee0006007b833c801ee16e6007b8645801ee0d76007b8014801ee05ae007b8615801ee027e007b806e801ee01a6007b8035801ee0e06007b8223801ee0afe007b85fe801ee0b96007b82dc801ee06ca007b85b8801ee0026007b81b480f720027070d0009c2dcc002700a30009c032400270a6d0009c18b4002700e50009c01ec002706db0009c02dc002704f70009c297400270013004dc008c0ea9007181b0801c6069200718339801c60cea0071810f801c6110a00718388801c606620071819b811b200cb03610032c0f5c00cb0b730032c1ad400cb05670032c094400cb0bb70032c0a0c0941006381528018e06c20063833c8018e0cfa0063816b8018e0fd60063835a8018e088600638128819ba00330349000cc19e400330667000cc19f400330b73000cc0b5c003302d5000cc111c0033057f000cc16e400330c0d000cc295400330abb000cc072c003303dd000cc0b0c00330753000cc110c0941) (ReplayFast.packedGroup 3 0x465005bc10dc016f021f005bc0e64016f0815005bc1e2c095d009981e6802660d5200998456802660d7600998381802660b72009982238026616e60099833380266085e0099833c802660cfe0099833e80266052a009980518026616f60099816b8026605aa009982bf80266013200b78016802de02c200b7852a802de019e00b78070802de0ac600b781ee802de02f200b781ef802de15f600b78357802de03960c1c804cc19e40133070d004cc19fc0133067d004cc2dcc013302d7004cc0b5401330101004cc043c01330111004cc0ea4013302b9004cc010c013306af004cc16241765000f80008003e193e000f85bd8003e0006000f833c8003e109a000f833f8003e0e3a000f83868003e0d76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb9816b802e6191600b985fe802e60b9600b981e6802e60d5200b981b3802e6013200b98152802e6135e00b983be802e6069200b981b0802e6016e00b9835a802e60eae00b98038802e6102a00b983c5802e6073604ae805bc0d84016f0349005bc0a94016f0367005bc0944016f0671005bc2004016f0533005bc1c44016f0177005bc2014016f) (ReplayFast.packedGroup 1 0xb98007802e6000200b9864f802e616f600b98001802e60cf200b98426802e60cfe00b9838e802e60cfa00b98014802e600d6))))
def a14 : List (Nat × Nat) := [(7,0xd620c005702b410001d), (9,0x1d58e0665f2aa07142f814808e02000fa071030817809203b018808003a011), (12,0x65f0e2858410007103701b40d205e028013406000e), (49,0x32f87141f20ad054827c122031), (50,0x32f87142200f906602c01520a4010007402200e), (56,0xf907703901bc0cf06683141780b005682a411c084), (58,0xd6217e04001fc0dc06402f015006e02f), (61,0x358997c2c20c0054020006002f), (63,0x358997cc6c5f90e285841f20de05682a411c080038818406002f), (69,0x32f87142f814e08e04600fa07103701840bc04d010007403200e), (70,0xed60ff07e83e41c80de06a033c1920ad), (76,0x6b132f97e038a0f9056827c10007103080c004001c), (77,0x197c38a17e04001fc07602f), (91,0xf9078037819e0c906282b815a0a904e8238108031), (92,0xd625f806002b815a080)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb0026c0e74009b06b50026c2124009b020d0026c0844009b08f7010f4003e193e000f80018003e0cf2000f835d8003e0cfe000f833e8003e0002000f80148003e00d6000f86458003e17fa000f82e58003e16e6000f80518003e16f6000f816b8003e05aa000f815e8003e088e000f82bf8003e001e004d802b80136009a00518152801461902005184478014607be005181538014617aa0051803380146029e005184c08014618560051854780146056e00518028801fe167a007f85a9801fe06c6007f8513801fe032604208028c2de400a303d30028c0f3c00a30c9f0028c000400a300030028c19f400a306790028c003c00a30c8b0028c0af400a3006b0028c00a400a300570028c013400a302a50028c0b5400a30b730028c1aec00a302d70028c019c00a3014f0028c30ac00a304470028c15fc00a30b7b0028c19fc00a30c810028c0f7c00a30bfd0028c172c00a300a30028c2a3c00a3007f0028c223400a302950028c01bc00a303d10028c2dc400a309710028c102c00a309810028c0adc00a3014d0028c052c00a3088f0028c0a9c00a30bd50028c1c0c00a300510040c054c010306090040c0d8c01030a270040c064c0841007f85bd801fe05ae007f84c5801fe135e007f80d18181200df02a50037c0f3400df05630037c307400df005103574019e193e006785bd8019e00060067833e8019e0cfe006780078019e19160067815e8019e00d6006780148019e00020067802b8019e009a006781528019e111e006781538019e088e006782bf8019e1902006781ef8019e12e20067835d8019e0cce006785b98019e187e006785458157a00af067d002bc2dec00af084f002bc19fc00af071d002bc071400af0883002bc1c5400af0c81002bc0a9c17a9004d864f801360006004d833e8013616f6004d800780136109e004d8035801361916004d835d801360e06004d833c801360cce004d833f801360002004d80148013617fa004d82e58013616e6004d80518013605ae004d816a80136088e004d82bf801360b72004d80268015e07a20057802b8019e029e006780678019e0222006780708019e02c20067852a8019e170e006781ee8019e00c6006781ef8019e187e0067857d8019e132a0b308031c09fc1499005780318015e17fa005782e58015e19160057864f8015e00d6005780148015e0002005780018015e009a005781e88015e001e005785bd8015e0cf2005784268015e0d76005781fc8015e0e06005782dc8015e088e005785b98015e0cce005782178015e0cfe0057833e8015e01460057816b8015e05aa005782bf8015e16f2005784c08015e177a005781d48015e005a005781ee8015e0572005780a88015e020a005780658015e07be005785478015e187e005786218015e111e005780e08015e10de0057814d8015e00ce005781858015e01820057827a8015e0cba0057802b801be0102006f8041801be0816006f8244801be10ee006f859e801be033e0b528033c1b6c00cf05610033c0c0400cf04f50033c0b3c00cf00670037c2dc400df0199033d4018e17fa006382e58018e19160063864f8018e00d6006380148018e0002006380018018e009a006381e88018e001e0063833c8018e0d76006383338018e0cfe0063833e8018e16e6006380518018e16f60063816b8018e05aa006382238018e0afe006382dc8018e16f2006381e98018e1856006380a78018e019e006380888018e02c2006382028018e181a006384ca8018e0fda0063861f80f7a009b06790026c1aec009b06670026c2dcc009b00a30026c0b5c009b02d50026c16e4009b04470026c0264009b05630026c30ac009b011100b04003e0002000f864f8003e16f6000f80018003e0cf2000f84268003e0cfe000f838e8003e0cfa000f80358003e05ae000f85fe8003e0b96000f85bc8003e001e004d805c801360812004d803780136054a004d80268018e00fe006381a48018e06c2006380318030e172a00c381b38030e016e00c3835a8030e0eae00c380388030e102a00c383c58030e073604ae803fc0a9400ff0b7b003fc0b5c00ff0bfd003fc1df400ff09af059e401be16f2006f805c801be0812006f81e8801be0002006f864f801be16f6006f8001801be0cf2006f8426801be00d6006f8645801be0d76006f8381801be0b72006f85fe801be0b96006f8223801be16e6006f8333801be085e006f833f801be0e3a006f833e801be0052006f8051801be05ae006f816a801be0afe006f8037801fe00fe00c385de8030e075200c380168030e07ba00c3815c8030e02a200c380658030e07be00c3803a8030e013600c382058030e16e200c386248030e069a00c383928030e0cae08488037c2de400df00b90037c102400df03d10037c000400df0c9f0037c2dec00df00030037c19e400df084d0037c01ac00df0c8b0037c1aec00df07030037c16e400df0bfd0037c172c00df04470037c2dcc00df06670037c10bc00df070d0037c19fc00df00290037c028c00df02d70037c0b5400df03d30037c0f3c00df05b70037c1a8c00df057f0037c16d400df007b0037c2ef400df03a90037c00b400df03dd0037c0ae400df01510037c041c00df00c30037c226400df00cb0037c0f7c00df0c410037c01bc01b70075006dc2dc401b7040b006dc26cc01b70617006dc0664109500cb81ce8032e0cf200cb833e8032e16f600cb80468032e04fe00cb826181ad201870bfd0061c172c01870c8b0061c327c018702d50061c0b5c01870b730061c00a4018700030061c16e4018704470061c199c0187042f0061c01ac018706bb0061c1c0c01870b790061c02e4018704090061c01ec0187002d0061c041c018701510061c028c018703a90061c0ae40187057f0061c2ef4018703dd0061c003c018700010061c2dec018706790061c21340187070d0061c19fc0187067d0061c010c01870b830061c2cf40187065b0061c162c018702a70061c2204018703df0061c2a3c0187006f0061c01d401870b5f0061c068c18fd) (ReplayFast.packedGroup 3 0x385b98000e0e0a000385938000e00d6000386458000e0d76000383818000e0b72000385fe8000e0b96000382238000e0cce000382178000e0cf20003833e8000e115a000380148000e059a000380518000e16f60003816b8000e05aa000382bf8000e0ab20003803d8000e02c2000385de8000e1856000380a88000e020e000381ee8000e168a0003844e8000e1866000381b58000e054e000384b980f7a0003006b0000c327c00030b7b0000c0b5c00030c8b0000c0af4000304470000c15fc00030bfd0000c172c000300010001c000c001f067d0007c19fc001f06790007c1c74001f084d0007c003c009b02d30026c055c009b01590026c0f7c009b03dd0026c2144009b008d0026c1db4009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4470007c2dcc001f06670007c10bc001f06790007c19f4001f00290007c028c001f0b7b0007c0b5c001f02d50007c15fc001f0bbd0007c30ac001f002d0007c0f74001f0b450007c0544001f01070007c05e4001f0c3301ef4000e18aa000385bc8000e07a6000380008000e080e0003864f8000e0aca000381e88000e16ee000383868000e0cfe) (ReplayFast.packedGroup 1 0x7c327c001f006b0007c322c001f0c550007c0004001f05650007c0f44001f0b770007c1aec001f07030007c16e4001f0bfd0007c172c001f))))
def a15 : List (Nat × Nat) := [(0,0x1ac41800ad), (1,0x1ac41800a804f020006002f), (7,0x35885801800a904000c005e01f), (49,0x7f83f41f20ee072035015e09f), (55,0x5f80e283901a80a803880c403c01c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d84b8801361656004d857e801360e6e004d860f80f7a002b0c9f000ac3154002b0001000ac1594002b03d1000ac2ddc002b067d000ac2dec002b084f000ac000c002b006b000ac322c002b06bb000ac1c0c002b0679000ac19fc002b0029000ac2ff4002b05cb000ac2dcc002b00a3000ac0b5c002b02d5000ac111c002b057f000ac2604002b0bbd000ac30ac002b02b7000ac0f74002b0b45000ac018c002b03df000ac2a3c002b0b29000ac0cfc002b019f000ac0d8c002b069d05134003e18aa000f85bc8003e07a6000f80008003e0ab2000f80018003e052a000f864f8003e00d6000f86458003e0aca000f81e88003e16ee000f835d8003e0e06000f82dc8003e17fa000f82e58003e088e000f85b98003e0cce000f82178003e0cf2000f83868003e0cfe000f833e8003e080e000f84568003e0052000f80518003e05ae000f816a8003e1646000f83f08003e0936000f832d8003e00f6000f80b08003e1856000f80808003e021e000f860e8003e17660b2a8001c327c0007006b0001c322c00070c550001c0004000705650001c0f4400070b770001c1aec000707030001c16e400070bfd0001c172c000704470001c2dcc000706670001c10bc000706790001c19fc0007067d0001c00a4000700a30001c2dec000702d70001c0b540007057f0001c2c9c000700030007c0a94001f00150007c213c001f07130007c0144001f09810007c2ef4001f0c2b0007c0ea4001f000f0026c0f74009b0b450026c217c009b004d002bc05e400af02a7002bc2cac00af03df002bc310c00af07cd002bc052400af06db002bc0c340a190051800a801460006005181528014618aa005185bc8014607a60051800080146080e0051864f801460aca005181e88014616ee00518386801460cfe005185b9801460e0a005185938014600d600518645801460d7600518381801460cce0051833e80146115a005180148014616f600518223801460afe0051806a80146029e005180288015e07be005786008015e182a005786258015e054e08908028c327c00a30b7b0028c315400a300010028c159400a303d10028c2ddc00a3067f0028c1c4c00a306bb0028c19f400a300290028c2dcc00a309930028c28a41759000f85fe8003e0b96000f862a8003e16f2000f81e98003e0002000f82ac8003e1916000f864f8003e16e6000f80518003e0b72000f82238003e0aca000f81e88003e16ee000f83338003e085e000f85938003e002a000f80018003e0d0e000f85958003e001e0051837b8014616f60051839b801460cfe0051838980146054a00518035801460d7600518381801460cf2005180148014605ae0051816a801461856005181d480146168a005180478014611de0051832e801460a120b28800ac000c002b02a5000ac3154002b0001000ac2c9c002b0c9f000ac01ac002b0c8b000ac1594002b03d1000ac2ddc002b06bb000ac1c0c002b05b9000ac2ff4002b05cb000ac111c002b0b73000ac199c002b042f000ac19e4002b070d000ac19fc002b067d000ac2de4002b03d3000ac101c002b08ad000ac00a4002b0b7b000ac0b5c002b057f000ac2c8c002b07e1000ac013c002b0b2b000ac25fc002b004d000ac0354002b014f000ac005400a303df0028c01dc00a306210028c138400a307650028c0c440db50015806a80056193e0015862a800560002001582b28005607a2001585bb800560cfe001585bd8005617fa001582e580056009e00158595800560e2e0015839b80056054a001585938005616f2001581e980056080e00158456800560052001580358005619160015802880056168a0015847780056030e0015859480056090a001581418005200a30c9f0028c315400a300010028c159400a303d10028c2ddc00a3067f0028c2dec00a30bfd0028c172c00a3004f0028c2cac00a307170028c1cdc00a30b270028c01ac00a30c8b0028c1aec00a307030028c19e400a3070d0028c2de400a303d30028c101c00a300290028c2dcc00a302bd0028c0a4c00a30c230028c12ac00a300e30028c01cc00a3006d0028c2db400a30a7705b440136193e004d862a801360002004d82b28013607a2004d85bb801360cfe004d85bd801360e2e004d839b8013600d6004d8645801360d76004d8381801360cf2004d833e801360052004d85fe801360b96004d85b9801360146004d816b8013605aa004d8223801360afe004d85de801361856004d81ee80136168a004d80bc8013611de004d81ef80136151e0b288001c315400070b790001c0f4c000700010001c101c00070c9f0001c1594000703d10001c2ddc0007070d0001c19fc00070b730001c1c1400070b270001c01ac00070c8b0001c1aec000707030001c16e400070bfd0001c172c000704470001c199c0007042f0001c19f4000700290001c028c00070b7b0001c0b5c000702d50001c15fc000700bb0001c2cac000707170001c000c009b0b230026c003c009b002d0026c0584009b0a550026c2ffc009b0abb0026c0354009b014f0026c2c94009b03dd0026c0064009b01c90026c04cc009b0b510026c0f7c009b051f0026c28a41759000f864f8003e00d6000f86458003e18aa000f80008003e0aca000f81e88003e16ee000f835d8003e0e06000f833c8003e0cce000f833f8003e0cfa000f80148003e17fa000f82e58003e16e6000f80518003e16f6000f816b8003e05aa000f815e8003e088e000f82bf8003e02a2000f80888003e177a000f86158003e07ba000f85a28003e0266000f860880f7a00070c550001c2de4000703d30001c0004000704070001c327c000705650001c0f4400070b770001c1c340007067f0001c2dcc000707050001c2c9c0007006b0001c322c000706bb0001c1c0c000705b90001c2ff4000705cb0001c111c000706670001c10bc000700a30001c0b540007057f0001c000c001f000f0026c053c009b01110026c0364009b0a550026c2aec009b08f10026c30cc009b03dd0026c0b0c009b0b6d0026c148c07bd) (ReplayFast.packedGroup 3 0xc8b000ac3154002b0001000ac1594002b03d1000ac2ddc002b06bb000ac1c0c002b0679000ac19fc002b067d000ac00a4002b0bfd000ac172c002b0b73000ac028c002b0b7b000ac0b5c002b02d5000ac111c002b057f000ac2ef4002b0c2b000ac0f74002b0b45000ac05e4002b03df000ac2a3c002b0b29000ac067c1899000f864f8003e18aa000f80008003e0aca000f81e88003e16ee000f833c8003e16f6000f80018003e109a000f83338003e0cfe000f833e8003e1916000f85fe8003e0b96000f85b98003e0146000f816b8003e05aa000f82238003e0afe000f82dc8003e16f2000f81e98003e0ab2000f800780056002a004d80a7801360222004d80b080136054a004d834380136111a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d835d801360e06004d82dc8013617fa004d82e580136088e004d85b9801360cce004d8217801360146004d816b8013605aa004d815e801360afe004d852a8013617fe004d855d8013607ba004d8163801360586004d800c8013602da004d8520801361102004d855f8013616a2004d81d68122a002b000f000ac000c002b0c9f000ac01ac002b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4d85bd8013618aa004d8000801360aca004d81e88013616ee004d833e8013610a2004d800a801360222004d8007801360cf2004d800180136109a004d8035801361916) (ReplayFast.packedGroup 0 0x136193e))))))
def a16 : List (Nat × Nat) := [(1,0x358830013c080), (7,0x3588300150080), (10,0x3588580180080), (38,0xd620ff060020006000e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3db0007c0f5c001f0b770007c0f44001f03cd0007c27fc001f090b0007c31a4001f017b0007c058c094d000380008000e07b6000381eb8000e16ee000381e88000e079a000383558000e121e0003814b8000e06e20003835b8000e07c2000382d38000e1052000381f18000e0542000382b18000e17fa000385ba8000e07aa000381ec8000e0852000382c68000e0006000f8007800560ece001585b08005613fe001584a280056048e001584858005618d20015838b80056044e0015849a800560462001584d0800560e12001580e9800560aea001585a3800560506001582498005605720015807880056059e001584be80056027204888007c0004001f03db0007c0f5c001f0b770007c0f44001f03cd0007c1aac001f090f0007c0a5c001f03710007c0f84001f05a70007c0f8c001f055d0007c0a84001f05630007c2ff4001f0b750007c0f54001f0a130007c27fc001f090b0007c31a4001f07170007c28b4001f02270007c08c4001f09a10007c1c24001f05750007c0fb4001f02830007c08f4001f00ef0007c0fdc001f04890007c03dc001f010501d24000e0002000381ed8000e07ae000385bb8000e07a2000381e68000e0d56000384878000e052e000381b88000e0d6e000381f08000e0b4e000384148000e07c6000382ae8000e0542000382b18000e17fa000385ba8000e07aa000381ec8000e0852000382c68000e0562000380018003e0ece000f85b08003e13fe000f84a28003e048e000f84858003e18d2000f838b8003e126a000f81188003e1342000f83848003e03a6000f82ba8003e168e000f81418003e0926000f815c8003e01e2000f81678003e12fa000f809c81222000702b10001c0004000703db0001c0f5c00070b770001c0f44000703cd0001c1aac0007090f0001c0a5c000703710001c0f8c00070b750001c0f5400070a130001c27fc0007090b0001c31a4000702310001c2684000705750001c0fb40007023d0001c02ac07ed000185fe80006088e000182e5800060afe0001862a8000619160001864f8000605ae000185b98000616f6000180518000600d6000180008000e0aca000381e88000e16ee0003833e8000e0d760003833c8000e0e06000380018003e05a6000f80ab8003e02b2000f81ef8003e07ba000f84288003e10ae000f80b68003e1652000f80078005602f20015852080056168a00158425800560ab6001581358005613ea001582488005616da0015812d80056149e00158424800560e860b508007c0004001f0c550007c327c001f0b7b0007c01ac001f04470007c15fc001f0bfd0007c172c001f0c8b0007c000c001f01570007c0f7c001f05650007c0f44001f0b770007c19f4001f06790007c0564001f03dd0007c05b4001f0b290007c215c001f08510007c0b4c001f07b10007c0a9c001f05b90007c2dcc001f06670007c10bc001f06bb0007c2de4001f03d30007c101c001f00290007c028c001f02bd0007c1564001f02f70007c0054001f02950007c2934001f09650007c28dc001f0b230007c126c001f000f000dc2da400370b6d000dc011c0037005f000dc0ba4003706b1000dc246c00370c1d000dc006c134d0015862a8005616f2001581e9800560002001582ac80056193e001585bd8005600d600158223800560afe001585fe800560b9600158645800560006001580ab8005607be001582b28005607a2001585bb800560cfa0015833c8005602b2001581ee8005602da001585948005610ae001584288005605a6001583d880056054e0015835d800560e0600158386800560cfe0015820380056115a001580148005616e6001580518005605ae0015815e80056164e001583828005618ce00158017800560092001583368005616560015800780056180e0015860882d12001f0c9f0007c3154001f00010007c1594001f03d10007c2ddc001f067d0007c2dec001f06790007c111c001f057f0007c2ff4001f05cb0007c322c001f00030007c055c001f03df0007c215c001f08510007c0b4c001f006b0007c1ec4001f02a70007c1c34001f06670007c2de4001f03d30007c101c001f08ad0007c2dcc001f05b90007c2c8c001f07e104d84000e193e000380358000e19160003862a8000e0002000382b28000e07a2000385bb8000e0d76000383818000e0cfe0003833e8000e16f2000381e98000e080e000384568000e0052000385fe8000e0b96000385b98000e0146000385bd8000e088e000382bf8000e0006000f838e8003e001e0015800a80136029e004d8067801360222004d807080136009a004f84278013e009e005181ef80146187e005185158014610be0051859580146054a0afa8027c19f4009f0b7b0027c213c009f067f0027c1c74009f06790027c199c009f01ed0027c018c009f085f0027c0f74009f02a5052a40136002a004d80a780136001e004d864f8013618aa004d8000801360aca004d81e88013616ee004d833c8013616f6004d800180136109a004d8035801361916004d835d801360e06004d82dc8013617fa004d82e580136088e004d85b9801360cce004d8217801360cfe004d833e801360afe004d859180136009a004f81ef8013e00ea004f804d8013e16da004f85b48013e1892004f81a68013e0cae004f830b8013e1092004f84258013e0e66004f80cc8203a009b0c550026c2de4009b03d30026c0004009b04070026c22b4009b0c9f0026c2dcc009b05650026c0f44009b0b770026c1c34009b0b230026c196c009b00150026c04fc009b00e10026c0344009b00d30026c003c009b06790026c2dec009b00030026c2134009b02950026c01ac009b0c8b0026c1aec009b07030026c16e4009b0bfd0026c172c009b04470026c199c009b042f0026c19f4009b00290026c028c009b02d70026c15fc009b08510026c0134009f02a50027c04a4009f004f0028c2ca400a30b2b0028c1fac00a30c1d0028c2d4400a30a450028c022c00a302510028c0f7400a305230028c290400a30b6d0028c293c0ab5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b0014c1c5c00530b8d0014c02cc005300af0014c0fb4005303f70014c08bc005301ef0014c183c005308490014c07f40053021d0014c1264005303390014c0cb40e21001b81588006e16ea001b81ea8006e0002001b81ff8006e048e001b84288006e07ce001b81ed8006e14ea001b810b8006e0432001b81f68006e0156001b81fb8006e0c1e001b81058006e1092001b810081c42000700010001c0f6c000703d70001c2ddc000703d10001c0f34000706ab0001c1574000702a10001c158c000702970001c243c000700150001c27fc0007090b0001c31a40007093d0001c089c000708370001c0a9400070003000dc25dc001d001585fe8005614260b608007c0d2c001f02a10007c0004001f) (ReplayFast.packedGroup 2 0x2f8145800be1082002f8228800be07ca002f81f1800be0002002f81ed800be07ae002f8147800be0356002f81ae800be0682002f8118800be08ee002f85ce800be0822002f849d800be0042002f81e3800be067a002f82078100a00530b750014c0f54005300010014c0ffc005302470014c2144005303e70014c0f6c005303d70014c0ac40053))))
def a17 : List (Nat × Nat) := [(0,0xd620c0), (1,0x1c407f83e01dc0d5067830015c0ad0540278100021), (7,0x1c407083101800ad04f025010a021), (10,0x7101c00c0040018005e01f), (13,0x7101fe0e4070830015a08e04201c40a204e), (20,0x7101fe0e407083541800ad04201c40a204e), (23,0x3a20e203841aa0cb060029813209101c009804001f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd0033c237400cf0be105834015e191e005781f18015e06ba005784288015e0d6e005781f38015e06ca005782288015e07c2005785fe8015e1442005785578015e096a0057813c8015e04ce005780e98015e1922005780f08015e10da005786438115a005f00010017c0f6c005f03d70017c2ddc005f08130017c1574005f03d10017c0f34005f06ab0017c00a4005f00150017c2dd4005f03d50017c0ffc005f08510017c000c005f02b30017c0f9c005f03650017c0f84005f05a70017c158c005f03d90017c0a2c005f002f002bc015c00cf02250033c088400cf03ed0033c019c00d706ad0035c251c00d7005d0035c0fa400d7057f04634019e16ea006780008019e07b6006781f68019e002a006781598019e08a2006781f38019e07ca006781f18019e07c2006781eb8019e17fa006781ea8019e07b2006781478019e06ba006785ce8019e004200678033801ae0576006b8463801ae1442006b8646801ae096a006b8311801ae05320430802bc00a400af0001002bc0f6c00af03d7002bc2ddc00af055d002bc0f4400af03cd002bc1aac00af0015002bc00bc00af0b75002bc0f5400af03ff002bc1c5c00af0813002bc214400af0003002bc0acc00af0371002bc1adc00af03e1002bc169c00af03e7002bc0f9400af03e3002bc158c00af0bfd002bc015c00d706ad0035c1ffc00d7078d0035c016400d702cb0035c2abc00d702bb0035c017400d703ed0035c01ac00db03f70036c060400db060f0036c324400db08490036c12d400db01fd0036c2a9c00db021b0036c281c00db020b0036c1cac0e11006b82ab801ae002a006b83ad801ae07ce006b81f2801ae0002006b81ed801ae07ae006b8035801b61722006d80be801b600da007382ff801ce133e00738122801ce07e2007383c7801ce173e00738163801ce0f9e03e88036c1adc00db0bfd0036c12d400db048d0036c0b3c00db09f70036c2e2c00db0c9305ab401ae018e08c0802ec03bc00bb00bd002ec001c00bb04ef002ec035c0911005981f08016605e6005983ad801661082005985ba8016607aa005981ec8016617d20059802a80166173e0059802c801760212005d802e801ae00be006b8093801ae07d2006b845e801ae0c520ac6802bc2dd400af03d5002bc000400af03ff002bc1c5c00af028b002bc0f6c00af03d7002bc2ddc00af03d1002bc0f3400af06ab002bc005400af0851002bc1adc00af03e7002bc0d9400af03e1002bc0bcc00af075b002bc20a400af0451002bc0f9400af03e3002bc2ff400af03d9002bc0a3c00af0823002bc323c00af0b9d002bc008400af00570035c0aec00d700670035c183c00d70c910035c212400d704b50035c099c00d7048d0035c0b3c00d707bf0035c0f7400d70b8b0035c2d5c00d7057f0035c2b6400d7063d0035c047c00d701210035c17240fa1006784148019e0002006785ba8019e07aa006781ec8019e07ee0067845d8019e018e006780888019e01ae0067806c8019e0d1e006783148019e05de0ac6802bc2dd400af03d5002bc000400af03ff002bc214400af0bfd002bc288400af0219002bc12d400af0279002bc078400af033d028b400be16ea002f81ea800be0002002f81ff800be0e2e002f8428800be0d6e002f81f3800be07ca002f81f1800be07b6002f85fe800be0562002f8056800be0162002f81fb800be07da002f80c0800be0c1e002f8648800be1092002f825a800be03fa002f8133800be154e002f810d800be0416002f8388800be0e56002f80d9800be0e12002f84768281a00530b750014c0f54005300010014c0ffc005308510014c000c005303db0014c0f5c00530b770014c1574005303d10014c158c00530bfd0014c0f64005304290014c1634005309450014c00a4005f07670017c2d6c005f031f0017c0144005f022700174014617fa005185c4801460002005181ed8014607ae005185bb8014607a2005181e680146161e0b328017c2514005f0bfd0017c2d6c005f02470017c2144005f06b70017c0004005f03db0017c0f5c005f0b770017c0f84005f05a70017c20a4005f03e30017c0f44005f05630017c2dd4005f03d50017c1c5c005f0a750017c0fb4005f00f10017c251c005f0b4d0017c06ac005f08370017c08c4005f07090017c24d4005f05750017c0a94005f02830017c074c005f023d0017c1224005f04930017c0fdc005f01390017c0b3c1059002985ba800a607aa00298000800a607fe00298123800a610a200298001800a606e2002981ed800a607ae002985bb800a607a2002981e6800a60d56002981f3800a606ca002981f0800a60aba002982b1800a617fa00298014800be005e005185c6801460016005180268014607da0051811180146045e0051853a80146009e00518388801461582005181968014603fe0051824c801460902005180f78014608d2005181c38107a009f08510027c1adc009f03e70027c1af4009f03390027c09d4009f021d0027c07f41091004d831380136000a004d801c81bea005f00290017c0004005f03db0017c0f5c005f0b770017c204c005f0b750017c0f54005f03ff0017c091c005f08510017c0f9c005f03650017c0f84005f05a70017c1574005f075b0017c0f44005f05630017c2ff4005f02270017c1c5c005f0a750017c085c005f02190017c11ac005f03ed0017c16f4005f00ef0017c1034005f03c90017c105c005f004d0017c06ac005f097700174013616ea004d80008013607b6004d81f68013607ae004d85bb8013607a2004d81e68013618d6004d8356801360352004d84a3801360d52004d81f480136173e0bfa8017c0a2c005f06b70017c0f84005f02f30017c20a4005f03e50017c0f8c005f00010017c0f6c005f03d70017c2dd4005f03d50017c0a3c005f01ab0017c0d74005f03410017c08c4005f04770017c00bc009b0b9d0026c15d4009b02830026c104c009b00210026c0ae4009b023d0026c1224009b04150026c0fdc009b003d0026c0414009b06690026c02440749) (ReplayFast.packedGroup 3 0x5781ff8015e10a20057835b8015e07ce005781b28015e07ca005781f18015e16ee005781e88015e079a005785fe8015e0682005786478015e04660057802b8019e057600678033801ae07ee006b8307801ae1922006b80f7801ae0b42006b8424801ae160a006b825a801ae06b2006b8133801ae091a006b8260801ae059e006b8121801ae0f7e06a88033c002c00cf00b50033c0f8400cf02f30033c1d6c00cf03e50033c000400cf03db0033c0f5c00cf0b770033c0f4400cf03cd0033c2dd400cf03d50033c0f6400cf04290033c17b400cf07c10033c1f5c00cf0b910033c1f6c00cf03e90033c03b400cf0ae10033c2c5c00cf05f70033c14b400cf06a50033c03e400cf00fb0033c0f2c00cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d50017c0ffc005f08510017c000c005f05630017c0f84005f02f30017c169c005f0bfd0017c204c005f002f002bc2e3400af04a5002bc02d400af000b002bc015c00cf06ad0033c1ffc00cf09090033c23fc0b5d005785ba8015e0002005781ed8015e07c20057800a8015e07ae005785c68015e016a005780058015e009a005781f68015e07aa) (ReplayFast.packedGroup 1 0x17c0004005f03db0017c0f5c005f0b770017c1574005f03d10017c0f34005f06ab0017c00a4005f00150017c2dd4005f))))
def a18 : List (Nat × Nat) := [(20,0x3880ff07c03901c20d506002b815a0a804f021010004e), (23,0x3880ff07c03901aa0c005702b415009e04202000e204e), (38,0x71028012406e02f014808002200e), (39,0x7101fe0e406f034019e0c905e023c11604e), (40,0xe2038418009e04802000fa07403800bc052020), (44,0xe203e018008003b01c40c205001800bc052026010007c032016), (46,0x2000e206102f01400920300148098040019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77811b801de044600778488801de009e00778388801de158600778199801de0e8a007780eb801de07220468800dc323c00370b75000dc0f5400370001000dc0ffc003703e7000dc0d94003703e3000dc0f6c003702b1000dc006c00ef00b3003bc02bc00ef03ed003bc0fdc00ef0237003bc013c00ef05a1003bc1c4400ef035705f64019e0002006781ed8019e07ae006785bb8019e07a2006781e68019e121e0067848580052005300030014c2dd4005303d50014c0004005303ff0014c0f6c005303d70014c2ddc005303d10014c0f34005306ab0014c0f840053055d0014c158c00530bfd0014c0f64005304290014c1634005308870014c0fb4005300290033c019c00ef06ad003bc1ffc00ef006d003bc251c0ecd006d8000801b607b6006d81eb801b616ee006d81e8801b60ac6006d8003801b607c2006d82d3801b60aba006d83ad801b61026006d8077801b60c5e006d83c6801b60912006d81f4801b6007e006d8025801b6173e006d8332801b608a6044a8033c0f8c00cf0b750033c0f5400cf00010033c0ffc00cf03e70033c256c00cf08570033c214400cf06b70033c0d9400cf04510033c2ff400cf0c8f0033c019c00db04b50036c2abc00db026d0036c09a400db02670036c078400db084b0036c212400db08730036c0e0409390067838b8019e10a2006784748317200530b750014c0f54005300010014c0ffc005307170014c0a2c005308510014c0f6c005303d70014c2ddc005303d10014c0f34005306ab0014c0a840053090f0014c0054005308e90014c317418d1000385ba8000e07aa000380008000e07fe000384288000e07b6000381eb8000e16ee000381e88000e079a000383558000e07ce000381b28000e07c2000382d38000e08a2000381f18000e0aba000382b18000e17fa000381ec8000e0852000381598000e0006002980148019e0646006781928019e0502006781a58019e068e00678033801b6171a006d8252801b60952006d8039801b606ba006d85f1801b60862006d8036801de0592007785ad801de171200778368801de00a200778586801de08020077802481f4200e700010039c0f6c00e703d70039c2ddc00e703d10039c0f3400e706ab0039c2e3400e7000b0039c0f9c00e703650039c0f9400e703e10039c158c00e706ad0039c242400e70a170039c1e5400e702870039c2e4400e708250039c07640cbd006d8000801b607b6006d81eb801b616ee006d81e8801b6079a006d8355801b6171a006d8005801b6068e006d81a5801b616ea006d81ea801b607fe006d81f3801b606ca006d8228801b607c6006d81f0801b60ac6006d85fe801b606ba006d85f1801b60d3e006d81bc801b600d6006d8026801b607da006d80b3801b6094e006d8036801ce08ee007380c1811d200db08510036c091c00db02230036c085c00db04830036c07f408d1006b8000801ae07b6006b85ba801ae07aa006b8059801ae015e006b81f6801ae0b3e03f68033c0d2c00cf02810033c0c9400cf03230033c000400cf03db0033c0f5c00cf0b770033c0f4400cf05630033c0f3400cf0bfd0033c2dd400cf017b0033c00c400cf03ed0033c016c00cf06ad0033c251c00cf0b590033c2ba400ad005b80bd8016e068e005b81a58016e17c6005b80b18016e06f204a6802bc03bc00af075b002bc0f8400af0557002bc18bc00af0007002bc0fa400af0489002bc2e7c00af003f002bc012c00af03ef002bc114c00af0665021f400c6068e003180f9800c602ca04a68017c0d1c005f01ab0017c0d74005f02310017c058c08ed002985ba800a607aa00298000800a607fe00298428800a6000600298159800a607b6002981eb800a616ee002981e8800a6079a00298355800a607c2002982d3800a60aba002982b1800a617fa002981ec800a60852002982c6800a60052002f800a800be005e003185c4800c60ece00318368800c6118e003180188015e1666005783be8015e17c20b068018c0004006303db0018c0f5c00630b770018c1574006303d10018c0f34006306ab0018c005400630b750018c0f54006303d90018c0acc00630bfd0018c1b44006308c70018c01540063028f0018c2e24006308290018c10a40063058d0018c0a2c00630031002bc2e7400af0a9d002bc032400af00c7002bc180400af0c9105a04015617fa005583688015616ea005581ea8015607b2005583fc80156171e005585c4801560002005581ed8015607ae005585bb8015607a2005581e6801560d56005581f08015605e6005582ae801560eb6005585a6801560ffe0055832480156017e0055850d80156172e0055857180156023a0055809080156103e06c68018c0ac4006307170018c0a2c00630b750018c0f54006303d90018c0acc006300010018c0f6c006303d70018c2ddc006303d10018c0f34006306ab0018c2ff4006306d10018c231c006307f90018c1574006300150018c0a3c006308230018c2e7400630031002ac0a9400ab0a1b002ac2e5c00ab0423002ac246400ab0287002ac04d400ab0143056d400c60002003181ed800c607ae003185bb800c607a2003181e6800c60d56003185fe800c60da2003185c4800c616ea003181ea800c607b200318145800c6051e003185ce800c60c7a003181f2800c60042003185b1800c60d4a003181e5800c60ff2003185c7800c60eb600318414800c607ce00318214800c60c2a003181fd800c60062005585a0801560c1e005586488015607e6005581ee80156025e005580208015612320055809e80eda006303e50018c0004006303db0018c0f5c00630b770018c0f44006303cd0018c1aac0063028b0018c0a3c00630b9d0018c0084006303410018c0f8c0063035d0018c0f84006302f30018c2104006308290018c2dd4006300930018c02a4006303ed0018c08cc006301690018c11fc006309ef0018c0a34006307110018c26dc006302850018c00c400ab005b002ac035400ab053d002ac172400ab0055002bc13b400af02ef002bc046c15b9) (ReplayFast.packedGroup 3 0x7781e8801de079a00778355801de00ce00778507801de063e0050800dc0004003703db000dc0f5c00370b77000dc1574003703d1000dc0f34003706ab000dc00a400370067000dc2ff40037077d000dc2e34003703e3000dc2dd4003703d5000dc0ffc003703e7000dc000c0037095b000dc0f940037001b003bc005400ef04b5003bc02d400ef0c91003bc2b2c00ef03f7003bc1aa400ef00c705344006e07c6001b81ae8006e0002001b81ed8006e07ae001b85bb8006e07a2001b81e68006e0d56001b82ae8006e171a001b80058006e17fa001b82528006e16ea001b81ea8006e07fe001b842b8006e0d6e001b81f38006e06ca001b82288006e07c2001b82b18006e003600778026801de07da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ab003bc019c00ef0b8d003bc0f8c00ef0b75003bc0f5400ef03ff003bc0f9c00ef095b003bc0b4400ef0bfd003bc0f6400ef0429003bc163400ef0b89003bc1d9c00ef06d1003bc01dc00f70015003dc12d400f70b07003dc2b2c00f7063b05a1401de16ea007781ea801de07b2007785fe801de0ff200778000801de07b6007781eb801de16ee) (ReplayFast.packedGroup 0 0xef0001003bc0f6c00ef03d7003bc2ddc00ef03d1003bc0f3400ef))))
def a19 : List (Nat × Nat) := [(1,0xe203fc1f00e406a830015c0ad054027810004e), (13,0x3880ff07c03901800ae05682a013c09904202000e204e), (20,0x1c407f83e01c80c005702b415009e048821010004e), (23,0x1c20d505b8264122085), (24,0x1aa0c90520244118085), (42,0x3880ff06002b815a09e04c02000f20700308178052020), (43,0xe203e018008a04302000e204901800bc052026010007c032004), (45,0x3880d50568264122085), (51,0x71018009004000bc04201f), (53,0x30015a09904281c40a2011), (54,0xe203e01800ae05402000e2049010007c032016), (57,0x7101800b005682a014809e04c025012002f), (59,0x3880ff07c03901a80c004f024010007002700c005e029)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3db002bc0f5c00af0b77002bc0f4400af03cd002bc2dd400af03d5002bc0f6400af0623002bc18d400af05f3002bc04e400af0115002bc252c00af04ff02a9400e60aba003981e8800e60ac600398409800e60f2e003980258188a000b00010002c0f6c000b03d70002c2ddc000b03d10002c0f34000b06ab0002c1574000b00110002c0f84000b0bfd0002c2dd4000b03d50002c0f64000b04290002c1634000b02b30002c0014007306ad001cc006c00730015001cc25b40073081d001cc1b1c00730049001cc1e5c0073005503b34006e0516001b80008006e07b6001b81eb8006e16ee001b81e88006e079a001b83558006e07c2001b81798006e0aba001b83ad8006e07ce001b81f28006e0542001b85fe8006e16ea001b81ea8006e07b2001b82148006e0b1a001b84a28006e18d2001b80058006e1336001b80248006e0f2e001b85c48006e0ece001b85ad8006e063e0bee8005c0dbc0017017d0005c06a40017023f0434400160002000581ed8001607ae000585bb8001607a2000581e6800160d56000581f38001606ca000582ae800160eb6000581f28001607c6000581f08001617fa000585ba8001607aa000581ec80016051e0005802d80016121a0005801080016000a000b800a8002e1636000b84b48002e0092000b806a8002e0242000b809b8002e0f2e000b851c8002e158a000b85a08002e04da000b81d08002e048208308002c0004000b03db0002c0f5c000b0b770002c0f44000b03cd0002c0a3c000b090d0002c0d04000b03e30002c0d74000b055d0002c0044000b075b0002c2104000b03e50002c0f84000b0bfd0002c2dd4000b03d50002c0f64000b04290002c1634000b09450002c06ac000b02310002c2834000b09350002c11dc000b03ed0002c0a34000b02830002c0014001706010005c2e5c001700ff0005c03bc127100058010800160566000580088001617fa000585ba8001607aa000581ec800160852000582c68001605b200058521800160ece000583688001601e20005818f800160d16000583208001609be0005808a80016026e0005827f81542000700010001c0f6c000703d70001c2ddc000703d10001c0f34000706ab0001c1adc000703e70001c0d94000703e10001c169c000703e50001c0f8c0007055d0001c158c00070bfd0001c2dd4000703d50001c0ffc000700030002c173c000b08c30002c222c000b025f0002c2e34000b077d0002c1294000b00670002c0054000b000b0002c006c000b0c9b0002c21f4000b0ae70002c0fb4000b01db0002c09d4000b0005001cc153c007306fb001cc00e41375001b80008006e07b6001b81eb8006e16ee001b81e88006e079a001b83558006e0b9e001b85c68006e0016001b82b18006e07c2001b81798006e16ea001b800d8015e0d5a005783ff8015e1212005785f38015e1722005785508015e11fe05ae800dc0e7c003702b3000dc0004003703db000dc0f5c003705cf000dc2e340037000b000dc0f8c0037035f000dc0f84003702f3000dc1d6c00370451000dc2ddc003703d1000dc0f3400370bfd000dc2dd4003703d5000dc0f6400370235000dc0d0400370495000dc0d6c003702c3000dc0a6400370b17000dc189400370661000dc1a940037003f000dc00e4003703cb000dc228c00370a49000dc160c003700b503684000e16ea000381ea8000e0002000381ff8000e07b6000381eb8000e16ee000381e88000e079a000383558000e0aba000385fe8000e0006001b800d8015e0696005780148015e17c6005783568015e00ae00778484801de171a00778252801de17ce00778039801de06860b90802bc000400af03db002bc0f5c00af0b77002bc0f4400af03cd002bc006c00af0b75002bc0f5400af03ff002bc000c00af0029002bc2f8c00af06ad002bc0f8c00af03e7002bc256c00af06ab002bc157400af02a1002bc158c00af0bfd002bc0f6400af0429002bc163400af0057003bc2e2400ef0767003bc1fe400ef06d1003bc01dc00f70015003dc12d400f7093f003dc286c0c9100778140801de0002007781ed801de07ae007785bb801de07a2007781e6801de0d56007785fe801de171200778229801de16ea007781ea801de07b2007783fc801de0516007781f0801de0ffe00778356801de05a2007783ad801de108200778414801de18d200778507801de063e0077802c801de16860077862d801de17f6007781708190a00b301a9062b4015e0036005780bd8015e0002005781ed8015e07ae005785bb8015e07a2005781e68015e07c2005785ba8015e07aa005781ff8015e0006005780148015e17c6005783ff8015e0d5a005781a58015e0502005781928015e0646005781f18015e07ce005784ad8015e10ae005784288015e0d560057835b8015e0b4e005782ae8015e0ac6005785fe8015e10260057802b80166002a0059825a80166155e0059840e801661922005981658016607ee005980568016200af028b002bc000400af03db002bc0f5c00af0b77002bc0f4400af03cd002bc0f8400af07ff002bc1ab400af0b75002bc0f5400af03ff002bc215c00af0851002bc1aac00af06b7002bc0f9c00af0365002bc0bcc00af03e5002bc0a8400af0bfd002bc251400af0c69002bc089c00af0057003bc0fb400ef0911003bc0a2400ef05f5003bc0b2c00ef087d003bc076c00ef0275003bc09dc00ef065f003bc118c00ef0849003bc212c00ef0907003bc063c00ef0467003bc169400ef020f023c400a6107a0510800dc2dd4003703d5000dc0004003703ff000dc000c00370857000dc2144003703db000dc0f5c00370b77000dc0f44003703cd000dc1aac003706b7000dc0f9c00370365000dc0f94003703e3000dc0f840037055d000dc158c00370bfd000dc00a400370b8d000dc1df4003704a5000dc002c00370077000dc006c00f706ad003dc242400f70791003dc285c00f70795003dc0b2c00f70287003dc2e4400f7087d003dc2abc00f701db003dc077400f7065f003dc0d5c0a95) (ReplayFast.packedGroup 3 0x35d003bc1aac00ef03e7003bc0d9400ef0563003bc0f8400ef02f3003bc169c00ef0451003bc157400ef0bfd003bc2dd400ef03d5003bc0f6400ef0429003bc163400ef0a2d003bc24f400ef0a0d003bc250400ef035b003bc0fb400ef0711003bc1c8400ef0299003bc00e400ef0767003bc1b4400ef031f003bc03c400ef0057003bc0a9400ef0943003bc0b1c00ef0077003dc08a400f703f7003dc119c00f70685003dc0b1400f70143003dc2f7c00f70b9b0273401de07ce007781b2801de07c200778179801de10520077849b801de08f60077835e801de050600778167801de09d60077809c813ca00af00f1002bc0c7c00af03e1002bc0bcc00af0841002bc20a400af03e5002bc000400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b82b1801ee16ea007b81ea801ee07b2007b8214801ee0b1a007b841f801ee1026007b83cb801ee0092007b8083801ee0096007b8092801ee1372007b8146801ee1196007b83fe801ee07d2007b81f5801ee0c7203ec803bc2f8c00ef01ab003bc000400ef03db003bc0f5c00ef0b77003bc0f4400ef03cd003bc0a3c00ef090d003bc0f8c00ef) (ReplayFast.packedGroup 1 0x7b8147801ee0002007b81ed801ee07ae007b85bb801ee07a2007b81e6801ee0d56007b82ae801ee0022007b83ad801ee07c2))))
def a20 : List (Nat × Nat) := [(1,0x3880ff072030015c0ad054027810004e), (2,0x1c407f83e01aa0c005702b413c091040013c052026), (5,0x1c20d505d82b413a091), (13,0x1c407f83e01c20d506002b815a09e04c024409e029), (20,0xe203fc1f00f5072035019e0ad), (28,0x63405702a00e204f02480dc04801f), (43,0xe041c4070830010007d03c812406002f014809804801d), (44,0x1c407f83901c20d40678274122085), (59,0x1c407e03e01e80e4070830017c0ae05682a013c099048820009e021), (61,0x3880fc07c03841800ae054027813209104001c409e020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2780108009e0b82002780838009e00960027809d8009e003a0027840d8009e0a82002781f48009e07d6002781fb8009e07f6002783ed8009e0056002781f98009e025e002780208009e0aee0027801381092005703650015c06f4005702530231400760b82001d8092800760096001d81798007601da001d849c80076003a002b8519800ae05e204e88010c0a04004300010010c0f6c004303d70010c2ddc004303d10010c0f340043028b0010c2b7c00430b750010c0a240043065b0010c253400430b8b0010c00c4004303ed0010c001c1485001180008004607b6001181eb8004616ee001181e880046079a001180018004605160011856f80046052a001184388004605c2001182e7800460d6e001181f38004606ca001182b18004607c200118179800461082001184148004608a2001181f28004607c6001185fe8004616ea001181ea8004607b200118214800460b1a0011848b8004610a20011812580046134a001180c480046096a0011855780046107a0011864880046039a001181348004604ce001180e98004607ee001184248004610e60011835f8004608e200118162800461042001181488004603320011814b800460daa001184258004600560011801e80046008e0011808f8004606ee001181ad8004605320011820c80046000a001185c7800460ece001185b0800460e9a001181908004601d204488002c0f84000b00010002c0f6c000b03d70002c2ddc000b055d0002c0f44000b05630002c2dd4000b03d50002c0f64000b08130002c151c158d000381688000e0002000381ed8000e07ae000385bb8000e07c2000382d38000e0aba000381e88000e0ac6000381e68000e17fa000385ba8000e07aa000381ec8000e0d560003800180016000a00118166800460b9e00118461800461116001185c6800460efa0011803380046002a00118066800460092001185c4800460da2001185ad8004617c20b088002c0004000b03db0002c0f5c000b0b770002c0f44000b03cd0002c1aac000b055d0002c000c000b00110002c0f84000b05a70002c158c000b0bfd0002c2dd4000b03d50002c0f64000b04290002c1634000b00050010c2e340043077d0010c019c004300510010c005400430021001fc1ab4007f07ff001fc0204007f0b89001fc2e3c007f0767001fc1b44007d008183ad8020607c20081807f80206014e07c48028c004400a303e10028c0bcc00a3075b0028c0f9400a30bfd0028c2dd400a303d50028c0f6400a304290028c163400a300cd0028c012400a30b890028c2e3c00a307670028c1b4400a30be10028c1e4c00a30b030028c29f400a306f3022440126014a0049806680126002200498287801260eb6004981f0801260002004981ed8012607ae004985bb8012607a2004981e68012616ea004981ea8012607b2004983cb8012601fe0049852f801260092005180838014601b20051804e8014617c20051804b801460d36005183148014615620051818d821aa004300010010c0f6c004303d70010c2ddc004303d10010c0f34004306ab0010c019c00430b8d0010c0f9400430bfd0010c2dd4004303d50010c0f64004304290010c1634004309450010c21e4004306a90010c008400a3007f0028c1d9c00a30b5b0028c0c7c00a1007f83ad801fe07c2007f83cb801fe01fe007f8053801fe14be007f8083801fe00d2007f8269801fe0c52007f842382292000b00010002c0f6c000b03d70002c2ddc000b03d10002c0f34000b06ab0002c1574000b00030002c0044000b03e10002c158c000b0bfd0002c2dd4000b03d50002c0f64000b04290002c1634000b0005003fc1ab400ff007f0040c00540103081d0040c0334010306c70040c0124010307970040c01540ecd007f8000801fe07b6007f81eb801fe16ee007f81e8801fe079a007f81f0801fe000a007f83ff801fe0d5a007f8145801fe0006007f8355801fe0ac6007f8179801fe0b4e007f81f3801fe0aba007f8150801fe17fa007f85ba801fe07aa007f81ec801fe0852007f82c6801fe128a007f8634801fe00ee007f85c4801fe171e007f83b3801fe0da2007f85ad801fe128e007f818f801fe07da007f85f7801fe0456007f80be801fe0352007f801f801fe054a007f823d801fe1076072a801fc0044007f075b001fc2104007f0829001fc0f9c007f03e5001fc0f8c007f03e1001fc0004007f03db001fc0f5c007f0b77001fc0f44007f03cd001fc2dd4007f03d5001fc0f64007f0429001fc1e34007f0557001fc16ec007f007f001fc252c007f082f001fc00fc1531007f8008801fe0cc6007f83e3801fe07f6007f821381f0a00ef02a1003bc0a2c00ef0001003bc0f6c00ef03d7003bc31a400ef0b77003bc0f4400ef03cd003bc0f8400ef07ff003bc1ab400ef06ab003bc157400ef0011003bc1d6c00ef03e7003bc158c00ef0b75003bc0f5400ef03d9003bc204c00ef0797003bc01b400ef00ff003bc012400ef0107003bc0fb400ef0c5b003bc206c00ef022b003bc06a400ef0c5901fb400160002000581ed8001607ae000585bb8001607a2000581e6800160d56000582ae800160006000580088001607c2000582d3800160eb6000581f2800160ac6000585fe8001616ea000581ea8001607b200058214800160b1a0005814780016121a0005801080016000a0077800a801de121e00778344801de007e00778024801de02420077809b801de0f2e00778562801de171e007783b3801de0ff20077850d801de0e9e0077830a801de0a860077802081122000b00010002c0f6c000b03d70002c2ddc000b03d10002c0f34000b028f0002c2434000b05630002c0f84000b05a70002c000c000b0005003bc1aac00ef06b7003bc0bcc00ef03e5003bc157400ef0bfd003bc2dd400ef03d5003bc0f6400ef0429003bc163400ef0945003bc144400ef0077003fc01ec00ff0b8f003fc1d9c00ff06d1003fc2d6c00ff0b15003fc151400ff045b003fc16ac00ff011f003fc04bc00ff02e7003fc17640891) (ReplayFast.packedGroup 3 0x3e30013c2dd4004f03d50013c0f64004f04290013c0a5c004f0bdd0013c009c007b0b55001ec1004007b08f3001ec03b4007b001d001ec15fc007b0289001ec196c007b0281001ec1d64007b0799001ec16fc007b06df001ec17cc007b06d7001ec2154007b02c7001ec0fdc007b031f001ec0ac4007b00a1001ec0604007b03dd001ec1b3c07d90027814b8009e01fe002780008009e07b6002781eb8009e16ee002781e88009e079a0027814a8009e0516002784388009e15be002782e78009e07c2002781798009e0eb6002784148009e07ce002781f28009e07c6002785ba8009e07aa002781ec8009e0852002782c68009e107e002781248009e128a002785f58009e17ca002783908009e0696))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d81ed800f616ea003d8076800f6128e003d849c800f60c7e003d81f6800f60506003d815b800f603e2003d8241800f6072604988013c03fc004f00010013c0f6c004f03d70013c2ddc004f03d10013c0f34004f028b0013c2b7c004f02950013c21c4004f02e10013c173c004f03e10013c0bcc004f075b0013c2104004f08290013c0f9c004f) (ReplayFast.packedGroup 0 0xf60eb6003d81f0800f60b82003d8092800f6008a003d81f1800f60002))))
def a21 : List (Nat × Nat) := [(1,0x1c407f83901800ae05682a013c080), (2,0x1c409704a01f00c005702a00e2024), (8,0x3880ff072033c1800ae05682a0122080), (14,0x8003c81c40dc03e01b80c005e029013008403200e), (16,0xe203f01c20c0052028013e09104602140e204f01780a404c00f), (19,0x7101fe0e406002b413e09104001c409e03001780a404c021), (21,0x1d60cd05d82b414808c), (30,0x1c4073834019a0c004282000f207103700c005e029013008003200e), (40,0x1c407c030010006102780c005e029013008003e011), (59,0x3880ff07c03841800ae05682a013c09804882000e204f), (63,0x6af0e203e010007102780c005e029013007c034011), (64,0x1c4038813c05e029010006402200e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x784388001e0022000781ff8001e0046000785c48001e0ece000783fc8001e0da2000780038009616c20025840e80096017e002585898009614c60025841980096150e00258346800960c020025804f80096057200258136800961436002581fb800961062002582a18009603020025812a8009606b20025814f8118a000f0bfd0003c1b44000f05cf0003c2dd4000f03d50003c0f64000f04290003c1634000f07670003c2e3c000f0b890003c0004000f03db0003c0f5c000f0b770003c0f44000f03cd0003c0a2c000f0adf0003c0a54000f08710003c0b84000f06b70003c0f84000f02f30003c1d6c000f08410003c0f9c000f03e50003c0f8c000f02490003c2514000f01a50003c2fac000f0be50003c2d6c000f07210003c0a04000f034b0003c0c7c000f065b0003c0094000f02a50003c2844000f065f0003c0fb4000f029f0003c0764000f00070013c1e94004f05e70013c0e8c004f0a610013c0474004f05530013c0a3407750025818f8009605c2002583ad800961082002584148009607ca002581f18009607c200258214800960cc6002581fd80096084e002582788009600960025802f80096024a0025809d800961622002583a78009609fe00258224800960aa6002580978184a00470b750011c0f54004700010011c0044004703ff0011c0f6c004703d70011c2ddc004703d10011c0f34004700030011c0a2c00470adf0011c0a54004708710011c0b84004705cf0011c0f84004705a70011c15740047075b0011c2104004708290011c0f94004703e30011c158c004703d90011c204c004700ff0011c009c004700230012c00fc004b00ed0012c198c004b003d0012c1704004b00450012c012c004b00690012c0494004b074d0012c18fc004b074f0012c1e14004b06e90012c00941339003f85ba800fe07aa003f81ec800fe07d2003f85aa800fe0afe003f85cf800fe0146003f841982a1a007b02f3001ec0004007b03db001ec0f5c007b0b77001ec0f44007b03cd001ec2dd4007b03d5001ec0f64007b00ed001ec00f4007f02e3001fc0bc4007f02e5001fc1a94007f065b001fc0f2c007f08a9001fc29ec007f011d0274400f60cc6003d8076800f601fe003d8179800f61466003d82f9800f60dae003d801d800f60096003d8091800f60146003d804a800f60c7e003d82e2800f60232003d829d81ba2004700270011c03fc004700010011c0f6c004703d70011c2ddc004703d10011c0f34004702950011c0a2c004708710011c2b7c004705cf0011c0f84004702f30011c1d6c004703e70011c0f94004703e30011c2dd4004703d50011c0f64004704290011c16340047083f0011c0924004709450011c069400470beb0011c2f94004707210011c0d2c004700210011c1704004700450011c041c0047004b0011c01a40047081b0011c1504004703f70011c08a40047002b0011c2124004702c10011c00f4004703e90011c0fac00470b9f0011c161c004708b70011c008c114d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2781f38009e07c6002785fe8009e192a0027843d8009e096a002785578009e107a002786488009e04ce002785f18009e10da0027864382722004b03e30012c0004004b03db0012c0f5c004b0b770012c0f44004b03cd0012c0a5c004b0ae505694008e0002002381ed8008e07ae002385c68008e052a0023835b8008e16ee002381e88008e0ac6002381f08008e05e6002383ad8008e1052002381f38008e07ca002381f18008e079a002385ba8008e07aa002381ec8008e0852002382c68008e107e002384618008e115e002384ff8008e128a002384ed8008e10ca002383568008e1212002380088008e07d2002381f58008e0fb6002385cf8008e0c66002385258008e07ee002382e28008e0bc60023845f8008e0c1e002385858008e07e6002380308008e0be203fa8008c0004002303db0008c0f5c00230b770008c0f44002303cd0008c1ab4002302e10008c242400230b8d0008c158c002303e10008c0bcc002303e50008c0f8c00230b750008c0f54002303d90008c03b4002306a10008c1bb4002307ad0008c1b040023003b0008c1dc4002308e30008c014c00230a250008c2d94002303dd0008c1cb40023057f0008c25240ae5000780018001e052a000781f38001e06ca000780008001e07b6000781eb8001e16ee000781f08001e0b4e000782ae8001e0eb6000781e88001e0ac6000781e68001e17fa000785ba8001e07aa000781ec8001e0852000782c68001e0516000782e78001e15be) (ReplayFast.packedGroup 3 0x8305990020c0edc008308f30020c26a400830aa50020c106c0a49003d848b800f607ca003d8000800f607b6003d81eb800f616ee003d81e8800f6079a003d85fe800f616ea003d81ea800f6096a003d85aa800f6159a003d8648800f60d52003d853380fda00770001001dc0f6c007703d7001dc2ddc007703d1001dc2424007703cd001dc1ab400770b8d001dc158c007703e1001dc0bcc00770bfd001dc2dd4007703d5001dc0f6400770429001dc0b34007700ed001dc1a84007704b5001dc1b040077003b001ec0414007b0c91001ec18dc007b052d001ec0fdc007b0401001ec2164192d002781258009e10a20027848b8009e0d6e))))
def a22 : List (Nat × Nat) := [(3,0x1c407f83901800ae05682a0122080), (8,0x3880fc06002a013809804802000f2071018009804001d), (17,0x7101fe0e4070833c1800ad054027c12008003880c005e026), (18,0xe2033c1800be056827c042011), (19,0xe203fc1c80e006783001600ae056827c132090), (29,0x38810107f83901c00cf06002b415009804802000f207101800bc04c020), (30,0x7101fe0f8072038019e0c0056827c0f007101800a4032011), (31,0xe203e01c00c004001e00e204f014808003a019), (32,0x6af2e8155438816009d04601c008003d01500a004901f00f0076037015008003c01c00c8048014008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1650 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1650 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1650 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1650 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1650 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1650 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1650 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1650 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1650 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1650 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1650 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1650 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1650 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1650 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1650 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1650 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1650 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1650 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1650 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1650 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1650 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1650 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1650 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1650 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1650 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1650 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1650 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1650 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1650 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1650 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1650 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1650 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1650 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1650 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1650 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1650 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1650 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1650 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1650 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1650 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1650 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1650 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1650 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1650 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1650 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1650 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1650 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1650 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1650 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1650 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1650 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1650 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1650 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1650 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1650 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1650 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1650 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1650 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1650 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1650 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1650 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1650 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1650 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1650 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1650 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1650 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1650 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1650 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1650 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1650 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1650 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1650 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1650 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1650 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1650 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1650 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1650 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1650 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1650 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1650 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1650 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1650 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1650 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1650 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1650 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1650 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1650 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1650 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1650 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1650 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1650 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1650 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1650 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1650 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1650 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1650 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1650 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1650 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1650 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1650 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1650 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1650 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1650 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1650 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1650 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1650 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1650 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1650 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1650 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1650 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1650 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1650 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1650 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1650 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1650 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1650 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1650 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1650 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1650 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1650 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1650 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1650 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1650 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1650 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1650 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1650 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1650 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1650 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1650 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1650 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1650 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1650 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1650 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1650 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1650 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1650 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1650 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1650 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1650 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1650 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1650 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 56, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1650 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9080) : outRef i%2≠0 → outRef i/2<1650 ∧ newAt (outRef i/2)=i := by
  by_cases he0_71 : i<4544
  · by_cases he0_35 : i<2240
    · by_cases he0_17 : i<1088
      · by_cases he0_8 : i<512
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
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
        · by_cases he8_12 : i<768
          · by_cases he8_10 : i<640
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
          · by_cases he12_14 : i<896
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
      · by_cases he17_26 : i<1664
        · by_cases he17_21 : i<1344
          · by_cases he17_19 : i<1216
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
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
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
        · by_cases he26_30 : i<1920
          · by_cases he26_28 : i<1792
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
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
    · by_cases he35_53 : i<3392
      · by_cases he35_44 : i<2816
        · by_cases he35_39 : i<2496
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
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
        · by_cases he44_48 : i<3072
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
      · by_cases he53_62 : i<3968
        · by_cases he53_57 : i<3648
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
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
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
              · by_cases he60_61 : i<3904
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
        · by_cases he62_66 : i<4224
          · by_cases he62_64 : i<4096
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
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
  · by_cases he71_106 : i<6784
    · by_cases he71_88 : i<5632
      · by_cases he71_79 : i<5056
        · by_cases he71_75 : i<4800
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
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
      · by_cases he88_97 : i<6208
        · by_cases he88_92 : i<5888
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
        · by_cases he97_101 : i<6464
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
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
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
    · by_cases he106_124 : i<7936
      · by_cases he106_115 : i<7360
        · by_cases he106_110 : i<7040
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
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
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
        · by_cases he115_119 : i<7616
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
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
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
      · by_cases he124_133 : i<8512
        · by_cases he124_128 : i<8192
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9080 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9080 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9080 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9080 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9080 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9080 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9080 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9080 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9080 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9080 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9080 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9080 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9080 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9080 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9080 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9080 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9080 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9080 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9080 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9080 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9080 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9080 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9080 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9080 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9080 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 50, newAt (1600+i.val)<9080 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1650) : newAt i<9080 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
