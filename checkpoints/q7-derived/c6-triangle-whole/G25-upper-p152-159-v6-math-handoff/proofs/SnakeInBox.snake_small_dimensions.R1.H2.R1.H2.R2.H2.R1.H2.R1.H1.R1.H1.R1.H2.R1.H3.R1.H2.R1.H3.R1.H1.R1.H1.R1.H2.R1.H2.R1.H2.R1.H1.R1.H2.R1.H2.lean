import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x9f1853ba03e7da0d691bd46ed1ba9fea7ed9f667c40b410543fe82ce417c1dd41541db414c1da414872f32c8a93366070032006d229e67ec9f627c314be7d72ea43472e802c60b248df0b101d0073495e25743f314c81ac0c845221468519103030c0c2c2cb0af42b80adc0fc03e4198 else 0xb59821608014b052982b051d825608e83ea0de82da08a8139ffe7f29f7a7c938a0e294da8e6738ad4064fc96c24c74dab36b14e34c5932d36b550c36d531c58154e2a0b28219ffa7f19f74b862ed11ca2ebe82ba0828119ff67f09f70924249503525c91631d61119a07e8109ff27db) else (if page < 3 then 0x49e92886421182460518f62ad188460118b462a84aa0c27cd3760de866b0dea37acdd766c19ab9ef27af9e90cdf6401a2b3375a6e63eda5e2d298a12d0cb452d11a491ee47a81ec9996626189763c6849a0bd99b142d8451430515152c54a66cd99c665441a106582c60a582662cc2d7 else 0x6eba891a23e887a13a844a0f6834a0aa81aa01e7f99f967d1a23a84da0ce829a06680658bda7569d1b3da23684ca0ee832a0a2818a0167e39f3da606991b32547151e54a151d549d52a6949b24a21284ba0ea831a09e8179f393414cf93534cfd355670934067159bf6c819c149ed90a)) else (if page < 6 then (if page < 5 then 0x7bc644c8f01dd98ed5dd682be1f6818205f8a5a07a81e61c5811208b822a1e1813e1b67b822537b6a24b8929ed987d5e67860a17f7719dc28605dc1770217e76fe0017fb1da67da5f757d95f647ad9eb5795de597961cf45e497945e8dad46b55adc6df57965e95ad75ea9ade6df97ae else 0x778a684777a67c99ed83c610d84261017f45ffd7f060057f1600d7f25ff58065fcd7fe60022f8931e302932e2f695262fd8bde2fe93164ca95215cf578d5d058ed63e58e14ae52e153454dd531840a0cd90660e592120f192fe0f0901e0dd914a3ba912def67bd64547bd1ef37bca44d) else (if page < 7 then 0x9d025da9d067839ca27279dde4dc927e4af9b7676b92ae6db9e0242f9a9e6ab90de6aa9dce3168c566eb8b4e6d38b3e2ce88ba2249a962299a7e6a288ae7219a8611f846211b847611c9b861169a6e69a9b0a6c17f9997a653d956654d9d9676200e7e0666e7dfa66a7bfa6b079da668 else (if page < 8 then 0x16b85905dce65b605dbd06f39bc86ed1bb06e69b966e09b596d1db3e6ccdb256c2dae26a75a8569e5a66694d9fc642d8ad61696fd5a35588516943f4d7d28d474519141b90103cc4df23380bba2d3c98323e07c1153841e0d942de054a64a99326509d666519d6a75e9d826229e6e5d8 else 0x3e54f7a35d0d69359cd55354cd4b3520d4134b0d1a3464d0a33e4cf733b8cec31a0c5b3164c4a30dcc3630d0c3330c8c3130c0c2a30a0c273048c103030c0b3018bf82fc4bef2f88bc427dc9e7265c869216484d211c814201c64518dc629189461c1848611183c5f017b45d017385c1)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x7601c4a3368c56ae98e963718da6199863618185d5cc97315ca17205c7570a56b558c5251490523d48e520d482520547c51c947151c12e74b852dd4b392cc4b2d2ca4b012b44ac52a848e921f48591dd43dd0f543ad0e943950e143810d743410cd43090bb42d90a5428509f4208fa7 else 0x615583023d182f21a0860217c85e68940e859f0ccb49c95ed57b157d2cb516d538116653788f6403c8eb5a308f14025587402157523bd456514d00104e4ffd04e0ffb3dd4f5c3d3cf4e23a08e2238084320087f50c883120c3c30a073c1b306a419a065c13a043010604040fb207c336) else (if page < 12 then 0x88065958842422950a207907254185465988552393964639294a25258e25d238525ef77ae5eb77ad1ddc76a5d9d7515d257425cfc7685cfd73bda316c11b926e19b8547411cf6ced1ce6ce506c616506b6c85b1e6c6d83760d9afd3e98fa13e80f9f2ee0bb669c498225fc9812601a4a else 0xdbd6667f41d8b12722032de5fd19b6a6a9392a3a1061669935892dc3b016ad5acd3d343713ba623e795917a6b89e063c78f2a3c89a2677299e26779dd6766898e262898673c9ad619a9c9a68786627229a1a72099d26739c367239c4270c739a2a197de2b692325ab921e5aa8846423)) else (if page < 15 then (if page < 14 then 0x8401a004c8cb23308c623108c323088c023054d04bd923f441d76e5799ad16825a476634c6f299db196c69afa69ada6a68898ed6df1b366cd405a6225bac6e9dbad989400065da5a757aa53e5361bcd6f0e8cca31a8bea2f68bca2ea8b9a2e28b7a2da8b5a2d28b3a2c803d5a8c12e else 0x590557112f22ec56c26712f4d0d542b05404ae643164156e46ba68c36111cee4445f6a3640c7029a1abe5cd1e5d7af9fdc7f36069068c0373331be6399816a7cedc1293b0e9749753664d2463463593bf6ba99ba7c2d8d43dd28c065f19bb4d0c08b0125ea49c787d73d14f3b1f9c7eb) else (if page < 16 then 0x69ea6129d2e5f286a61a8781c286695dfa07799fcc94366f80f7e354791de087795f058d2a34e9416509941de0d805601d984dfa97e75fba7635e208f6a3d69af9f3d8dd9bff6ff2469919e6499d09bcc95b1d5d09b008231715fc0e928ca549a0bf836e40b3f4953b84845fb873c08a else (if page < 17 then 0x134c0043af59e13b2027c3edcfd40f2c27f09ed563559157007ed6ae5ac047c121049d13313d24f7d3d54f5847a132c4e508764f90dc824208edf8b22720fa7431d4f820e57c782612f8b662d785da3509bde6267c75f1698ae19b75aa02678c9e2d8eb9ea691160258f318477d6e58e else 0x772180a09590276a7962c0e953620a0962d047811529d15580dc104e2e748dd0640eb25a864f0891650b96360d07755ead42fe5c29b51ecd55bdd3183a9e2f7f50e7681b825597b02f20f6e59799163b07a7e5397a3e738891a5a00808e273910ca64cd13c82245d8e05656b95ad9665))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x208408367f5f5d3eb502b21b5b8b06ee8cb38a866b5a899fe1c99ae36809a11668a1f06968b4812798d28d356b284d9d646c39a036a84dd14a8dafb5dbd88a66398ee63bd241442598f5dc15e853492f8622da0a4245aa4564959309762b06805a0d82a65c90e884e49b0e4bc3e35d60 else 0x47033349c5529447934639099a3848134e24c892b540db784ff410a40b9ae81378de3a310fae21b9b173b3a0d353e1f137c4906641942a21929a0647b5acf0a9169b1b799a63789a106bc06dd0a8cd47932586a61ad9b921ac8015a714bb3ebe8c81c442a50211ae7617871b02a803a) else (if page < 21 then 0xca0c852e009281d6d0e60cc81f0467cfc1548cb62086087f0f3517982f8de173fd01e23f91222a042897d35b735cb059b185c5b42738bd526b5b6e4b3e21e9b5e11393b544b3ec006b1f2536712f44d122e091f0d4c29945456015810334541446b129815e12e117739fc2800c3916a else 0x75dda37330854d6c341c62d264d8094d1d282884ff4d35b097b601569c611d8375144a1a10ca160714d901b809065f5f973f30e5757ed3ab3a7c2707434e9c5f8d6e3405813d7f94de45b1209d6bbd9b84d71aed321ce56249c2e801c0fba45c8b7a1224fb91d6451c45200bb3aad379)) else (if page < 24 then (if page < 23 then 0x3ac209738ec988269d8e4192c98a43e50d629a5a0035f8c7130e4d461f18f4c725cf4d3389be25a165cd78ad3fe44fc44b45742223805a4020781d76748dd386c141e77b447255891cc9c68e249a3501f68e49296c3199e46687b69dc53bc05516de5b7dd625b896dc55964bb39ad133 else 0x889a70b911960e6645b13463102140448a06a8074788edd21747cf0313097a13f904581b214fc7ee16921bbc7143ed4a6d6dea50644850d84549ae497b57ce3248079372816d1130b6c31e24d640e00777c6a4cf9dbdfa310f9a380e640724abda0c9a39ce059ac9a9207081b12ed9bc) else (if page < 25 then 0x815dd2d7ea0f01601131f32b14fb603623a71ed5ca731139771ce7177c4270779fd5e47271e4b4be4e52702d0ad7104d78015c9ae4bad1eb712548675c27437129e4c71d5c451fcdc4c7111bd7055616385d5e1577d271d4e9580b5a9d89c5a955de86c93b93358a6a086d369136dcec else (if page < 26 then 0x80ea4ad63f99a138fca8350e41be84d22d280cd78d90420b9762032b5491bab991d4206da21bc6da61ec35c572b6acdab88b24e9502bd5f67f39c845eb073750e99f35041cc55051def454e4017475e231d0874167d0f283c3c9477739d0b934a2e53c556273c61f333c4cefc6facf16 else 0x6c3e1eb01b53b88681443154006a11484dd73a537c024d15c0324ae12e34e5d225d8fd3674e023b04490122c4f13aa532a725597b2b68765556848d132084140894ee72a848c983a1dd096cb5c0c75cac66d93ad87a812945e953f98de60673401b85454fd64c60450368d7781d7101d)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x53d046a37e497d68fa4040fd9ae180e662c42d1f4e77f53cf833cf9e5495b796ddc23d4e0c16786d62b997925e15034ebf6570704735e60b42bdb6c6e984d0947c87071f0eb54e9a6016ea532c59d902f72364337bbdf4750f114481c968881d9b146fea8c16a998de9d94f123bfc1e1 else 0x32f87023d687352d64f5995154c54e78f198991a76953d56a5965aec47b8341904d68f7a5623781fded44c6db6d11f8aac5e98768813a2238a2962840b19d572a59aa963d15a4f1d36d5b4d3af037525c1da4e12964143577c943e45ed1762f4272b5ef97c865357f75ec548a667c618) else (if page < 30 then 0x877e1dc45a5954732a33792e633f7365cd592a85886b2a2eb829a0ec838279160f40329de1ce18d064fa905e34993824df70d5fb97371ca28c5e6e4865e49d9bc1b846e0e6e59c7272c936621a8c4a7059d88b8e047e439516e8ce39ea0ee7d8a0658df0b468442607958a0d183ec86f else 0x88fc0e098c0f1a74c20437fb807f7071fc0815a09b7061c897e41f007001d0a705dc888a54089977630e87ca1c03c4252198d233902308ce2dd619d836606a9705af26bce0f43c0a05560e1c8396b679372ca051733dcce8cbe4e88fb26407275cdf9201ccd97507c49811c3a72061ed)) else (if page < 33 then (if page < 32 then 0x5efe5d55f0e4f573757cd783179a5e7662e93e17c998e649137380a0601dce393cc44f6e853a1658550853f8fe1707dc3e721e3b24e553a259f968684114273ab1c7e5f4d7d5753649492493fa5f61fe24914fa56ca28b1194109a1761a703b7a8b0400c1bf00d11896b647570cd5a18 else 0x5c542a632901ea65bc4e602b596d043d7b9730027773611496d691686c61150506107117293828b7db8e19d90b14098fac4594b81415da4168cd41676948b53b7254432ad9974e6015391904636c299a853d93a796c1ab211d9d653a819f099c8bb964be3518416490841979c5f2d980) else (if page < 34 then 0x60ce52348f96c65b1dae566f54a1570a2b48a059b74a816464f9d3723f2865638cd6c93d616786a6da1464e1b524d299655a09959658dc8570fc0b0899477c02601715b653000265932731a24094294030361c9a6ded5e5690952b017d5c695a893e8a322698ac94c741fd4682b95080 else (if page < 35 then 0x62565b65a500a5029993d5a4d95d38dc0a3029c0a26248dd0662198712e9abb98cd93c1de40735b45fd73811689390e219394406765ac1a864cc718711dba01a900a896b1d1b394e3db3a613bd5aa511460221956015f4c450046e710a4d1560493555389999a3e4627a81b947585f1b else 0x28d1028539b62460632c5537b018489f551965a64d5890624d896))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x13b4e2694e5b6c880959d2ed97eb82d5203408138e02e97ed2d6465e38dc6dd41e478789496fd5f7d6b25b1544055a44495b1931c2e780c082ec0a0079d7e9702c5c45faa5ff5634f1d4614bec47e17e86feda3203647c95b04eae88f116c2b88bfe4e897ec66e98cc2d50b8e8950a77 else 0x7c7116d65bd38f325d0c66a517dc830a924a492924a492924a492924a4911922f8692474620963fc69240f940003c60078035115a45bdb3a30d078830a871858e200c45a209d4e7d38c5fc1d000f31fcd6c1516e00e1c5757c1b1850b907a818222b851d3ba6d099ea30f90c75fc6123) else (if page < 3 then 0x30fe924a491979a492924a4929245ece924a492924a49189ba492924a4919ffa4913b3a492924a491be16c186795b39ae73c9a438228d75682cd25445c1024399d293894e09a70d5ca777a0e4073f9de788f95036eedcd47b4928974356617f2d3b18ac53b2880292484b02884e8516b else 0xa492924a492924a492924a492924a492924a49292453f8fbca492924a49234da492924a49007aa490caaa4929242fae924a492924a492924727a924a492924a4916ac38b2924a4929245f1e924a492924a492924a492924a492924a490e4da4917b2a492924a49292449e6924a492924)) else (if page < 6 then (if page < 5 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292433ae924a492924a492924a4906bba492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924) else (if page < 7 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a49292440c2924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else (if page < 8 then 0xa492924a492924a492924a491167a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a4929243932924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924) else (if page < 12 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a4916baa492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924)) else (if page < 15 then (if page < 14 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924) else (if page < 16 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else (if page < 17 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924) else (if page < 21 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924)) else (if page < 24 then (if page < 23 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924) else (if page < 25 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else (if page < 26 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924) else (if page < 30 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924)) else (if page < 33 then (if page < 32 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924) else (if page < 34 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else (if page < 35 then 0xa492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924 else 0x2924a492924a492924a492924a492924a492924a492924a492924))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x978447780bc05600f9684a65a119d602f015802f580ec05a02bd602f01680afb01780b40572908fca423b2908cca4223a4052025004e901880a404fa4052027012d20270128027380dc05e027dc05e027003e701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027c204101080470810404201d8202100e80670810404201f8202100f80460808403e01d8403e01d008c201f00e80663e11d8f84663e111be01f00d803e3a119b603b00f806fb00f806c017d807c03a01bb201900a8026c806402e009b201900b8057201700a8026b80dc02e007dc03e017003d700f806402fb807c032017c402200f006cf017807c01f7807c01e0079e01f007802e780bc02200f9e01f008803ef00f804401f3405a01d006da011006802fa011006802e480a403200992029008802648064022009a4032011004d201900480169008802400b48064012007,0xa600a4a0a1c0a0609f009c20994096609390923090d08f708e108b308850857082a07fc07cf07a107740746071906ec06be069006620634060605d805ab057e05680552053c050e04f804ca049d04700442041403e603ba038c035f0331030402d702a9027c024e022001f201c50197016a013e011000e200b40087005a002d0000) else (0x28812408a009d20510248116c8144092045c502a811400b8a04d0228017140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0070020a0030010004101e00e0060020c104081040638204101f80c6040fe04101fff01f80dc05ff80dc05e01ffc07602f00fff01f80ec06ff80ec06e02ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d80de7612f9d84b67611f9d8476761199d02e80f403e01e00ec06401abb03d80ec0377607b01d80aeec07602b00dcdc25f37096cdc2533708fcdc23b3708ccd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e0320135b80dc04e017e204101880a7101780a4023880bc05a0299784b65e12997847e5e119,0xb2e0b000ad20aa40a750a460a1709e809b9098a0974095e09480932091c090608f008da08c4086007fc0798073406d006a106720643061505e805bb058d05600532050404d604a8047a044c041e040803f203dc03c603b0034c031d02ee02bf02a90293027d02670251023b01d70173010f00e000b2008500580042002c00160000)) else (if page < 3 then (0x3681ac09a02de206d03580b7881b40d604df206902480a7881a4092029f207103480a7c81c40d2049f206903280a74819c092029f206903380a7881a40ce029b08506c212fb08447f817c09e01ffe05f02b807ff817c0ae04ffe05f02d807ff81840be01fc205f027807ff81840be04fc205f02b813eba10fae8436ba109fa06102e8077e81840ba04dfa06102e8157081740b601dfa06102e816f081740b604d8103c81840b3e40c205900cf90308164093e40b205500cf902c815c033840b205700cf903081640afc40c2051008e10288124023c40a204f008f1030814409fc40a204f024e1028813c093c40a204f026d3c2834f097f1037814409f4e03701780a004f025011801d4e06701b80bc050027812808d4e06701780a004f025011801d4e06701b80bc050027812801d9e06f027803f3c0be04f007e781bc0be04fcf037814409f9e05f028813f6813408a00dba04d02280376817409a045da0510268116e8134096045d604f026812ec812408a009,0xb9e0b700b420b140ae60ab80a8a0a5c0a2e0a0009d209a4098e097809620934090608d808aa087c084e082007f207dc07c607b007820754072606f806ca069c066d063f061105e305b505870559052b04fd04cf04a1047304450417040103eb03bd035902f50291022d01fe01cf01a001710142011400e600b8008a005c002e0000) else (0x4081fc0fa079bf85e6fe171bf8586fe141bf84eefe137bf84befe12dbf84a6fe11fbf8476fe119bf8446fa171be8506fa12fbe84b6fa129be847ff81ec0d603bfe07b035816fe81ec0d605bfe07d03d81aef2171bc8506f2137bc84bef212dbc84a6f211fbc8466f2111f20750348166040f207502cc081e40ee069ee06702b80dff81dc0ae037fe07703380dfc81dc0ae037f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e2141b884dee212fb884b6e2129b88447f81bc09e02fde06702780bff81bc0ce02fde06b02780bff81bc0d602ffe06f035813f881bc09e02ffe071037813f881bc0ce04ffe071037819f881bc0d604fe206d02680b7e81c40da04d,0x83b080c07f607e007ca07b4079e07880772075c07460730071a070406ee06d806c206ac06960680066a063c060e05e005b2059c05860570055a0544052e0518050204ec04be048f04600432040403d603a8037a034c031e02f002da02c402ae02980282026c0256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0xaf05682ac117760af05682af9c16e0af053db82bc14e087e705782a414f5e0a9053821f841820a1048f08304142099e10508264123820a104c8247841820a104ef0828413a091c10508274123c20a104e82668413a099048f0828413e091c1050827c123c20a104f82668413e099048d0827c13a099db05d826c117b60bb04f826eec13a09b045ed827c13a09bbb04f82741373e09d04d822f641720a104cdc8284132089d905c826412f720a104c825f5c16e097043db827c12e087d705b826412fae09904b821edc132097043eb827c1320979f04c825c10f9e0af04f823ebc13e091047cf824411e087b1056824411b9a0ad04e82373413a091046d6827412208dcd04e82341175a09d046822e84132091044e48264122089a904c8244113320910448216040e2061020c081e40c20418103c81c4083020790388186040fa071030c081f40f20618103e81e40e30207f0308106040fe071020c081fc0e20618103f81e40830207f03c8186040fe079038c081fc0fa041,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xe7067831c10fce0d7067831f3c1920c7043f3833c1920c7d7067832418fca0c50428117941aa0c5022ea833418a045d5064831408b0106082840830106082c4083820b10508106020c105c8107041720a1020c041820bd020e082f4142041c105e82c40830106082fc083820bf05081070417e0b1020e082fc172041ff05f82bc13ffe0bf05b82bffc17e0bb04fff82fc1760afbf05d82bc13ffe0bf05d82defc1760b704fe082fc15e09fc105f82dc13f820bf05b82bf0417e0bb057e082fc1760b7be05e02ec1640aa04d00ebe817c0bc05d82c815403afa05e02ec1640aa04d00ebec17609b01dfd82ec15603bbb055826c0777c0b805b82c814c09601b7b02f81700b7059025806dee0b704b80dfdc16e0a701bdb829c12e037f106082c4123e20b10548247c41820b1054f882c415a091f106082c415be20b10578247c41820b1057e082c415e091f105882bc153620af0568247bc1620af055d882bc1560a7b105782b4157d60bb055822fac15e0ab045f582ec15e0abbb05782ac117d60ad055822eec15a0ab045f582bc15a0ab,0xc880c590c2a0bfb0bcc0b9d0b6e0b3f0b100ae10ab10a810a520a2209f309c3099409650935090608d708a80879084a081b07ec07bd078e075f0730070106d206a30674061e05c805720543051404e5048f0439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x7f83ec1d60dbff07e83ec177fe0fd07d836ffc1fa0fb075ff83dc1ce0d7f907b839c1affe0f907b839fc41de0cf057f883b419a0adfd07883b415bfa0f10768337f41e20ed072f883b41d60adf107683ac19bfa0f107683afc41d20c9054f883a41ca0c9f9074839c193e20e907382a7c41d20e7064fc83c41d20e7ff06f833c13fc20df067827ffc1c20df067fe83841ba09dfd070837419bfa0dd06d8277841ba0db04efc83841b2099e106c8324133f20e106c8327841b20d504cf083641aa0c9f906c835c193c20d906b8267e41c20d906bf083641ae0c9f10708344123e20d10648247c41a20cd048f8834419e091e1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c193e20d10678337841a20cf066f703781a00cf065031811ddc0de068033c1940c602777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dde0cf063813f7c19e0c7027e7832c18e08fed066831411bda0dd0668317341960c5046f683341960c5eb067832c117d60cf066832f641920c5044f483641920c5,0xc830c540c250bf60bc70b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b3035d030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x78027812007000f00430013809002000700219e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d702be881473409b92049c7023df80fef407b72039b3019d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e5402b220118f007c680362c0171200985002c041e20e1060c041fa0e1060c041fa0f1060c041fa0f1070c041fe0f1060c041fe0f1070c041fe0f9070c041fe0fd070c041fe0f705fc041fe0fd07dff83ec1d60bb,0x70706be0675062c0616060005ea05d505c005ab05960581056c05570542052d0518050304ee04d904c404af049a04850470045b04460431041c040703f203dd03c803b3039e03890374035f034a03350320030b02f602e102cc02b702a2028d02780263024e02390224020f01df01af017f014f011f00ef00bf008f005f002f0000) else (0x7c03300f004c011f802d80e0036011fe03e013c07c03c007bf01c009e03e018003df00e004f01e00c001ef806602780f004c00f78033013c070026007bc019009e038012003d980c804f013009001ef006002780e004000f7802d813c07001b007b3015c09e02600b803d900ae04f012005c01ecc056027809802c00f6602a013c04c014007b0015009e02000a003de009e038008c03d9809e026008c03dfc0f804e01f80f001cfe07002700fc06000e7c03801380780300073e019809c03c0130039fc0c004e01f808001cfc06002700f804000e6002700e604000e78030013807002000738018009c03001000399c0c004e013808001ccc060027009804000e7802e813807001d00733017409c02600e8039900ba04e012007401cf805702700f002e00e7802b813807001700732015c09c02400b8039800ae04e010005c01cf805602700f002c00e7f02a013807e01400733015009c02600a0039800a804e010005001cc004e010004601cc004f027008001e00e6602b013004c01600633015009802600a00318009c04c0100038018fc07c01f00f0013e00660180098013e00600180080013f005b01c006c013cc04f013003c013ba04e00e8038013fc07c02400f80780087c03801200780300043e019809003c0130021c00cc0480180098010cc06402400980480087803001200700200043801800900300100021980c00480130080010f005702400e002e0086602b812004c01700433015009002600a0021800a80480100050010f804801e0046010,0x1197115b111f10d6108d10440ffb0fb20f690f200ed70e8e0e450dfc0db30d6a0d210ce50ca90c600c170bce0b850b3c0af30ab70a6e0a2509dc0993094a090108b8086f082607dd0794074b070206b90670063405eb05a20559051004d40498045c042003e403a8035f031602cd0284023b01f201a90160011700ce0085003c0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x23003cc00fd00e5bbb0db3fc0f807001f80f0060fe07c03300fc0780267f038019807e0300133e01c00cc03c0180099fc0cc06401f8098048f806603200f004c0247803301900700260123801980c80300130091fc0f806001f80f0040fc07c03000f80780207e03c018007c0380103e01c00c003c0180081e00e006001c00c0040f006603000e004c0207c038017407803000ebc01800ba0380100075e00b603981c006df80e005b01f00c0036f807002d80f006001b78038016c07003000dbe01980b603c013006de00cc05b01c0098036e006602d80c004c01b66032016c04c02400dbc01800b6038010006dc00c005b0180080036cc06002d809804001b7c03c015c07803800bbe01c00ae03c018005de00e005701c00c002efe06602b80fc04c0177c033015c07802600bbc01980ae038013005dc00cc057018009802ecc06402b809804801778030015c07002000bb301800ae026010005d980ba057013007402efe07c02b00fc07801678033015807002600b3c01900ac0380120059900ae056012005c02cfc07002a00f80600147c038015007803000a3f81980a803f0130051f00cc05401e0098028e006602a00c004c0147c032015007802400a32015007302400a3301900a80260120051e00c005401c0080028cc06002a00980400146002e815004001d00a3c016c0a803800d8051800b6054010006c028f005702a00e002e0146602b815004c01700a30015c0a802000b8051980ac0540130058028fc07c01f00f0023,0x114a11371125110d10f510ac1063101a0fd10f880f3f0ef60ead0e640e1b0dd20d890d400cf70cae0c650c290be00b970b4e0b050abc0a730a2a09e10998094f090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352031602cd0284023b01f201a90160011700ce0085003c0000) else (0x2c815c08f740aa045b205500ad902a81179804ed804eb804ea804eb8156880c403201300900450027d02080f6080f403b0407a02dfa03d01dc101e80efc81040730407201982039014f901c80df901b80a6080e406fd402bd404b28057a80f7d00afa025ea039e404be80e7300afa033ec06e033ca02d012da025002e5014809690128016d01480973011d60239c0472808ea807402b54032015e806402b9804f6013b804eb007802eb006802f600d005f80340173805c00f1c01e007b803c00f3802400f7004801e2809400b1401a005a803400b14012005a802400b1804e600b,0x70606e506c406a30682066e065a06460632061e05c705a60585056405430522050104e004bf049e047e045d044904350422040e03fb03e803d403c103ae039b0388036803470327030602e602c602b302a0028d027a025902380219020601f401e201c201a20183016501450124010500e500c600a5008400650044002500120000)) else (if page < 12 then (0x1720a904cfc8304173820b904ce082e4153f20b905bdc82dc133720b7054e082e416f4a095f505cdc8256e414b7a0b9b3052dc82ceec16e0b3ad05482966412a0859d04c82572c15608bcb046822eac11a08b9b046822f1c14e08797047821f1c112087c505282171412a085c50468217141120858b043c582161c10be40ea055f2075032fd03c81d7b81cfa81cfd81ac057bc0d602bf606f035ed03580afd81b40d7dc0ce027ee067023ef033809fb81bc0cfdc0d2067de069033f503281176819408bb40d2065e6023d6023ce023ca023f605b00ddd02d806fd81740b7dc0ae017ae04700bdf02b805ec815c02fdc0b2057,0x791076f074d072b070906e706c506a30681066c06570642062d0618060305ee05cc05aa0588056605440522050004de04bc049a047804560434041203f003db03c603b10390036f034e033a0326030502e402c302a202810260023f021e01fd01dc01bb019a0179015801440130011c010800e700c600a500840063004200210000) else (0x110038813405e02000880380197c03f81f40f407902e00f3b81760b0057829811dcc0d6064031c10d0006102f01600a003e010007c03400ef1070830417c0bc05802667407a01f00f007602a00d7702f81600af053023b8a0e5066f141ca0c9a0030010004101f00c0041ea0e805802a414d46033015809004700371419a0c980830413c078038018003d0106082b80f007003000bac008003081780b80500105f80fe07a03b01b80bc03ebf02000fe07a03b017807d7004001c40d806802800c2d007003481980c80480145c010007103701b009e04d01871409a049fd07c83d7ec1d60abed075832fec1da0ebe7063829fdc1ce0a7e9073829fa41ce0c7ef074839fb41ca0c5e90728317ac1cfce0e5fb06d826f7c1b609bdd06d826fec1ba0dbdd06d832fdc1ae097f706f835f7c1ae0c7d906b825fdc1b20d7d906b831f7c1b20d7dd06a8317641aa0c5dd06c83576c1afb60d5d706af203501980c80628212f415a09dfd06082f70417a09dc105e82b7f417a0bbbd05d82b70417a0bbf905c8267e41720a9,0xc390bd50b7e0b350af90a7c0a2609cf09860963094008e908ad0863084007e90792073b06e4068d063605df057b05580536051404f204d004ae048c046a04480426040403e203cd03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba01a50190017b0132011000ee00cc00aa00880066004400220000))) else (if page < 15 then (if page < 14 then (0xae808802400a003001256022009002800c00484808802400a0030012f207401e00e006402400a5f40e803c01c00c80480149b81d007803801900900292d03a00f007003201200525207401e00e006402400a47c0e803c01c00c80480148c81d007803801900900291d03a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d4180040cbc63505d00eb811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04eb5057f04e0072d415fc130018e7c715073019b961c5c1cc066e587030720193811b641b405add86c306d016b6c1abc1a8054d606870660133ab1d041e0070eac72d07501aba01c5c1d406aaa808a0420028009a20cba0c802476907f03e00fc078ed20fc07c01f00f1dac1f0078e28338181c502701038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9cf8e2fc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b53698aff55010c0840030012fc08003f81e80ec04f01f47008a03c0100074034005,0xc580c0e0bc40b7a0b230acc0a750a1e09c70970091908c20890085e082c07fa07c807960764071806e606b406820650061e05ec05ba05880556052404f204c0048e045c041d03eb03ac036d03480325030202df02c902b3029d02870262023d0225020d01f501dd01c501ad0195017d0165014d0135011d010500ed00ae00570000) else (0x38a0bb01dde010007d03c81d80d0038c002080f807803801800bc054026010003bc419e0be05782a814c09fe0066032017406001d4001c20de06a834018bc5066032013c09c00f00738a0cc06403001500400147141980c805702a005c028c004f024009e040017803f8a0cc064030015c0400174001e20ee0760340153c503281378804101ff4037681a80cc064e046b1e2031408be20e406a034419e0c50424b80dc03e01b80c005e02a014f503681960ad0488236c0080030816009e049010007ed30270039698130018e283f01c00cc06401f00c1c507e03301900c003e0103901a80cc06282a4122089bb05b82c015e0a6047022fb817c0b005782a811ddc0be05782a814c08e8003841bc0c904c82465c03e01b80c005e02a007001eaa002800c0049c03d00ee8033014009c048823811408804250018007102080f8078038010554042802800d780b005682a814808ccc056027011e08d0427883b01d00e106803041616004001840bc05c02481140417004001c40dc04f02680c005b40060020008203e01d80e0061d58e06071037819005fc009003501980c80600087003300d406603201800997004001c40dc06802680c3ab1c0c0d406603275638181c40de064027de02741340990488232b807c03001740b40540264b80dc03e01800bc047bb0d5ffe0ee06d834019e0cd063013bab1c0c1c807f037819009fd00e2e06f02780beaa021009e01f00780121804c016004001a00a0027503681980cb0457f03e01ee0e606b7203501980c805a02b0150044012ae81c80d4066032008a1e07203501980c8022a381c80b405602a004aba07202d01580a8012,0x12ea12c7127011e61190114710fd10a6104f0ff80fa20f4b0f010ede0ebb0e7c0e640e410deb0d870d3e0cda0cb50c900c390be20b8c0b360aed0aa40a5a09f609c409a3093308cf089d0854080b07b5075106ed0689063d05e70591053a04fb04af0466040f03c503ad034a02f102b20266020f01d30197012800de0094004a0000)) else (if page < 16 then (0x2f808003e81e80d805cff07d03d81dc0de05f4001fe0fa07b03b81bd0007e83e81e80dc05e7c03641ac0d40640263801b20d606a0320131700a004c82581280889401a00600290130022f008003c81d80d0058de05f027c1340960476802c012208e0460223b81600af055029811d0007883b81d80e80584001e20ee07603a01a12c03600c005a02a0064001c20de06e0360141d00d8068032418c088d805c026412c09404468028012208e0460223401600a00488238119c20de06e03601a00a08003841bc0d80680282000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b0d805c028013209404460028413c09c04c0243801800a104f02701210007f83d81dc0de05f6f02f814009f04b023b7814009f04d025811dbc0be050027c13408ec6053025811c088043dc02c01520a60520223e01e00e90730390151f00e907303901900a8fc07803b41d40e40667602f015a0aa0520233b01780b005682a8149980ac04e0234114084ac04e024011a08a0427e03c01da0e406602b3c01da0ea0720330159fa0fa07c83701830007e83e81d80dced610007d03d81dc0de03f4001f20e806a8314171c506482163007502c0080032008aa801f008803c009c5070035413806000e5f810007f03b01840b603e01dc7007601f00e8064019d00e077804001e40e807103380dfc419e0be0578298123c4078833c15e0aa048f8839416e0af054cb009a03c01800b4054024e282dc06fb00b8050026412c094b604800d80210006082f816009d04cd54017807c01e004,0x11ca1180113710ed10a3105a10110fc80f7e0f340eeb0ea20e590e0f0dc50d7b0d310ce80c9f0c560c0d0bc40b7a0b300ae60a9c0a530a0a09c10977092e08e5089c0853080a07c10778072f06e6069d0654060b05c20579053d050004a7045d043a03f003b10367030302b902a1024a020101b7017b0124010100b80089003f0000) else (if page < 17 then (0x25c06e01f00c005e02600742009002800c002400c004b002000c205e02c01400416004001840bc05c02c0142c008003081780b80580104a00d003801480980480089401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900117803c81d80e806802c00e2f008003c81d00d005801c5e010007903b01d00d003888014006001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01800bc0540260075c00e206e03601a00a0030b802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a20050018008002200e0044001fa0f1077033c19a0b088014006002000880380191802c00e004001900a002230038010006402c0140046783241600a004c824411d1c02e00f004001d00d0052000f1076033c15e091d0062828012208e042e282f01600ad0550216000e106f033413a0918003e41ec0f406482e38417009904b0250111b80bc0500274134094fe06002fc16c0ae04f6002fc1740b6057027bd81bc0d806b831812d0007083781b80d00504001c20de06e03601a10107e03e01e00e00606e02f014009d04a0232f014009d04d02501190107f03f01f00f006070030014209e04e0262b813c090047822810de00c005882b8150090e805c02c01520a60447402e01600a90520223d81dc0e8073831814d940aa04d023811808bfa07703b01d60ca0557803001620ac0540243c01800b105702b015146033015809c048023f603701a00cd0650232000f907b03d01d00b8,0x143213db1384132d12d6127f122811d1117a112310cc1075101e0fc70f700f190ec20e6b0e140dbd0d660d0f0cb80c610c0a0bb30b5c0b050aae0a570a0009a9095208fb08a5084e080407bb0772072806de0695064c060305ba0571052704dd0493044a040103b7036e032502dc0293024a020101b8016f012600dd0093004a0000) else (0xee06f034019e0ca04b821f880c1020c600f2061020807403200897013c07c03001780a804df00e003c01a80cc0640305f010007d03c81b00d603b8e017007801f00e806401940060020008203b01b80c25003701800b40520260045f010007d03a01c40d603b9600f006002d015004400b1c01e008003a01a00880163c04f02080dc03e01a00cde010007903b01d009203888012406002000880380197f03b01b80d0067023009afe07a02f01700b604a00d5f40e805c02c0154088014be811804c016007002000f6003f81c40c20580278082fc07f03b01c40c204f01f4001e20e50678314161f40e106d833c19a09af107703b01d00e10587e83e41ec0f107402e2000f10770324152091e805c02c01520a4043de02bc15a0a9046022f301900b605400d8051fa0f4078838419a0bbfd07883b81d00e1066e802c014009b048822ef008003c81cc0d0038d806282e0140099042c001e20ee06682b4123ce0c905b82a4148088ee05f02bc1540a904750017608002080ec041b80cd06082741340918c016008201d00c8023fc1fa0f4070836c1792a03500b805802b0054b007602f01680a40190007e83e81d80b9fd07c83a01b00c1e605b02b81500a7ea05d02b815608af807b83981ac0b6da05d027013608afe07e03ec1d40dada05d027813809bfc07d83a81b40bac0028010407c03c01c00c00400110060022000fe07a037017808203e01e00e0060020c004001840bc05c028010407c030010580100071030817809a02000edc00e2068030813c08202fb802000e206c034013c06118030815c06e02000c80533c1920a604b023811008787013805c010007802800d7e04001fc0f407603700fafc08003f81e80d206701f5f010007d03d01d00b803c,0x140413ae138b133412dd1287123011d91182112b10d4107d10260fcf0f780f210eca0e730e1c0dc50d6e0d170ccd0c840c3b0bf20ba80b5f0b160acd0a840a3b09f209a8095f091508cc0883083907f007a6075d071306c9068c0650061405d8059c0560052404e804ac04220398031b02b70260020901b2015c010500ae00570000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x9b02d807c03801b809802755005e01100780135783800c005a02b0153c41d60dc0678334119da8d5e02397013c07c03b01800bc05a026e046af009f0235781ce2005002780c0052020008801fb51c0e800c003f810407803801800823c05e02780f804001f00b0046fc08003f81cc09e03eed407203501980c805a02b0152c008003f81840ae0490100047b51abc0e406a03301935881680ac054d6207f030817c0a9c08d5e06102f815009fc20de06e033c1920a004cf0235781e40c205a02cf0235781e40b405900cc780fe06101f008003e01a0076ae070834409c04cfd07083781b00d00505f810007f039817807dc20db05d828013a094d5c1c5042eae0e281977601680ac054e800e003501980c8060d5e0e006a017c0a804f00fe3605b02b806c02ee280e403263706001032f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce02765c06001032e02e80758d016c036c680ae01768606401235883581a805602a5fa05602a0058028e2c0e407001900c18d41800ba02000eb2f030017404001d71025011802c00c005202000c8022000fd07a036c17609de046af02d01580a9c08d5e0d702d0153f41e20e106f03701400918003f41e80e106d82ee3803c01000740340190064b80fe06b01f00c005e02a0074001fa0e106f036019e0cd8003c41d80d006782c015fc507801c0098048011f1419a085,0x101c0fc50f860f3a0ef10ecc0e680e430e1e0dba0da20d3e0cda0c900c2a0bc60b7a0b480b090abd0a670a1b09cf096b092c08e308990850082b080607d40788072f06f006cb06a60681065c0637061205ed05c805a3057e05590534050f04ea04ab046c042d03ee03af033e02f402b50276022001d6017f011b00c4006d00230000) else (0x12801c00c005202600880165803b01800b4048011005df010007d03c81ac07602dbc02000fe07903a01a006fb80d803b01b80bc05a029e800e003f81bc0c8060017e002000e206e036013c09a04101f00c0041ac40c205f02a013f880f9048f4037681fc0de064017f100fe06701c00c005e02a00b71026c07f03380f807002900b5f810007f038819c0bc03e01beb107801c2fd02b015007102080c65003801800a404c00d002cb80e206b01f00ec06002f0136b103501980c92e03881b807c03701780a401dac40fe05f02a007fab9ac758808f58804fab1c0c0fa071036819b8807f03e8083c419a0bb05682a81237e03f81e80dc05702780f806f780ad05502a412208cbb05782b414809104663405702a006e027c6c5d105702a006e027aa802700680280135f8120010db46af070836413205602a63406082c405c02cd620e00305540148044014009bf02000fe06702b813c07d0007d03881b809a0300100074023abc1c007f02f815009fc08d5e07f02f815003fc08d5e07f030817c0a9d58e0607f03881bc0c955022004f02480c004001d008d5400c8044014009e283c013c070026012003df20e7067832416e0afd6065d0e28130091ab838a04c02476a35781c40de064027d54009c600b003801000640277e04001fc0fa06e02d813c07df20e705f02ec16e09601b740376808f9f1bb6aa04400a004d01780a4040011aa8049008802801355009e0110078013b51abc0d40660326603200d40660320130091550282080030817809e04d02280c0040011aa8110027813408a0300148080022004aa8110027813408a030010004400c004,0x12b5125e120711b01159110410ab10210fe20fbf0f730f0f0eab0e470e220dd60d7f0d1b0ce90c850c460c2e0c160bfe0bb20b820b390ad50a8c0a430a0409b80979095408fb08bc0897085808010791074506f906ad066105fb05bc0565051c04dd04ab045f044703fd03990343031e030602a00261022201e3018d010000800000)) else (if page < 21 then (0x8e00f003e01d00a0044017c40a0815408202400f80767407f03580f807602d00d4d816c04101d80dc04c0169401c409203701780a4023980a803501980c804c0144b007802f016809002200b8800bc05a020008802c0112e03f819c06e03001780aa5006801b80c005e0290125e010007f03c81d00b00378f01fc0ae037010007c0351002800b404001100700223005801b808003e01900a4b00d804101780b404800cb801e40e206c0278104053e20cf05d82bc14c091d5e0e003f817c0a801fbb050027c13a08c042ca00f206501800a404d1802c010403a01900b4a00d003701780b40531802c00dc03e01d00cca006e02f01680a4011d60cd05d82c015a08ce7e0fe07801f80e1d041e00c00380102e9027012001c00865e0600240080010ba409e048007802174813c09800f0062e9027813801e00e5d204e0260038018e7e0fc07801f00e15541980ae02600bb880fd0708304133fa0fa078838419bc40800304123c40708304161740b605980cb81808f58955023c0d402f015007c02000f807401c004bc02000f207403401800b405402400e0030012c004001c40dc06c028010407c03c01c00c30010006e02080f806002f013008001d0007103701a009a03e01800bc04c00ee806801e00e00640300148098048014ec06801f00dc06403001480980480169d04b00f403e01d80c005a024005de025008003c81d80d00300148022f012805b82000f206501b80c00537e04001fc0ec06e03580f80777e04001fc0fa07603700f80772e01f00ec06002f01300440177e03f81e40e206e02f00f806f2e037010407c02f015004401d1e02f00f807602000f807401dc80d4066014809402400a0034b80dc03701800bc05201f0075c01000710370140092041014fd03a01c40c205e02680f00412803c812406002901200223c03e010007c02c00d005de010007d03c819c06e029,0x1588153114da1483142c13d5137f132812d1127a122311cc1175111e10c7107010190fd00f840f3b0ef10ea70e5d0e130dc90d800d410d020cc30c840c450c060bc70b880b490b0a0acd0a910a610a310a0209ea095008b8082e07b1073406b8063c05cb055a04e90485042103bd035902f50291022f01cb0167010500ae00570000) else (0xed07582d81600af054023810dac0cba1c502ad0010006102080f807003000ef14180051007e5f0e281963005801c0080032014003eb103c81680b2019e204001fe0fa070833c15f8005802080f806001d00c80232e02e815c0ac015fc83c41820be05e02e0140091d6212e03d81dc0dc06401f00c005e00ed6207f037819005f3e0910478197880fa05e02bc13408bd5c1c5002eb032e87141ab97017c0b904d00e805c02cd6205f02a013c03f3a05d01bc0d603e01e00ec0651802c012408201d00c804758858010006102a013c09204501000772f8314098048022f3e38a84e826c0ba05b01bc07c03c01d80e006fbb0aa811e02f015007c037010007c01c004aa804f017803c009dc0e606f03581a00cf065032009db20c906282c01400910474a00de06701c00c0052024bf82000e206e030817809a0450180083a01c08d5e17e04001fc0dc06402f015007c03bb802000e206e03281140616004001840bc0550228082000d004101f00f00600290130080011a00c5058024411c085b002000c20550280114041dc0d0067832818c0c104701071a02d815c04101fca00ca04501c00c0052026940114070030014809800bee0e705f02c015e08edd807f02f815003f8d816c0ae03f810407f0006082f81700ad0500247b51abc0fe07103781935783f80e206f032013f9f1c540fe06f017f5638183981c80660326002e808203b01c00c806002a00f80768208003881b80c205e02681140600208003c81d80e806801f00dc06402600b55409400e0060029013009002200aaa812e03700f805e02d01480380090007903b01d00d003001480980498007903881b80a004101f00f00530007d03d01d00d803e01d80a80357007c03c01b807c03a01a00c803bc81d80e806802c00c00520260124b80dc04f01f00dc05e029008d54088013c08a030010004401f7607f03c81c407603701780a7901680ac05400e006002a004fa07103701a00c205e0268083e81d00e206e0308134078030,0x16c41661162f15cb159b1576151f14e01489142613e71384130412c51296124c122711f5119c115d10f910a210220fe30f490ebc0e7d0e0d0db70d600ce20c480bf10b9a0b1d0ad40a7d0a1a09db0984092d08e408a50859080207b6076a072b06df066205e4056704f40481041103a1033102c2025301ef0189012600c400620000))) else (if page < 24 then (if page < 23 then (0x358197438a16004001840bc05802780838a0e106a827c1234003c818408203e01e00c004174816e09c04b8078038018ba00dc0608230038018aaa0f006601c0099740120010ba40c10508078038018aaa0e005401800515541800a802000a2e80260031da8b4e05a02b0152e8027803d74013801caaa0c004e010003955418009e020007bf81f80f90600046e8169c045bc0cf05d828013e09b04c8212e916a4045748b4e09e011007aec13e09b04302138a0fc066032013804101eff83f41e80e106e02efe01e00e406402e01600a905202238a0cc06402b815007102080c65c07f03580ec06e03001780a62004f02680c004001d008803ae008003c81c40dc05001800a6f00f807002000f806402c0140070022c012c04001840bc04d02280f006002d01480837607140b40568f017807c02000f804e5c06e01f00c005e02900f801e000e106a833c18a0a0027f02357817c0a804f00fe6831418209d04d02671a02b8150041018f883401820a004882301111e01f008003e0130075e010007d03c81a00ae038be02000fa07403881ac07802bd5c1c506ad0018004101f00f006e0300106b032e87141980c8bc04a010007903b019c0600290136ae0e281566c0b603b00f806e02600b6b032e87140cbac0cba1c5038814409f7f03d01b80d604f02680b4055ac0cba1c5028813c023ab838a0e5eac7030b8039010007903881b809e04d0186b032e871400baa0b6057010407fbe0b6057010407fac0cba1c5042e362fc82d815c04101fdd02d815c04101fde010007d03c81a00b0038f107603a01a00cf05802befc05001e20c1058820008203e01c0083ab1c0c2e012803881b80d005002280dc05a029,0x135e12de12a1123d11e411981159113410e810a9106a104510060fe10fbc0f7d0f3e0f020edd0e7a0e550e160dda0d830d3a0cca0c660c020b9e0b3a0abe0a2609f409aa094608ef08a3085a081b07c5077b072406c0069b063705f805870562050b04d9048d042903dd03b8032b02f902bd0281024f020301c70170011a009a0000) else (0x2000f907a03c4192099d841c506a7d03b81d80eb067833415574023809e04e02600b804101df141fe0f902765f0e281a80cdd00dda07103501a40537104001e40ec06801800a404d7e8ba20ac05400963804d01d808003e01d00a6af07001a80cc0640304b80dc03e01780a804c011e283e817c0bc05d82a81358a0bc05d028013c09d04a0217141820ba05702b4122085ba409c04c01840820219700f806002f011803af008003c81cc0d0041c6c5d109402d815006801800bc049100280124082029010004401d800ac054027008003100e0046fc08003f81e80f204f01f00df7816e0a004f826811d7e03f81e80f2076037010407dac0cba5540e2830010004101c00c003a011d6065d2aa071422004f01800a40400118003881b80d005001c00c005202601247009a03b0100074034019e060f00387e83c41dc0e806802c25007903280dc05e02d014d550e282a0098048014504100079038819c06e030014f0303901a80cc0648003fc1fa0f4076036c179dac1fc0fc04081072e04e817407301f00f003e01ded46af2aa04b80e406e03200f80760300178038009c401f807eaa011403a011006801a2004902080b403a0110074e817403e01e00ec04601a8e015408a03b010007c03bf20f107703b01d00c1057f6b09d04d82000ee06f02d814009f04701f808203e01e00ec06e026eac7032aa04b80dc06401f00dc06002f0070012fc1760a004f827412808ce202fc15fac0cba1c5072f101bc09f04d025811d100308124060019008803b2f87140ab1c02e010404001d00a0033ab1c0caa812e037019008203e01780a401c004cb80bf04f80e805dac41f006102d01640a997c38a0cc0647883b81d80e8072035019e0c50580213ab1c0c2f808003e81e80e807103300f2e8037817c0bb04f8258038018c0040013c08203e01e00e004001f009e0013c08203e01e00e006002000f804f0008203e01e00e006002f011808001dd58d5e0f003f81bc0c804f,0x167a1630160b15b5154f151f14ed14a1143d13fe13a7135b130412ad124a11f411a8115e111410a1103d0fda0f760f2d0ec90e3c0dbc0d3f0ce80cc30c7a0c230bd70b730b340add0a9e0a380991096e092208cb0874081d07c706ec065205fc05d905a7055d050604e1048a03f003b10365033302b6023601d0015300d600590000)) else (if page < 25 then (0x6b032e871419e0b00500264123ac0c505c02d814009e04c82176c17c0a004f825811d7481380900308104043fe0fd07c83341820be020df810007f03c817809e037017eb10b003e010006102f014004001dbf01fc0f207102f013c07c037cbe1c5020f141d60db05e02ec1640aa04d7883b81a00be0578280122084eb06d82f817608b01d77033c17c0b00578298109c507f83e41c80ce066032018209d0480104061c80d406783141600a90500244109da8aaa1c506ae8033c18a0b00500244119f60df06b0353601700a004c825011a08aee06282f81760b005782b4075bc0cf05f02ec14009f04c82132412208a044e342bf04d825c12805b02b8150084037013c08a03e01c00dc06002ffc07c83c018204101800834019e0b00500244118084aaa0ae05400b8051c407702c015e08e04255507e02780f801eafc03700c805c014004ba00c105080700318d8aaa0f005701c005d55415c0ac01700b2bc13e08f0426362aa833016c04c01b56824411a086ff07e83b81da0e707083781bb9e09f04782132415208a044f8833c19a0a905002441099e0910478212bf15540259e0af0478212bc12208f04245021810997c38a005f606f035c19e0c904c825bfc1ce0de06c035c18c096d8050026412c088f0068030015c0a8050024411c088ed610007f83e81f00ee07303781ad97c2e00c504001f40e2064027811406197c182041d6217e04001fc0fa06e03201780a803ed6217806b035010007f03c81a00a8049d6217e06a02000fe07903701900bc05401f7e836c17c0bb059027c075fa0e104e82681337004001c40d604f02680c2c008003081780b005000ec780bc03e01b807c03a01a00ce002000a004101f00c00400110070022800c0030810407c03c01c00c25c06702780f806002f014803be41e20e906a033018a084,0x14df1479141613cd1381132b12c7125411f011cb1167110410bb10650fcd0f5d0f2b0ed50ea60e500ded0d8a0d5b0c800c2a0bd40b950b4b0b0c0ac00a810a3509f609c7097b094c08e908ba088b0835080607e107b207830761073c06e60690065405e4057104f104cc044c03cc033f02e902ad025601ff019b011e00ba00560000) else (if page < 26 then (0x70833c17609f04b0246000ff07e83d01d60adbe02000fa06b02d81375783f80c205f02a013f8814002080f00600208e017007601f00e8067c01800ae05402400632803400bc052011003fe836c14009f04e8252000ff07e83d01b609ddc056828013a094048df00fa079036016c083ec0e7067832415e0a9fd07882b41540a4048f883341760b0056821a3803b00e806402200bbc01fc0fa07902c00df9f83f81f007e03c7e83e41d60dc060e340e202a0082031aaa0f807801e00e1fa0db04f8274133cfc1f00f003c01c3880e1067827c1335541e009e038007aaa83c018007002055507803800e0060d5e0e00398182000e106f03601a009de046af0b0035010007d03081780a00490228083ab1c0caa812e037019007c02f0148044009d58e0617e04001fc0fa06402f013c07c03bf105f02bc1540a60477101fe0f10578244109cfc1fc0fc04081e40832803c812406002901200471a02b8150090018eb032e87140e2061028df80560240082031f106782f81600af05302131a02b8120041018f8833c15e0910460222f012804001e40ce03701800a7880f105682a6ec15e0ad052024410be20b80548298148088aa81c409604a005a0290130046aa04b025003b01c00b4052026008eb032e8714180061028dd004f02400c2021ba009c048010404397026c0ba05b02b815003e01c005ba01b00d00678324132087d0058028012208e042c001e20ec068033c1820affd070836019e0c9050027ee80278130041010f6b0be03f01f007f02e00eee80278138041010ea83141780a004e8232e80270130041010da82aa83801380980300104043a00cc05802801380970488220109fa0f904e0264082021,0x1367131e12d4128a123e11f411aa1161111710ce1084103b0ff10fa80f5f0f160ecc0e820e430e070dc80d890d4d0d0e0cd10c920c530c140be20b980afe0a7109e4099b0951090508ae086f082307e4078e074f070606a20672062905e0057a050704bb047c043d03ca0374032b02d4027e023f01e601a7015e011f00b900490000) else (0x32e87141e0070035019bf41c20de068032413e099aa811e02f00ec06e02000f80380097003c81c40dc06c028013c09a030e284001f00e106a034019a0c104e8262f013605b02000f207402b80f807003701955504e024003801200874008f01c80bc05401f00dc04001f00e80380091e088030413a09902f00f806002000f804401dd00dda08003881900a004d01f00dc05e0290077e83e41e20ee07403501a00cf06403141098008003c81c40dc061028012408203e01855409701b808203e01800bc0360170088013ab1c0cd6065d0e285c010007102780c0053c08d5e55408f01840a8037017808003e004f207103601840bc05001800a4040019c680b605702000fe07d037017807601acbe1c503c81c40dc06102f0134060020bc046010007903a012408a02000c8053ab1c0c2f80e404001f40cc06402d81370010006e030813c082030017809803f0006102f013408a04101f00b4052020e046af0b002000f607703081780a0020dc05e01b80c005e029010007c03200edc05e01b80c005e02600f807403200eeac70309701c40c803b01b80c005e00ed6216004001e40e206102f014009a020e806af0bf01fc0fa064030815007c02fe406b834019e0ca06482bc12e084ee07383781ae0d0067833018c04ea803f81e409204101800a40400198003c81d00e206e02c0140052011fa07903b01c40dc0680278134071600ae04f02080f803e01d00c803b881b80d004101b80bc05202400776a0e204d80fe06a03200e005e013bc04a010007903b01c40600290135f810007f03c81780b603b01bf7037817c0b0057828013e084bc05c01f00ec03e01d00c803a000ff07e83b81c80de06a02fbf81f20e1067831418209e04cd040d005801800a40400190047f02780c005e02a010007c0351c01d808003a014007802f880e105802bc14009f0427141fc0f007001bc0c004fb802000e20670278124061fe0e706c035c18c09f04cc6006e029010007c032005b801e40e206e02801040534005f828410004101e00e2000fd07c83bc1c80c9060c001fe0fd072035019e0bef1067830417c0af05502138811e010007c03a011003de010007f03c81600aa0379601f40d603001780b4049c509d01f40d603b01b80be2006102680c003a0110074b80e204f01b80bc05201fbe01f40e807102e01340832e03f813c06e02f0148046000f207603280c0052026,0x1b3e1af21a9c1a2919b8193a18af186317c917311697160d158314f6146913dc136012e0126011e2116210e510680fe80f6c0ef00e700df00d700d000c900c200bb00b410ad20a6309f0097f091b08b8085607f2078f072b06c90672061b05c4056d051704c00469041203bb0364030e02b70260020901b2015b010400ad00560000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0x1dac1f80f803f81e809e04d01f00f006f00071036013c07c030017809802200ec680b60570278130090040017808203e01b80c004c020ba009e04c00dc02fc08cba1c502d015a000f907b039c1700b005782a7301800ac04e0100038011006f6b3ab1d0438808103f81878419209904b02471b871418174038a0dd05682a014009d0488210062028e506282f01600ad04678833c1600a004e82441114104001d00e206c03401940a0030e20304152091e800e0030008f5885e01f008003a01c40d406401bf6a37683c00e1da8d5e0f0038460070037010007c0320140044001fc0f407103701b00bc05001f00c2aa071025011801c00c005202000c802800dac0cba0da06a033014009f04e8267f41f40f1066830413b0007e83e81ca0c505e4001fa0fa06a83141797e015009002080c758197438a16004001e40c205e02d8140041ac0cba1c505802801320910274b80dc04101f00bc04c01f008f2033c17c0b705802bc109ab838a10007f83f419e0bec6c0f106082c405c028d621c403f01f00e1dac3880f103e01e2d80ec06e01f00e006e03201800bc04c00ee2839c18e0be05c02dc165780b003e01c008003e01a00c805802900078839018a0c105f02f01700b005782a0122084b003e01e00c804c02000e006102e013c0417004001c40ca04f02280c2000ff07703901bc0d4067831c17ddac2000ee07203781a80be03f01e31b03f81e00b605701c008203f017fe030015809c02000f65c0cf028813c07c030017809bc41dc0ec07383901c00de06b83501a00cf064031818a0b004c0258109f20f607a03a01b00a9e7072033c1600af05682a4117d80b005682a8119e00c005702b0150031f006002b008003101780a73413e09d048e5e05d02b008203de283f41d60cd058828013a091e7c1c5035019b201500a704c0224109da8e826afcba1c507001a80cc060cba1c507c01c40d406903301338b1ac0cba1c50725d204f0270130041010dd0067832415a09d04201840820219701b809e03e01800bc052007,0x172d16ad1630157c153d14fe149a143713de13a2137d12f012a7125111e011b0117e110b10d910a710430fc60f390ec60e7d0e330de90daa0d1d0cb70c530bfd0ba40b580b190ada0a5009f9097d08d8084d07f607850712069f065605f2050d04c40461042503dc03860357031802b402820239021401c80162012300d700640000) else (0xe204e80fe05b01500765c03e01800bc04601f008ca00f207101c00c00520239701c409e03e017808c0238d42740ba01f008c03a01a940124070030014808ffc1d60e406b833c17c0bb05bf141ae0be05c02dc1640a601b5d00e205001800410185d00e20300082021cb85d00e205001800a804f02735887100f607002dc001fe0fa070835c17c0b7d6217804001f40f206802e81680717c04001f40f407902680f35887100f607003301931b17443880f101700b358871027407903301900b203e00c802f880f105782a78803dff07e82f81760ad050027c13a08ae203fc1f40de05882bc15609f04d7101fa0e105e02b413a091dc05e02ec15a09d04a022efc08003f81e80f207101f00dc05fac43880e004081f00e11e01f00ec04001f00e805801dcfc1f00f006402780e005900f0067f01f00e004081c40832e037013c06e03001780a8023c404e8264123b40d906482675819a0bb056828013bc0c0fa07b0330190077c409701b806002f016809bfc1f00ef067830017204fff07c035019e0c005f02e41500a004f82135897402c00ff07c035019e0c005f02e415009f04202000e206102a013ffc1fa0ec07082ec173abc2e00f804001c40dc04f02680c0053ac4cba170066032010007903881b80c804f0186340a082d815c0a804201b809e03e01c00c32f18d81740ae04f010407f7004001e40e206e0278124061ac4aa812e037019009e03e01b80c005e004b801e40e206e027813406002d9701b809e03e01800bc054011cbc6362fc82e816c08003d010406002a0104001fe0fd07602ec1738d015c0a803880c73c1920ad053025812208d04465c06002b8158031d621c506002040e2041014dc0100071037013c092041014dd006a033c17c0a004200780390007c83d81d00d8dda0f80780380102041e7e0fc07c03c0102041ee07203741a80cf066831411c04ec105682a4083f00f007002040fe041e283c016c090028813c06dc50780380198090028813fe01c009004081c4082010,0x16e8169e164715f01599154014f61493142f13e313a4133e12ff12a8123511de1192114610c61096108010100f9f0f480ef20e810e350dd10d5e0d150cb10c810c520c090bbd0b660b100a86099e095508d5083b07ae075506f106640600059c050f04c50486042303e4038b032702c10284023801ec017c014d010400ad00560000)) else (if page < 30 then (0x6002f816e0a004f8267880e104e8267a084d81e00b605701c007c037014f703901bc0d4068033c19208e02772033c1820be05782a41090007083601a80cf06482838a0cf06682f816e0b0057c001f20e10678334141c80cf05f02ec1600af04272033c1820be05782b4109fa0ed07302b6e8071003c01c0087c83841bc0cd06082440c1c80cf05f02bc1540a604fc001f20e106e033c1400918003e41e20cf0568247880af0568247880ff07c83c7841bc0d6067832418a09d04c81175781c80d406603200880140060027c83c41d40e98003c41d00d406783141600848003e41c20de06803341410007c83c41dc0e406803341610007883b81c80d006682c0153c507883841b80d806a0340141fe0ef07202bfc41de0e4057f7039017c0b005782a411c084d406782f814009f04d023b901bc0d0067832818c0af0426a033c17c0a004f8274109c20df06a027f841be0d4067ef83741a8097ed073033415be20ef072033fab81cbb51d040e5fe0df06a033ff41c20dd06b7c83841b40d9ef072033c15f00070835019e0cd06082677c1a80cf04fed03581a9d40e607271027406d03580f803555025806c01d80c005a011002fc83a81d20a9e200cfb41cff811abc180079030813c09a04101f00f0041c4072033c1600af048e682c015e0a004c824411bc20cf05802b4132091fd07303901760b00568293b5169c0c205a02c8067c41d80e807083041230007f83e81dc0d406782fbf41f20f107683a01c80b78003e41e20ee06802a4123fa0f9078833c15e091dd8013,0x11bb1172114210cf105f10090fb20f5b0f110ebb0e650e360df70da10d4b0cf40caa0c7a0c4a0bda0b670b380ad40a7d0a1909b50951092208f30890083a07d707810752072306f406c50696067e0659062a05fb05cc059d0546051704f504d30489042303f403de03c6033902ef0299025001fa01ae0165010e00b8006100180000) else (0x7141fc0fc06d03041760b704d756381955025c0ae042019009e03e01d80c005e004f9078839c1aa0c5060e08104043ae0c505c0280132085d506282f01700a004e82641239e0c5058028012208feac7032fd155025c0ac05401b80c803e01800bc01c004f1072035018a0c1050026412208e0426f03741b20d405f028013e08ee406a034019e0c50580280132091e406a034019e0c506082a4140091d0058028013a0990488238109e20e406a034418a0910427203501a00c5058028013a0910477203501a20c505e02c014009d04c824411c08ccc05802b014009c04c824411c08a0426282c014009104702174018a0b0050026c1300970488238109c80e106a034418a0910424001e20e106f033414009db5009002780bc02400f0027e83e81e80e106e0304179c20df060827e000e106f03701ae0a004cf141a80c105d82dc14009d04cdd004f0240082021f407203501980c806282f01700b2fd07d03d01e20e60628306000f9070835019e0c9050554027807c01e0048e81cc07803801200538a13a01f00f0076032015006b88100070030413c09c04c78839c1c80be05b82bc154091fd07083781ae0d004c8247f41e20e607083341777e41fc0ae03881bc0c9ac41fc0710378193880c10578246e902781200610208087c419a0b00578280132091cf06282ec1600af050027c132084022f203781a80cf065032018c0c505782441090007f83d81c20d606a02f8177c407f83f41e3a80cf05f02ec14009f04271018009f04c8246000f107703501a00c506082a41090007883901a80cf06283041520848003f41c20d4067832418a0a0f907883b81c80d00668304161fa0f907202bc15a0a9fd07c83841be0d4060ea033c17c0a004f8264109fa0f907883501a00cf06282c0109c407882bc15b0007883b81a80d006282c01520848003f41f40f40788398177c407c83c4180011ff07d03d81c80d406782fbb81c80be05b82c015e08e04278839019e0be05b82bc122084e2038413e099,0x16d7167315cc15831561151814b5146c13b8133b12d8126811f81195113f10cf10380fbb0f720ef50e9f0e480def0d990d6a0d130caf0c700c000baa0b530b140aca0a660a0f09ac0956090d08c108820852080607b0073306a90645061505bf0582051104a0043c03d90390034702f10281025101e00189014c00f6009300300000))) else (if page < 33 then (if page < 32 then (0x6ed07f03c01c0081020c001fa0f907883a4177bb41fc0f80700204083c508003f41e20e406a033c1920b08003f41e20e406a033c1920c50580213b583f81f0081020fc03801a80c805c028013209404473f07c03c0102061020ff03e01e00e407002040c80418003f41f20ef072033418a0c18003f41e20e40678334161cfc1fc0f80780204083c508003f41e20e1067033418300078839019e0cd06082b78104001f20f1072033418207f030017c0a804e020807eaa01b809204502080f807002f01680a404001f0088012000f907883901c20cf06683040830007f83e01e20ec072035019e0c8062830417c0848003fc1e20ec06803141610006102f013406001d008803bb583bc1c80c906081f00f1f20f007603a01920c102080c38a0af048813b5885f82f00fe078038010007903200f806fac4cba1c50bf03f81980c804202000e2064030815007c0379601bc0d603c01800b4049c80d4067832018e0c5058028012208e04272033c1960c105f02c015e08e0427203501a20cf06282441098e0b6054029e000f907803901c00c906082f81700af04e02441080410187c83c01d00d806081040619701c80c105802bc11c04101ee5c2fc02bc15604101ef883841980c80628304123c502700c6c008003e81c40c205e0268083e41e20e406403141820b005482441090007c03c41da0e907203501a00cf064031418208e0420107c41c80d406683141820b005702b413c0910420107141700b705802bc1520858003c41dc0e1066830415b0007883b819e0cd06082b6fd02a012007102080c7c41c80d4062830415e0a904882100830007f83f01f00e405f02e816c0b0057823b5887100fe07d03c819006002f016f6a07801c0047ac40f207103501a7589740aab1e01f00bc04001f0098046fd17443880f101600a2fc07101820280087102fc08003f81e40ba05bed61c40808384182020ed46af2e815571b17441820b105400b804b2803400dc060029008801fb515540d406603200880140060026af07c01c40d406903300a7b58710102071030eb12aa07102f203001780a40232c01d80c005a029008802f5887102f817803e81e40c2054,0x18b31867181d17d1176016e216a3163315e71584152014c9147d141913c2130e125a11e9114410ed108a10310fce0f9e0f110e500df90d6f0cff0ca90c7a0bbb0b650aff0ab30a5d0a3a09d60959089a07f607a0074906f206a60629059e052b04f904ba0495043e03f203b3035c031002de0285022e01bb0162012300bd00660000) else (0xd601c506002400a204f020554022805c014009b001840bc058028013404001dba0555003e5d0e2835416e0b0057813b1a871425c0c105b82c415006e02080f806c02f016803aaa047c08203001780b40520110024001dc0e607083781a00cf065032014004e880114060020008803800bab81f20f1066030417e081020c001f20f107203841bc0d406282801098d016c0ae04f027013005e02780e0040008e4067830416e0b005782135785c01f008003881b809e04d01780a7b51bb42020c103e01e00e40708003f81e40e807102f013c07c037014e870e283f41f20d406483040fe071037819b5785e02500fc07c02000f806a03200dc060029c6c5d10e20244082031c681c40560244056028e203e018009103c010005c0280084001fc0ec07103701b00bc05001f00c3f81c00df06a827b7601cf8812801800b405202000e80640238d03880c101700a38817809402000f207603880a404d550047c403880c4053c409d01fc0d602d00d7030e205e010007903901c40d4029013f0235781f40c205d02b6b10e205e01c007903b01572e071015c09102080c73c1920a604c825811c087ba011c04f027009a03b01000532e07102000f1068030015c0ac0540083fc1ce0e406d835019e0be05d82df4385801f00cc04001840bc0500100077c01980c8030814409ff80f906082f81780a00488104061ac038a0cc0640016000fd07a03c01c80dc06602f0159dac1f80f8028013408a04101f00f0060020008803b2e87141980c8032eb103f817c0a804fd6217e04001fc0f206e02a013c07c037d6265d0b8033019008003c81c40dc04f02280c2000ff07e83b81bc0be05df141e00e006603200e0060bc05c01d80bc04001f00e805001d9e0c506082c013a091044021b2e85801980c804001c40c205e02e0114041980c804801c40c20518003c41dc0e50680316e8027813805b00df1410204efd07c83841bc0d00504001fa0f107703901920c50608246000fd07883b81920c506082b7f41e20e106f033018a0c1048fe03e01e00e407002040c8041e7e0fe07e03e01020418003f01dc0e907083601a80d0067833019004e,0x1870181717d81774174f16f6164215cf154414ed14871409137c132612a6124011c31136109c105010040f930f160eda0ec20e510e120da10d890d590d0f0c8f0c430bea0b9e0b480ae20a6209f20972092908b9087a08090762072306e4066405ca0573051c04ad044a03bd0374032a02eb02c8027f020e01aa014700e400980000)) else (if page < 34 then (0x19741980c8062815408bc506f83581a80be05e02ec1658d01820bb057829011802cc103f810407f7e418207f02080ff579740afc55503501980c9ac40fe06f032013f901a80cf066832c17c0b704200db8a0fa07b039c1820bc05d82dc10803afd07083501a00c105e02778a0fa05f02ec16409f04eeb107801fc0fa07903b818409f8d01e20e4067830410803601750410007f03e81d00d605e01f00f38a0f9078038419c0cd0184001e40ec07403881b80d005001c00c25007903380dc06002901246006e029010007c032014008fc03301900ba054026010004c01d00c0041bc0d406782b814009f047021008203f8003c81c40a004f01c00c005e029011df80628304122084027010407babc38a0fe070033019009e02feaf0e283801980c804f01fc0be054e283f01e20e906f033c1980c8048821009dabc38a0fe066032015c071037eaf07f03f00f806f03200bf8a0e1067824409d7e815809c02080f7b81bc0dd06c83501a00cf047013b8a0ee06f03501a00cf066824409d0007e83c41dc0e406a033418a0b00488213e01e20ee07483901900be05802bc11c084bf45d12aa0440182084028012408202f00880138a0ff07e83801820be05d82781398d83880f107083041620a104f026005c011aa808002f012408203e01e00c004001f00c804400955023806402e015009c04c024011407802000f807403400f00365c0e283fc1fa0e006082f013c04101ff5638185c01c808003e81e40e205002280c005f55023c11002f012407c030010007c0320110024001e20e406a033c1920c5058023810804ef1067830417c0af05302138a0fa06082ec16e09a8003f41f20f107703401617e8ba20c103881040635f827412e05d01b809e03e01e00ec05e02a0148013901be0d4062830414009d04c8213b51cfc1e0070ee06283041760af05680ebb5197438a07f03d81980c8056ed60c906082e00fe07c03b80dee804b80dc04101f00c005e01b00b804802200e0025f02f01760b2056827411603afd07c83a81b00c506082e35887141fc0f007002000fe07901f00e006e03200b4001fa0db05e02ec14009de284001fa0e5070035017809c8003f41c20de06a033018a0c105e02771b17e438a0d706082f81760a601b5fa2e8830408202c01465c07b030412c03a01b50010004101f00f006002000cdf80608104058028,0x1add1a911a2d19d419a51966190d18ce185e17e0178a173316cd166715f6159f152214cb146713dd136012e3127d121711a4111910b3105a101d0fde0f6e0efd0e720de80d4e0cdd0c500ba90adb0a5b09c10927089c084607fc07a5075906b20642061005ba055404ee044703e4038e02e70290022c01ae013b00ef00a3003f0000) else (if page < 35 then (0x1c503f01380930007f83901a80cf06082ef8a0fc07c0380198090030013809203ebf055406082000fa079024811408203e018007c022004dd85f82aa03901a80c1030817809204101f00c003e0110027f83c41c80de06a033c19a0c806283041600840276ae0e283c4122061028013809203ed6065d0e282c01320910277903081780a004902080f80780300107023579740aa80f806a033418208404001840a8050024811406002000f80440097e0aa81100608140092041018007c022004aa81100280124060029010007c022004e281c409c049e046af0e285801fa0f9030814009c01fe283e41e00cf066813b8a0fd07c83781a80cf066813b761740aa811e072035018205e02080f803e00eba055507c03800f00608003f41f20e50708314183c80e106a033c19a0af042013ae8044018209904782100920410168047b51abcaa812e037019007c03001780b401c004c6c0b6057027808203fe2830416e0af054823a000f2068028812408a04101f00c0052020ba20ee062830415e04101ec001e40d006102f01600a004101f00c0041fa0e106a033c19a0c104cc001f20f006f83501820b802080c0041c08d5e5540a081780a804901f008003e01900700138a09f02746007002000c805001e007f107203781a80cf064031411c08402770335897402e012e08802000f2071028011408203e01800bc040011c104e826411e084ed60df06a030417007c03c4001840bc04902080f807803001000640235500e206e02680f806e02f01480800220048003fc1c80de06a033c17c0bbcf06282c0140091042c041f20c102080c0041f00f007783a41c80a8d5e16007f03e01e008003801840a80500268114041abcbf417007c02b015008003881b80a004d01873f35785f81fc0fc07c01e00dc064030815007d7007c03c01c00ac04001b80c005001800b0053c508003e41de0e40678334182041e6064031c12fe20e506783141820bf020f6039019e0cd06382ec1600ad04663409b04b82500b605702a00dc04501f00e006002f014f3f2e885041f00e407083341820a8040012408a04101c00c002200ef1072030417c0b70578238109f20f1072034019a0c1057dfa0540260082039c6c5d109b02d815003e01c00c805e016bc02000f206802a81140717401aa0cc064030412004100e00635707141980c8f107703a81d00e406803301600ace283e41d40e405f02e016e0b2057822bb583e81e20e606283040f2075e2835410bf80e006a03301820bc050027412808c,0x1c991c691c121b941ae01a1f197b190818af1833173116a4162415f41574152a14c6142c13e01389132612a6120c11c0117610ec109310090fb30f350e8e0e6b0e140d970cbc0c800c270b9d0b100aac0a630a1909d00929088f07f5075d06ec06bd066705f705430468040503af037002f00299022601f40184010600a0007d0000) else (0x76b2fc07141f20d406601840bc04e024d7e0a081780a004901f00c005202000f8044009f20f106783141820a902080c3b59c0838a05e02701273c1980c806283041700a904c8247811bb4ba05540e2817809c04901e00a4033daccb80f9062830409204101e80c2fc155018208003c817809204502080f807803000f804401c004e283500f2074030817809c04901d00d805801c00a4001fc0f207603a01ac0bc04901f00e2f810007e03e41e20ee07203801bc0d406783341900c505e02e014008404001f409c03cf107703ac1bc0dc067833411e08402776b0e2838419a05e0270127b587141e20e106681e409c049e2833809c049,0x7af072f0695063205e6057604e9047603a803030286016c00ef009600300000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2255 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10449 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000200000000101000000000000000000000000002400042000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10450 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10450 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10450 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10450 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10450 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10450 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10450 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10450 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10450 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10450 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10450 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10450 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10450 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10450 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10450 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10450 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10450 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10450 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10450 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10450 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10450 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10450 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10450 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10450 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10450 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10450 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10450 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10450 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10450 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10450 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10450 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10450 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10450 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10450 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10450 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 15, refAt (2240+i.val)<10450 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2255) : refAt i<10450 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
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
          · by_cases he7_8 : i<512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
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
      · by_cases he13_15 : i<960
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
      · by_cases he18_20 : i<1280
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
          · by_cases he25_26 : i<1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10450, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2255) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10450, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2255
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e300b7c157402df00db00b7c07dc02df094d00b7c3ad402df00e500b7c459c02df0bc700b7c460402df03f900b7c0fdc02df00ef00b7c03c402df03c900b7c225402df0c1700b7c218402df01d100b7c2c9c02df0b9f00b7c1c8c02df0fe500b7c05bc0c1705a90305c2fbc10e50357835880d5e0d5e035788bf80d5e21f20357880780d5e129a0357875a80d5e07f2035787dc80d5e2302035788b380d5e178e035788cc80d5e18320357834a80d5e0d220357837180d5e0aba0357834780d5e0d26035787bc80d5e225e035781fb80d5e01de0357807880d5e0792035781ef80d5e0c7a035781ab8182e1dae060b85508182e0b46060b860b8182e10c2060b85938182e0b52060b87f28182e17de087282d1c1a440b4706e302d1c06540b470ac702d1c1b9c0b4703b102d1c2fbc0b470f8f02d1c182c0b47028102d1c0d9c0f6503f1835880fc60d5e03f188bf80fc621f203f1880780fc61ef203f187dc80fc607f203f188c080fc622ce03f188cb80fc6178e03f188cc80fc6183203f1834a80fc60d2203f1821480fc60dc603f182ae80fc6225e03f1839380fc60d1e03f182c680fc601b603f180fb80fc6129a03f1875a80fc607ee03f1807880fc60ca203f181f88168e0c7a05a381ab8168e154205a387a38168e07de05a3832d8168e0b46085e81f8c194407e303f10312c1ac40c4b06af0312c45fc0c4b10f90312c3de40c4b0fb90312c403c0c4b03f90312c46040c4b11670312c465c0c4b0bc70312c46640c4b0c190312c1a540c4b06910312c10a40c4b06e30312c15740c4b112f0312c1c9c0c4b068f0312c16340c4b00db0312c07dc0c4b06930312c17f40c4b03ed0312c0fdc0c4b00f10312c0f240c4b07a30312c233c0c4b11390312c0fac0c4b11610312c21840c4b065b0312c2c9c0c4b03ef0312c16bc0c4b0f470312c0f7413b9058d860c816360d2a058d8348816360ace058d82b5816360ac6058d8372816360d46058d836f81636053e058d81b6816361ffa058d846a816361d6e07e68214c1c9c0853068f0214c1ac408530fb90214c1abc08530f790214c44bc085305fd0214c459c085311970214c2f1c08530c190214c0fe40853042902c6c15a40b1b056b02c6c158c0b1b0b6502c6c1a8c0b1b06df02c6c19440b1b091502c6c3ff40b1b07a302c6c233c0b1b08a702c6c18941d49042988cb810a6145e042985ae810a60d0e042988a1810a616ce04298393810a60d1e04298349810a607f204298357810a60d62042987dc810a62302042988b3810a6178e042988cc810a61ef204298897810a622fe0429887c810a607ee04298079810a601de04298078810a607920429860c810a60d2a04298348810a6201e04298484810a6164e042984eb810a61f3a042982148163616e6058d87e981636054e058d877081636065e058d83738163611aa058d8573816360f02058d875b816361ee2058d88538163603e2058d860b81a8a085311810214c1ac4085306af0214c45fc085310f90214c0fcc085303f70214c0fe4085300f30214c03bc085306530214c3de4085311430214c403c08530fb90214c145c085310b70214c1e740853042902c6c34b40b1b09b902c6c146c0b1b003d02c6c05940b1b085902c6c1cc40b1b096302c6c163412bd051b80988146e11c6051b84238146e0202051b84c68146e0a3606768484c465c12130a2f0484c2d74121306870484c450c12130b670484c1c9c121303f90484c1abc121306b10484c3ee4121311810484c459c12130bc70484c466412130f790484c44bc1213117f0484c43e4121303f70484c03cc121300f10484c3064121306950484c1a441213100f0484c19bc121302f10484c2404121311850484c0c8c121311230484c3f94121311150484c3c64121306e70484c0a9c12130b730484c145c121300150484c247c1213108b0484c2dac1213090907bdc238c1ef70baf07bdc455c1ef7039d07bdc382c16ed0909800a8242600fe090987bd8242600e609088845c42dc2117113705b743dee002a0f7b801e83dee03ca0f7b803f83dee167e0f7b842c83dee10b60f7b84a683dee212e0f7b80ca82ef20e4f03f90393c1abc0e4f06b10393c3ee40e4f11810393c459c0e4f11970393c2f1c0e4f11990393c3de40e4f112f0393c28bc0e4f117f0393c43e40e4f03f70393c03cc0e4f11430393c403c0e4f068b0393c2d9c0e4f0b5d0393c1a1c0e4f092f0393c1c9c1ef7066f07bdc0c8c1ef7112307bdc3f941ef70f1907bdc24c41ef702a707bdc159c1ef7051705b941c9e07f20727835781c9e0d62072787dc81c9e2302072788b381c9e232e072785e381c9e23320727849781c9e145e0727834581c9e16ba0727834381c9e2286072785b381c9e1ef20727889781c9e0bfa072788bf81c9e21f2072781f981c9e07ee0727807981c9e07920727880781c9e0e4e0f7b888183dee05e60f7b830f83dee1ef6108b83d18422e1d46108b866d8422e0d46108b82b58422e0a2e108b85b98422e2192108b88298433a0e4f06b10393c0fe40e4f06af0393c3ee40e4f11810393c459c0e4f11970393c2f1c0e4f11990393c24bc0e4f055d0393c28bc0e4f068b0393c2d740e4f06870393c450c0e4f0b670393c3de40e4f112f0393c45fc0e4f10f90393c0fdc0e4f00f30393c03c40e4f06530393c30640e4f06950393c1a440e4f100f0393c46740e4f108b0393c036c0e4f00e30393c03a40e4f01f70393c2cfc0e4f094d0393c30bc0e4f0eb50393c145c0e4f0b730393c3f4c0e4f10c90393c3b840e4f04b50393c1e040e4f0f710393c06540e4f019103934145e0aba0517806d8145e01c60517859f8145e185e0517806e8145e0016051788cd8145e01fa0517855e8145e0f3a051784718145e10b20517842d8145e0a360517828b81d02211706b10845c3ee4211706af0845c3de42117112f0845c17f4211703ed0845c0f24211703f90845c0f0c211705690845c15ac211711910845c2d94211706a30845c44e421170b270845c422c1371) (ReplayFast.packedGroup 4 0x7e306af01f8c1ac407e30fb901f8c403c07e30f7901f8c0fdc07e303f901f8c03c407e3117f01f8c43e407e3119701f8c05bc07e306b501f8c0d5c07e306a301f8c183c07e3068f01f8c1a4c07e3056101f8c459c07e30bc701f8c460407e300ef01f8c194c07e303c901f8c306407e3069501f8c036c07e3116f01f8c03b407e301cd01f8c07dc07e30bdd01f8c2ef407e303e101f8c064407e305af01f8c1b9c07e3065b01f8c0a6c07e301ad01f8c235407e30feb01f8c1ba407e30ea301f8c2c9c07e305f101f8c41dc07e3027b01f8c0b0c07e30c1501f8c26e407e30e7101f8c422407e3067501f8c0efc07e30ad9086d40d5e0ac2035782b580d5e0b720357806d80d5e21ca035780e680d5e17ba0bbc80b7c459c02df119700b7c2f1c02df118100b7c1ac402df06af00b7c45fc02df10f900b7c0fdc02df03f900b7c03c402df0c1900b7c1a5402df069100b7c3de402df100f00b7c3ee402df05fd00b7c44bc02df119900b7c1c9c02df068f00b7c1a4c02df042900b7c1b8c02df055d00b7c163402df00db00b7c039402df01f700b7c253402df03f100b7c1a8c02df035700b7c05bc0b4705a30305c2ef40c1710e50305c07440c1703e90305c196c0c1703eb04004168e0d2205a383718168e07ba05a382d18182e032a060b85638182e1d46060b87c78235202df06b100b7c1abc02df117f00b7c43e402df100f00b7c3de402df0fb900b7c306402df069500b7c1a4402df))
def a0 : List (Nat × Nat) := [(183,0xed61c507c817809c049), (427,0x70304001fc0fa07903401980c805e02080f8060020), (504,0x76b2fc87142000a803781a00cc05e028013809203c), (651,0xafc08002f012408a04101f00f0060029010007c022004), (653,0x55408802000c205e024811407c030010007c02200e), (710,0x1dacc6a5d108003e41e20cf062830408203d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69300f3c3744164d01bf8358806fe0ad201bf82b3806fe0a9e01bf82a6806fe078601bf82b0806fe079201bf8357806fe183201bf834a806fe0d2201bf87bc806fe201e01bf87dc806fe07f201bf81fb806fe03ce01bf80f6806fe1ab601bf81f8806fe210201bf8843806fe037e04298374810a616d6042985b2810a6188a04298178810a6221a042982f883dd207e3054f01f8c152c07e3017901f8c281407e301010433406fe0d6201bf82b1806fe0ad201bf82b3806fe0d5e01bf860c806fe0d2a01bf8348806fe210201bf8843806fe0d1e01bf8374806fe16d601bf85b2806fe188a01bf87a681b7a032b056100cac2184032b01f700cac07f4032b00db00cac153c11c9019183588064602de0191835a806460ac2019188b380646232e019185e3806460d5e019188bf8064621f2019187bc80646201e019187dc8064607f2019180c88065607ba019580d480656032a01bf806d806fe039a01bf80fb806fe11ca01bf832d806fe07de110480cac45fc032b019100cac0654037f06af00dfc1ac4037f0c1900dfc1a54037f116700dfc465c037f0bc700dfc3ee4037f100f00dfc3de4037f10f900dfc05bc037f06b500dfc167c037f01a900dfc1694037f03f100dfc36fc037f03e500dfc1584037f0a2f00dfc4604037f03f700dfc0fe4037f00f300dfc194c037f069100dfc450c037f054f00dfc159c037f056900dfc15ac037f056300dfc2394037f108100dfc421c037f0b6500dfc1a8c037f01c300dfc06fc0853068f0214c1b9c08530b670214c2d74085303910214c2cfc085306df0214c3f4c085306870214c211408530c2f0214c4274085302c10214c2dcc085310af0214c1e0c085503f182b080fc606ae03f1806d80fc60a9603f182a782a5206af00e501abc07341649019181f28064602de0191835a8064622ce019188cb80646178e0191851780646230201918358806460d5e019188bf8064621f2019181fb8064607f2019180798064601e2019187bc80646228601918807806461f72019181f88064616ce019185ae806460d0e01918214806460b46019182db80646035a019185de8064603220357821980d5e125e035780bc80d5e06ae04b58351812d6072204b58305812d616e604b587e9812d6054e04b58422812d20c170f790305c145c0c17060b0312c152c0c4b0c2f0312c32e40c4b006f059f412d60d6204b587dc812d6201e04b58357812d61ef204b588bf812d621f204b580bc812d607ee04b588a7812d60c4a04b588a1812d616ce04b588c0812d607f204b58079812d60ca604b5825a819d6147606758864819d60c160b728312c04f42295060b87bc8182e02f2060b88a78182e22d6060b828b8182e00d2060b82a5832e2086711970219c28bc08670b5d0219c1a1c0867016f0219c1ad4086711670219c2f1c086706af0219c1ac408670c190219c1a540867068f0219c1ba4086706e70219c0a6c086505a382b08168e090605a385de8168e0b6a05a384a68168e03fa08e48241c1584090705af0241c196c0907118b0241c07dc0907054f006d410ce1fa6043385b9810ce0d26043388a1810ce16ce04338358810ce0ac2043388c0810ce0d5e043388bf810ce21f2043381fb810ce07f204338079810ce01de04338329810ce0792043387bc810ce201e043387dc810ce20ee04338161810ce1de604338593810ce1f3a043382198120e02f2048388a78120e0a2e048388b48120e0a9604838034832e208670f9d0219c1e7408670f790219c120c086700db0219c42dc086700dd0219c038c08670b6b0219c35bc08670a2d02194120e1832048382b38120e0ac6048382418168e213a06de8214c0f94085306b10214c05bc085306b50214c1584085311670214c465c08530bc70214c4604085306af0214c45fc085310f90214c0fdc085303f90214c03c4085303c90214c3064085306950214c403c085303b50214c0a8c085305a30214c153c085305670214c15ac085310810214c1a8c0853068f0214c0e44085306930214c211408530b270214c2b9c085309dd0214c10a40c1701ad08c54168e0d5e05a388b38168e232e05a385e38168e054605a382fc8168e076a05a385178168e07e205a385ae8168e0d0e05a388a18168e16ce05a381f28168e0d6205a380b78168e0d6a05a382b08168e230205a388bf8168e21f205a381fb8168e07f205a380798168e01e205a381e48168e183205a3834a8168e1ef205a388078168e1f7205a3806d8168e01be05a380718168e01ce05a380e68168e03ee05a3859f8168e129a05a386178168e177a05a380c88168e0b5e05a3832d8168e035a05a382148168e210205a387e68168e0aa205a382a98168e21ca05a386ad8168e0d4605a385b58168e072205a384228168e232a05a385b98168e0f3a118e8214c0a8c085305f90214c1b9c085306e90214c1e3408530faf083340fc60d6203f180b780fc60d6a03f182b080fc622ce03f188cb80fc6178e03f188c080fc60d5e03f188bf80fc621f203f181fb80fc607f203f1807880fc6183203f1834a80fc60d2203f187bc80fc6201e03f187dc80fc60d1603f181f8810a6076a042982fc810a6054604298843810a60ace0429806d810a603ee042984a6810a6177a042980c8810a60b5e04298373810a60cb6042980d6810a60dd2042983c6810a61f5e106681f8c05bc07e306b501f8c459c07e3119701f8c2f1c07e306b101f8c1abc07e3117f01f8c43e407e303f701f8c0fe407e300f101f8c306407e3069501f8c1a4407e30f7901f8c403c07e30fb901f8c1b8c07e3017901f8c0d5c07e306a301f8c0e4407e303f701f8c1ac407e30fb901f8c403c07e306af01f8c3de407e3016f01f8c1ad407e30c1901f8c1a5407e3069101f8c1b8c07e3017901f8c45fc07e310f901f8c453c07e3068b01f8c1a3c07e3069301f8c0f9407e3116701f8c465c07e30bc701f8c460407e303f901f8c03c407e303c901f8c0fc4085305670214c4534085306e50214c1b9c08530fab0214c2b9c164d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x17980c8805e6032a017980d4805e607ee017981fc805e601e2017988cb805e60b6e017985de805e61d6a017980d5805e6035a017981f5805e60ac2017988b3805e6178e017988c0805e601de017981e4805e60786017982a5805e60ace017982b4805e60ad601798351805e60722017980bc806fe039a01bf80fe806fe038a01bf842f806fe07de01bf80ea806fe1b9e01bf84af806fe154201bf80f3806fe085201bf81da806fe1a8601bf865c806fe140a01bf8345806fe160601bf85b9806fe073201bf85b2806fe188a0de680bcc459c02f3119700bcc2f1c02f306af00bcc1ac402f3056b00bcc1a8c02f3039100bcc15a402f3056700bcc153c02f303c300bcc05bc02f306b500bcc45fc02f30fb900bcc403c02f30f7900bcc43e402f3019100bcc065402f301a900bcc0fdc02f303f900bcc03c402f305b700bcc2ef402f30eb500bcc06ac02f301ad00bcc0fac02f3056100bcc460402f300ef00bcc0f2402f301bf00bcc217c02f303ef00bcc075402f30dcf00bcc373402f3095f00bcc3adc02f30aa100bcc079c02f303b500bcc350c02f301790215c219c085703d10215c10a40857068b0215c24c408570b6b0215c3114085705fb0215c22f408570fab0309410a60d62042982b1810a6078604298357810a618320429834a810a60d1e04298374810a60d260429836f810a6161a10ee80f3c1abc03cf06b100f3c306403cf069500f3c1a4403cf108100f3c421c03cf068f00f3c2d9403cf) (ReplayFast.packedGroup 1 0x5e602de0179835a805e622fe01798358805e61f7201798807805e60d5e017987bc805e621f2))))
def a1 : List (Nat × Nat) := [(188,0xed61c502f013809203d), (200,0xed61c5037817809c049), (202,0x2000fe07903b01b80bc04902080f8060020), (427,0xa082000f207603380c0052026), (504,0x2f012804001e409204501e80e0060029), (577,0x4001fc0f207603781ac0bc04902080f8060020), (773,0x17e0afc0c104001e40bc049022810407c030014807c022004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d180b48074603ee01d1807f807461aa6086080dfc1abc037f016f00dfc459c037f069300dfc1a5c037f069b00dfc376c037f02a700dfc1c64037f0d8d00dfc0fdc037f03f900dfc03c4037f117f00dfc27b4037f06b100dfc43e4037f00f300dfc3064037f069500dfc1a44037f0f7900dfc450c037f100f00dfc3ee4037f06e300dfc247c037f0b6700dfc3e44037f0b7300dfc1e04037f051b00dfc01fc20e901b5834b806d60d3601b5838c806d602de01b586c6806d607ee01b581fc806d601e201b588bf806d613da01b588b3806d61bb601b581e4806d612da01b583b0806d6164e01b585cf806d61d4601b581b2806d6230201b5875b806d61b0e01b58350806d612e201b5856f806d6161a01b58358806d60d5e01b5887c806d607e601b58077806d61ef201b58807806d61f7201b58176806d605ce01b58171806d605d601b58897806d6072201b581ca806d6171a01b5836e806d60f7201b580da806fe073e01bf80df807460ac201d1883180746224e01d180f88074603f201d18424807460e6201d181db8074607aa01d188208074617f601d188c380746079e0c5c80dfc036c037f089500dfc03a4037f03ef00dfc2124037f03b705fd406ce0aae01b380d9806fe01b601bf80fb82182036b0c3300dac3824036b0ea300dac0c14036b0eb700dac0c8c036b113f00dac382c036b0ab700dac25e4036b062900dac19e4036b0ea500dac170c036b05cd00dac1744036b063500dac1ebc036b07bd00dac17bc10590179875b805e606460179814d805e6185a0179888a805e6120a01798582805e605ba10be8039c05bc00e7068f0039c1a4c00e706970039c1a6c00e70d8d0039c459c00e70ddb0039c25b400e709710039c1c6400e707610039c2e7c00e70d870039c2c3400e711810039c45fc00e706af0039c1ac400e70c190039c1a5400e70f790039c403c00e70fb90039c18ec00e706bf0039c05e400e7007300dac0b74036b02ed00dac0bac036b039500dac418c036b06dd00dac0744036b01b500dfc1b9c037f0d1300dfc370c037f0eef00dfc0edc1c4101b588bf806d603a201b581e4806d602de01b584b6806d60ec201b58593806d6230201b588b3806d60d2e01b5834d806d61bb601b58191806d61b1a01b5838c806d6173e01b5856f806d60d6201b58357806d621f201b581fc806d607ee01b58077806d601e201b5860c806d60d2a01b58348806d61ef201b58807806d61f7201b584f6806d61a9201b5844a806d603de01b580fc806d60a8e01b582ae806d60abe01b58662806d61a1a01b58098806d6210e01b585b9806d61ed60b6a8039c1a3c00e706930039c05bc00e7096d0039c1d8400e70b9f0039c361c00e706970039c1a6c00e70d8d0039c18ec00e706bf0039c0f7400e711810039c459c00e70ddb0039c3adc00e707190039c2b7c00e70b0d0039c0f2400e70b270039c1ac400e706af0039c45fc00e710f90039c0fdc00e703f90039c03cc00e700f10039c306400e706950039c1a4400e70f790039c450c00e7100f0039c3ee400e70fab0039c3c7400e701910039c1b9c00e709ed0039c01cc036b03ef00dac16cc036b01d700dac16ac036b109b00dac1b7c036b060500dac06fc036b00db00dac07dc036b086100dac0fac036b01b500eac43bc0dd101bf82a3806fe0aba01bf848f806fe0dc601bf8438806fe16ce01bf87c8806fe010e01bf83c08455200e708950039c217c00e7055d0039c07c400e7091f0039c1b8c00e7007300dfc2d9c037f0f9100dfc1e041091019181918064605360191861680646222a01918482806461f660ed480bcc05bc02f3068f00bcc1a4c02f3069700bcc1a6c02f30d8d00bcc459c02f30ddb00bcc1c6402f3096d00bcc1d8402f30b9f00bcc2c3402f3118100bcc1ac402f306af00bcc45fc02f310f900bcc0fdc02f303f900bcc03c402f30c1900bcc1a5402f30f7900bcc403c02f30fb900bcc158402f300db00bcc07dc02f3017900c8c217c0323065b00c8c27b4032301ad00c8c1b9c032306e900c8c0a6c032302c306e1405e602de017984b6805e60ec2017985cf805e61b0e0179834b805e60d36017986c6805e60c760179835f805e607ba01798358805e60d5e017988bf805e621f2017981fb805e607f201798078805e61ef201798807805e61f72017982d7805e62136017980d58065202df06b100b7c1abc02df117f00b7c43e402df116700b7c0fe402df03f700b7c03bc02df00f100b7c306402df069500b7c3de402df100f00b7c3ee402df119700b7c2f1c02df016f00bcc1ad402f3056100bcc064402f3019500bcc16dc02f303eb00bcc06b402f301a900bcc06ac02f30eb500bcc2ef402f3017900dfc2254037f03ef00dfc0744037f01d500dfc075c037f06a300dfc257c037f060f00dfc0e44037f0dcf00dfc2a84037f01bf00f3c1a3c03cf06e900f3c1a4c03cf06df00f3c2c3421dd01bf8358806fe1f7201bf8807806fe0d5e01bf87bc806fe22fe01bf887c806fe02de01bf835a806fe032201bf80ca806fe0b6e01bf875a806fe232e01bf81fb806fe07f201bf8078806fe035201bf88b3806fe178e01bf85de806fe0ac201bf80bc806fe112a01bf80e8806fe0d4601bf81c8806fe0c1e01bf81f7806fe1b9e01bf8550806fe1b9a01bf82d5806fe0b6601bf806d806fe01ce01bf88c0806fe037e01e788408079e125e01e784388079e0bf201e781518079e1e3a01e781ad8079e076201e782e282042037f119700dfc28bc037f068b00dfc2d74037f068700dfc450c037f0b6700dfc1abc037f117f00dfc05bc037f06b500dfc1ac4037f0fb900dfc403c037f0f7900dfc43e4037f019100dfc0654037f01a900dfc0fdc037f03f900dfc03c4037f05b700dfc2ef4037f056100dfc05e4037f089500dfc0744037f06a300dfc183c037f03ef00dfc459c037f0bc700dfc0e44037f0dcd00dfc373c037f118100dfc03cc037f03b500dfc350c037f060b00dfc2dac037f0b7300dfc0a9c037f032f00dfc09b41ed5) (ReplayFast.packedGroup 3 0xb00dac21b4036b006f00dac0214036b085900dac359c10b5007380b7801ce0d1e00738349801ce0d2e0073834d801ce1b1a0073827d801ce12da007383b0801ce173e007388c0801ce22ce007386ed801ce1d6e007381e4801ce164e00738191801ce0e32007386c3801ce15be00738586801ce0d6200738357801ce22fe0073887c801ce07ee007381fc801ce01e20073860c801ce0d2a007387bc801ce201e007387dc801ce00e601b58367806d61d4601b581b2806d602f201b58373806d613da01b580d9806d60dd201b580da806fe1f5601bf878e806fe0fa201bf83f2806fe05d201bf81ef806fe0f7201bf8778806fe0dba01bf80df807460aba01d1802b8074601b601d1844a80746157a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1bf83b0806fe15be01bf8357806fe22fe01bf887c806fe1ef201bf8807806fe1f7201bf81ca806fe20c601bf836e806fe032a01bf80d684632036b0eb700dac0c8c036b0c1900dac1a54036b069100dac3de4036b0fab00dac3c74036b07d100dac1f94036b06e500dac247c036b02a700dac0f7c036b0b6700dac3e44036b0b7300dac1e04036b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1bf82b1806fe0ad601bf82b4806fe0ace01bf82a7806fe0a9a01bf80b7806fe22ce01bf8347806fe0d2601bf834b806fe0d3601bf86ed806fe12da01bf84b8806fe0e32) (ReplayFast.packedGroup 0 0x1bf8358806fe00e6))))))
def a2 : List (Nat × Nat) := [(57,0xbf21c502f013809203c), (183,0x76b0e2817809c049), (188,0x1e20ec072033c19a0c806082bc108041), (200,0x8003c41c80d406783341900c506082bc108041), (217,0x2000fe06e033817808203e01e00dc060020), (218,0x3b51abc2000f107603901a80cf066831418209e04201b80bc04902080f807003001780b0048004), (223,0x17e438a101037017809c049)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x191885b80646032201d185b58074605b601d1816b80746058601d187bb831f2036b069300dac159c036b056300dac43ec1251019188818064607f2019182e2806460b92019182e3806461202019187e980646032201b581fb806d601e601b588a1806d600e601b58345806d616ce01b580b7806d6129201b587c8806d616e601b583ce806d60d5e01b5814d806d612ee01b585ae806d60d0e01b586c6806d612da01b584b8806d6230201b58358806d622fe01b5887c806d601de01b58329806d61ef201b58807806d61f7201b5885b806d60a2e01b588c7806d616d601b58840806d6125e01b582fd806d60f0601b588cc806d61f5e01b585b2806d6099e01b586b8806d6007a0bae80c8c01cc0323068b00c8c2dcc032306b100c8c1abc0323117f00c8c43e4032303c900c8c3de40323100f00c8c3ee4032302ed00c8c0b9c032302e300c8c44bc0323039100c8c0e5403230ff300c8c44040323117b00c8c2dac03230b53089b405e623020179875b805e60ca6017981e4805e60d6201798357805e607f2017980da805e60d3601798595805e612660179834b805e60eba01798349805e6124a01798616805e60322017980bc8074605ba01d181848074606ca01d1885580746156e01d1832483a8a036b118100dac3adc036b114300dac01cc036b068b00dac2d9c036b016f00dac25b4036b076100dac1ac4036b06af00dac45fc036b10f900dac0fdc036b03f900dac03cc036b0f7900dac403c036b0fb900dac25dc036b0f9100dac2d74036b068700dac06d403a302dd00e8c0b6403a301d100eac2dcc03ab079d00eac075403cf069300f3c249403cf10e700f3c30b403cf02c100f3c155c03cf0fbf00f3c24a403cf00db00f3c038c1af501d588c0807561d6e01d580398075602de01d584b6807560ec201d581e4807560d6201d5835780756164e01d5856f80756064601d5878c807561f5601d580df807560ace093080e8c1abc03a306b100e8c0b6403a302dd00e8c0b6c03a3118100e8c0f2403a303f900e8c3f4c03a3032f00e8c313c03a3092500e8c1f4403a3069300e8c0c3c164d01b58039806d60d1601b580b7806d612ee01b585ae806d60d0e01b587c8806d60e3201b588c0806d61d6e01b584b6806d60ec201b581e4806d60d6201b58357806d607f201b580da8074603aa01d180e88079e16e601e787e98079e054e01e781978079e124a01e783498079e164e01e7856f8079e22e201e7878c8079e16d601e780df8079e232601e781768079e1ed2092e80eac306403ab056300eac365403ab06df00eac3bb4124901d181fb8074607f201d1807980746228601d18039807460d1601d185b38074602de01d187c8807460f3a01d184bb8074616ba01d1834380746230201d1875b8074612da01d18358807460d5e01d188bf8074621f201d188b38074601de01d1832980746183201d1834a807461ef201d18807807461f7201d1828b80746231e01d18497807461b7e01d188cc807461dee01d1825c8074605e201d18191807461d9e01d180ea81982036b007300dac1a2c036b016f00dac25dc036b0b5d00dac1a1c036b118100dac3adc036b114300dac2d9c036b06b100dac1abc036b117f00dac43e4036b03f700dac0fe4036b00f300dac3064036b069500dac3de4036b100f00dac3ee4036b01b500e8c074403cf02a700f3c36fc03cf051705b940746230201d1875b80746036a01d18039807460d1601d180b78074612ee01d185ae807460d0e01d187c8807460e3201d188a18074616ce01d184b6807460ec201d181fb8074607f201d180798074601de01d181e4807460d5e01d18358807461ef201d18807807461f7201d1877780746124a01d1834980746164e01d1856f80746064601d1878c80746037e01d1817680746072a01d1836e8074603a201e784978079e186601e785b9807560262116c80e8c01cc03a3068b00e8c05bc03a3097700e8c2d7403a3068700e8c3e4403a3071900e8c450c03a30b6700e8c25b403a3076100e8c1ac403a306af00e8c45fc03a310f900e8c0fdc03a303f900e8c03cc03a30f7900e8c403c03a30fb900e8c464c03a3051700e8c2dac03a30dc705b9406fe230201bf875b806fe228601bf8039806fe0d1601bf85b3806fe0d6201bf8357806fe22fe01bf887c806fe07ee01bf81fc806fe01e601bf81e4806fe1ef201bf8807806fe1f7201bf878e806fe1daa01bf83e8806fe125e01bf87d9806fe0a2e01bf861882dca036b077f00dac01cc036b068b00dac05bc036b097700dac2d74036b068700dac25b4036b097100dac1c64036b114300dac2d9c036b076100dac4604036b06b100dac1abc036b117f00dac43e4036b116700dac0fdc036b03f900dac03cc036b03c900dac403c036b0fb900dac159c036b056b00dac4354036b108100dac24c4036b0b7300dac0a7c036b0c5900dac182c036b092500dac418c036b069300dac3eac164d007380b7801ce12da007383b0801ce2302007388b3801ce0d5e00738358801ce18320073834a801ce0d1e00738349801ce0d2e00738586801ce173e0073834d801ce1bb600738039806d60ac601b5836f806d6036a01bf8373806fe053601bf816083bba036b06af00dac1ac4036b0c1900dac1a3c036b007300dac158c036b06df00dac15ac036b056900dac159c036b054d00dac152c036b054500dac1a4c036b016f00dac25b4036b076100dac2e7c036b0d8700dac1a84036b0e9900dac4604036b116700dac1a5c036b069b00dac376c036b0eb700dac3634036b071900dac2b7c036b0b0d00dac0f24036b0b2700dac45fc036b10f900dac0fdc036b03f900dac03cc036b00f100dac1a54036b069100dac3de4036b114300dac3ee4036b09ed00dac06fc036b0fab00dac3c74036b01b500e8c1b9403a3091f00e8c0c3403a3036500e8c0c3c03a3036b00e8c2d9c03a30f9100e8c3a8c03a30b7700e8c1e0403a30d4300e8c003403a30d5100e8c2d1403a306b700e8c1ba403a303a500e8c0afc1329) (ReplayFast.packedGroup 3 0x68b00bcc2d9c02f3016f00bcc460402f306b100bcc1abc02f3117f00bcc43e402f3116700bcc0fdc02f303f900bcc03cc02f300f100bcc194c02f30fb900bcc05e403230ddb00c8c37740323109f00c8c3e840323069b00c8c2cac0323094900c8c24cc03230e8100c8c1a8403230b5d00c8c1a5c0323068700c8c1a4c03230c2f00c8c249403230fd300c8c456403230b7300c8c45dc1239017988a1805e600e601798345805e616ce017980b7805e612da017983b0805e60d6201798357805e622fe0179887c805e607ee017981fc805e601e6017987bc805e6201e017987dc805e602f2019184a4806460b96019182e380646161a019187c8806460d2601918492806461fa6019185b980646036a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x165831e8059605e60165817a80596173e0165838c805961bb6016587c8805960d26016584c880596223e01658492805961d3201658689805961fa6016581b880596053601658582805961752016587de8059616e6016584688059611aa016581e6805960dba016581c88059622de016588b5805960d6e016580b28331202f3114300bcc01cc02f3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16583b080596230201658358805960d5e016588bf8059621f2016588b38059607ee016581fc8059601e6016587bc80596201e016587dc8059602f20165858b805960c7e) (ReplayFast.packedGroup 0 0x16588a18059600e6016583458059616ce016580b78059612da))))))
def a3 : List (Nat × Nat) := [(57,0x5f90e2817809c049), (178,0x1c502f013809202e), (218,0x19701820af052023008203d), (223,0xafc1c508003e01e20e406a034016008402f013809203c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f900c8c03cc032300f100c8c0f240323100f00c8c3ee4032306b100c8c1abc0323069700c8c2c9c03230b9f00c8c1a6c03230eb700c8c25dc03230f9100c8c2d74032301d100c8c1a1c0323019105b9405e600e601798345805e602de017988c0805e60d6201798357805e622fe0179887c805e60ca6017987bc805e6201e017987dc805e607f2017981fb805e602f201bf85b9806fe219201bf8197806fe21aa01bf80df80ac60e3202b1882880ac6162e02b1859580ac6126602b1875980ac61d6e02b180c880ac60d0e02b185ae80ac60a5e02b186f080ac622e602b1807f80ac601fa02b1855e80ac6125e02b1861980ac605da0f1e80dfc4604037f007300dfc1a2c037f017900dfc2dcc037f0c3100dfc0fe4037f06af00dfc1ac4037f10d500dfc0cbc037f02a700dfc4324037f016500dfc450c037f0b6700dfc05bc037f096d00dfc45fc037f10f900dfc0fcc037f03f700dfc03cc037f00ef00dfc03c4037f065300dfc0f24037f0f7900dfc403c037f0fb900dfc2644037f01e500dfc1b74037f0b5d00dfc1a1c037f019100dfc24cc037f0d8d00dfc3e44037f09ed00dfc1e04037f01d500dfc24a4037f01bf0158c3adc056306130158c1854056310530158c0c5c056301e70158c155c05630d630158c038c01b501e784938079e0be201e7815f8079e0bc201e786db8079e0cf201e788908079e0ba202b080dfc3ee4037f100f00dfc0fdc037f03f900dfc03c4037f00ef00dfc03cc037f117f00dfc1ac4037f06af00dfc43e4037f016f00dfc0594037f007300dfc1a2c037f0f9100dfc450c037f0b6700dfc1e04037f01d500dfc24a4037f096d00dfc4604037f03f300dfc3de4037f063900dfc2354037f112f00dfc0e44037f01bf00f3c216403cf085b00f3c358c03cf03a900f3c0e9403cf092700f3c421403cf0f7f00f3c18640e1501d586c68075612da01d584b880756176a01d580f882b0a037f00e300dfc07ac037f0b7b0893406462302019186188064607f2019183578064600e6019183588064621aa0191819780646054e019181e48064607ee019183378064605e20191875b806461e32019180df8064605da0191862f806461f960191818580c6a02f3016500bcc450c02f3007300bcc1a2c02f30b6700bcc05bc02f306b100bcc1abc02f3117f00bcc43e402f303f700bcc0fe402f300f300bcc03c402f303c900bcc3de402f3100f00bcc3ee402f3001500bcc05e40323019100eac318403ab107900eac184c03ab01d500f3c079403cf0b5d00f3c1a1c03cf0c2f00f3c140403cf057700f3c2cfc03cf0eb300f3c020c03cf01eb00f3c27b403cf084900f3c21fc03cf085f00f3c218403cf05b300f3c16a41f1501e582cb807961d66099280eac05bc03ab0c6100eac2ff403ab114300eac01cc03ab068b00eac2d9c03ab016500eac005403ab03a100eac0eec03ab118100eac1ac403ab06af00eac45fc03ab10f900eac0fe403ab03f700eac03bc03ab0f7900eac403c03ab0fb900eac3a0403ab105100eac30bc03ab0eb300eac1a1c03ab0b5d00eac14bc03ab0e7d00eac020c03ab01f100eac059c03ab085900eac216c03ab03a900eac075403cb065b00f2c0fbc03cb058f00f2c2da403cb06c900f2c258c03cb08d306f040756074a01d581d480756228601d585b3807560d5e01d58358807561ef201d58807807561f7201d581fc8075607d601d582c480756168201d5801b80756202201d5884280756166e01d583c4837ea0323118100c8c05e403230eb700c8c450c0323007300c8c1a2c03230b6700c8c05940323001500c8c05bc032306b100c8c1abc0323117f00c8c43e4032303f700c8c0fe4032300f300c8c03c40323065300c8c403c03230fb900c8c074403230b2b00c8c24cc0323019100eac414403ab117700eac457c03ab0eb300eac020c03ab01eb00eac075403cb09f500f2c212403cb087f00f2c217c03cb086100f2c16cc03cb05a904a1407561d6e01d581ca807561f5a01d5878e80756126201d58839824ba0323065300c8c0fdc032306af00c8c1ac403230fb900c8c403c032303f900c8c03c4032300f300c8c45fc0323016f00c8c01cc0323114300c8c1a2c03230b6700c8c05940323118100c8c05e403230eb700c8c07440323093300c8c2cac0323001500c8c25b4032310f900c8c3de40323019100eac27b403ab0eb300eac253403ab01eb00eac079403ab10af00eac146c03ab0b6b00eac1b7403ab039507544064607f2019180bc806462302019181fb806460d5e01918358806461f72019188078064601e2019180798064622fe019180b78064600e6019188a1806460d16019185b38064602ca0191875b8064603a201918595806460eba01918329806461266019188248064616ba0191834380646002a019184b68064621f2019187bc80646007a019180c8807560a3601d5878c807560dba01d581ca807561f5a01d580df807560ace093080e8c1a2c03a3104900e8c2d7403a3068700e8c005403a3096d00e8c43e403a30f7900e8c1c6403a30d8d00e8c264403a309ed00e8c3a6403a3003d00e8c146c03a3116b00e8c1b7403a303cd00e8c0e5403a3019100e8c1f4403a307cf00e8c074403ab108100eac24c403ab051700eac182c03ab036d00eac0d9c03ab056b00eac3b5c0d6d01d187bc80746007a01d1800a807460ace01d188aa80746175e01d1885b80746010601d185b2807461ade0b6a80c8c3de4032302a300c8c0a7c0323092f00c8c24c40323055d07f0405e6228601798039805e60d16017985b3805e602ca0179800a805e602de017984b6805e60d6201798357805e622fe0179887c805e607ee017981fc805e601e601798078805e61ef201798807805e61f720179858b805e60c7e0179831e805e60e32017986c6805e61f22017984f6805e6007a0179828d805e622d60179836e805e6079a01798399805e605460179814f805e6125e01798498805e60aba0fe0801ec0054007b003d00bcc01fc02f3085900bcc359c10b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1bf80e8806fe16e601bf8153806fe226201bf880c806fe04da01bf85b2806fe16d601bf839f806fe228a108280c8c05940323114300c8c01cc0323068b00c8c2d9c0323016f00c8c1ac4032306af00c8c45fc032310f900c8c459c032303f700c8c0fe4032300f300c8c03c40323100f00c8c3ee403230ddb00c8c37740323109f00c8c3e8403230b1700c8c2cac03230e8100c8c2d740323093d00c8c1a1c03230aa300c8c30bc0323078100c8c457c0323008300c8c07ac0323084900c8c21fc0323085f00c8c2184032305b300c8c16a41b21017980c8805e60d26017880c8c05940323114300c8c01cc0323068b00c8c2d9c0323016f00c8c25b40323076100c8c46040323117f00c8c0fdc0323) (ReplayFast.packedGroup 2 0x1ce230200738358801ce0d5e007388bf801ce21f2007381fb801ce07f200738079801ce01de00738078801ce1ef2007388a1801ce201e007387dc801ce02de007384b6801ce00e6016583458059616ce016580b2805e60322017980bc806fe0b7e01bf84a4806fe0b8a01bf817a806fe1f2201bf875b806fe0f02))))
def a4 : List (Nat × Nat) := [(30,0x2aa04440dc05e02080f806002f010007c022004), (57,0xe2817809c049), (234,0x1da8d5e55404001fc0dc06402f015007c03b01800bc01c004), (242,0x1da8dda023), (243,0x31a07141ac0c80638304176036)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9330098c2cac02630b170098c06fc026303d70098c4604026306b10098c1abc026310f90098c459c026300f30098c3de40263100f0098c3ee402630bc70098c3774026311630098c1b74026306b50098c4324026303210098c4564026305610098c2dcc026309250098c002c02630a3d0098c183c026310ed0098c4524026303930098c241c02630b650098c2dac026303d10098c1cfc02630ad70098c037c01b5000b82b08002e0d16000b87bc8002e0ad6000b88bc8002e01b6000b80718002e01d2000b87cd8002e1cfa000b86178002e16ba06868004c06fc001300730004c4604001306b10004c1abc0013117f0004c43e4001311670004c0fdc001303f90004c03cc001300ef0004c3064001306950004c1a4400130f790004c450c0013100f0004c3ee4001307190004c2644001301d10004c19bc001302f10004c002c00130bc70004c376c001311630004c26bc001309ad0004c1ad400130b670004c333c001306dd0004c15840013068b0004c4324001311590004c1b9c001303ff0004c0024026303930098c28f40263056b0098c036c026300dd0098c0734026310bd0098c03ec026300fd0583400262286000980058002600e6000988bf8002607f2000981fb8002601de000988b380026178e000984d78002623020009838c80026135a0009836e800262192000981ff8002603a200098190800260d5e000983588002618320009834a800260d22000983468002608be000985ab8002622c6000986ed800260d6a000982b08002605e2000984c88002621f2000981e4800261ef200098807800261f7200098754800261aee00098521800260eaa000987248002600120131839f804c611620131806f8036a001701d10005c19bc001700730005c46040017117f0005c0fe4001703f70005c03bc001706b10005c1abc0017000b0098c2974026309af0098c0e540263096d0098c3f7c02631183035a4002e07f2000b80e88002e0cde000b80df8002e2302000b81e48002e07ee000b81788002e00e6000b81eb8002e227e000b81cf8002e1d6e000b81918002e2186000b83588002e0d5e000b88bf8002e21f2000b80778002e1832000b834a8002e0d22000b83468002e1ef2000b88a18002e201e000b87dc8002e16ce000b85228002e0d16000b83478002e00160131878c804c60262022d8135808b60aba022d806d808b60ace022d82b4808b60ac6022d8372808b61482022d836f808b61f56022d8116809c606de02718671809c6149e0271888e809c6227602718176809c6072a027182e7809c61d46027186d1838fa04d70b670135c43e404d70c190135c1a5404d706910135c3de404d706e30135c421c04d70f1f0135c159c04d703950135c036c04d705610135c1ad404d704770135c25b41359013180e8804c60cde013188c0804c61d6e01318357804c60646013181fb804c60d62013187dc804c6201e013188bf804c621f2013181fc804c6037e013181e4804c605e201318039804c607ae0131889f804c6073e013188a1804c616ce0131860c804c60d2a01318348804c60d1a01318861804c6148a01318005804c61e3201318616804c60d1601318373804c60e32013184c8804c622ce013187bc804c601ba01318074804c6039a013185ef804c616ae01318098809ae0dc6026b8843809ae1e3e026b85d7809ae0722026b81ca809ae0eaa026b889d809ae0ea6026b82af809ae0012026b85cd809ae14ce026b8331809ae08f2026b807d809ae01fa0b068098c037402630b670098c3de4026303b50098c157402630bd90098c4464026301310135c03f404d7114f023b4002e1832000b834a8002e0d22000b87bc8002e0546000b814f8002e0dc6000b83728002e17de000b82ae8002e0016026b82b3809ae01b6026b806e809ae01ca026b85ec809ae01fa086c80e8c06fc03a3007300e8c0f5c03a3118100e8c1ac403a306af00e8c45fc03a310f900e8c459c03a303f700e8c0fe403a300f300e8c03bc03a3065300e8c0f2403a30c1900e8c1a5403a3069100e8c1a3403a30f7900e8c450c03a3100f00e8c3ee403a310d100e8c432403a301d10135c0e5404d7032b0135c1dd404d706130135c18fc04d708d50135c404c04d70c930135c0a8c04d7029f0135c0f9404d7026b0138c11a404e3045d0138c107404e30b570138c291404e304630138c119404e306870138c157404e305670138c30bc04e300db0138c25f404e300e9054b409ae00e6026b88bf809ae07f2026b81fb809ae01de026b81e4809ae2286026b8868809ae2302026b8329809ae22ce026b80e8809ae0656026b8357809ae072a026b80df809ae07ae026b83ba809ae0c26026b8809809ae07ca026b846a809ae053e026b8151809ae0c7e026b8649809ae2192026b8358809ae21f2026b8079809ae1ef2026b8807809ae135e026b84ec809ae145e026b8593809ae0d26026b8347809ae124a026b8345809ae125e026b8498809ae16e6026b85ae809ae0aba026b87f0809ae002a026b8343809ae1606026b8617809ae01c60b3080e8c2f1c03a309af0239406fe00e601bf81eb806fe230201bf88bf806fe22ce01bf81fc806fe07ee01bf8077806fe0ca601bf81e4806fe228601bf8358806fe0d5e01bf82df806fe0b8201bf84a4806fe220601bf817a806fe120201bf8868806fe219201bf80c8806fe178e01bf84d7811ca03230eb700c8c0e540323032b00c8c05bc0323081700c8c0a6c03230c9300c8c1f3c0323017900c8c09c40323019100dfc0c44037f064300dfc3a8c037f0acb00dfc0d8c037f062308004064606560191875b80646063a01918326806461d460191876b806460e1a019186a2806460c5e019183fb8208a02f3082500bcc05e40323031d00c8c19340323062f0386405e6062201798321841c202df032b00b7c0e5402df0eb700b7c0c5c02df031900b7c05bc02f302e900bcc1f4402f307cf00bcc193402f306430751405be0faa016f88628209202cb026b00b2c09c402cb0b6500b2c2b5c16d5) (ReplayFast.packedGroup 3 0xda8005c3de4001706b50005c15840017000b007fc2c0c01ff06a3007fc0e441fd500fb81cf803ee0d1600fb87bc803ee01ba00fb806f803ee01c600fb8074803ee039a00fb87cd803ee1cfa00fb85ae803ee0d0e00fb8617803ee22d600fb807d803fe02ca00ff836e803fe12da00ff835a803fe0ac200fe80b2c1a2c02cb039500b2c059403a30fab00e8c3d5c03a3093100e8c2ebc16c900ff807e803fe01f600ff807f807460d1601d187bc80746229e01d1843380746210201d183cf8074622ae0b6a8098c01cc0263117f0098c0fe4026303f70098c03bc026311430098c00240263069b0098c1a5c026306930098c1a3c0263068b0098c2d9c02630aad0098c26440263015b0098c194c0263))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb875b8002e0646000b88618002e16e6000b88bf8002e07ee000b80778002e2286000b85b38002e155a000b80ad8002e0d62000b83578002e21f2000b80798002e1832000b834a8002e0d22000b87bc8002e201e000b87dc8002e01f6000b8005803fe12da00ff836e803fe072a00ff87d5803fe1e3a00ff8754803fe126200ff8889803fe0ace) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb80df8002e2302000b81fc8002e162e000b81e48002e1656000b80398002e07ae000b80988002e227e000b86168002e124a000b83478002e0d16000b83298002e1266) (ReplayFast.packedGroup 0 0xb80048002e0d36000b834b8002e0d26))))))
def a5 : List (Nat × Nat) := [(4,0x357871409c049), (5,0xe283e009c049), (152,0xe283c009c049), (183,0x1e20e407083781a80cf060823809c041), (188,0x2000ee07683a41c20de068033c1980c8050023c11404e), (200,0x3c41c80e106f035019e0cc064030413c090045021809c041), (223,0xe2821409c049)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11980fb80466129a0119875a80466024a011985b2804660d1601198347804660d260119834b804660d36011981fc8046607ee011981fd804660232011b82c08046e0afe011b82c18046e026e011b84308046e0236013584b4804d6147e013585c0804d6073e01358388804d61ae60135813683dba023b10f9008ec07dc023b094d008ec3ad4023b0b65008ec1a2c023b068f008ec1a4c023b0697008ec1a6c023b0691008ec1a34023b03f9008ec0fdc023b03ad008ec450c023b03fb008ec0464023b09b5008ec1604023b0135008ec04dc023b0683008ec2184023b0b71008ec28fc023b05af008ec0f94023b0199008ec2e04023b05fb008ec2624023b06e7008ec44e4023b029b008ec0b1c1a65011980fb80466129a0119875a80466024a011981e48046616ca01198345804660d1e01198349804660d2e0119834d804660eaa011984898046616d2011985e3804660e2a011983518046610be01198430804660232011d808e808ae0c1e022b81c8808ae07de022b81f5808ae0a2a022b82d3808ae0cce022b83fc808ae0e46022b8550808ae0e06022b82f6808ae03ae022b884c808ae0836022b887781ba2035701f700d5c05a40357020d00d5c23f40357110b00d5c43e4035703f700d5c3de4035703e700d5c06ac045711430115c055c0457018b0115c40c4045708d90115c235c04570abf0115c217c0457065f0115c16040457022d0115c162c04570b650115c257c0457068b0115c2c9c045706930347406ae03ee01ab80d2806ae02d201ab8074806ae01c201ab8106806ae07b201ab847e806ae221601ab887c806ae07e601ab81fb806ae1ef201ab8869806ae157e01ab8113806ae045601ab85b2806ae0ad201ab8448806ae126a01ab8116806ae1f7201ab8004806ae0d7601ab8491806ae0d2601ab8362806ae1f3a01ab80d5808c60cbe0231843b808c6202a023187e9808c6219a02318492808c610be02318430808c6158202318574808c60b020231800e808c6216a023188088257a0357016900d5c22440357110b00d5c0fdc03570abf00d5c08b40357000900d5c248c035706c500d5c1d840357096d00d5c07dc035703f300d5c0fe4035703d500d5c051c0357014d00d5c257c035706a300d5c08c40357087b00d5c405403570fd300d5c43340357085f00d5c2184035703ef00d5c06ac04cf07a9035a408c607a2023185c8808c60bfa0231866d8424a045b01690116c2244045b03e70116c07dc045b018b0116c40c4045b08d90116c235c045b085f0116c197c045b05810116c0fbc045b0d530116c162c045b03d50116c0534045b096d0116c257c045b06a30116c1b14045b07a90116c248c045b013d035a408ae02d2022b847e808ae07ee022b8106808ae1ef2022b855f808ae03ee022b887c808ae07e6022b860c808ae0d2a022b8348808ae0d16022b8852808ae0d1e022b8349808ae164e022b8813808ae202e022b8799808ae10be022b8430808ae153a022b82c5808ae126a022b84af808ae0d76022b82c0808ae0eae11668113c0fdc044f0abf0113c2d9c044f07730113c1a2c044f08910113c1a3c044f046f0113c1a4c044f11670113c2b54164d015987bc805660d6a015986288056605b60159817080566178e015984f28056607b20159847e805660d4a015985fb8056618ee015981138056622160159881680566164e0159838c8056612e2015984b9805660d2601598859805661d6a01598347805660d8601598345805661326015985ae8056616ce015983438056602b2022b8617808ae1e86022b8115808b616ca022d885d808b6141e09288115c23f4045703f70115c0fe404570bf70115c0fec0457026706324089e1ef20227835a8089e18a2022781728089e05b6022781768089e11fa022781fc8089e07ee022781778089e1a2e022788a3836aa0433055f010cc3de40433054d010cc159c04330841010cc001c210101d1810c80746181601d1832f80746028e095680dfc0a64037f0c2b00dfc3a4c0fb1001b847e8006e09d6001b84808006e178e001b84cf8006e12e6001b84818006e13ca001b84d08006e0d26001b83478006e0d16001b85ae8006e0d0e001b86178006e07ee001b810c8006e1ef2001b80b48006e157e001b80b28006e0d8e001b80718006e01be001b82b08006e07da001b85b58006e1b62001b809f8006e07aa001b80df8006e0eaa001b83068006e0456001b84598006e1b2e001b840f8006e0752001b84d28006e0746001b86da8006e10b2001b84208006e0036107c80dfc04fc037f056100dfc2f1c037f08fd00dfc0fdc037f0f7900dfc149c037f08fb00dfc295c037f014700dfc2bd4037f050700dfc0e94037f091300dfc1b2c037f068500dfc0094037f088b00dfc11c4037f092700dfc08c4037f02c5063d4059607f2016581fb8059605e201658177813aa0253012908b7404c6043e013185a7804c60bde0ff2807fc0a3417cd00fb8616803ee1d5600fb8763803ee20ce00fb8633803ee1f9200fb87e280c6a01e703ab0079c0f4401e7013f0079c2dac01e70b770079c176c01e70227062d403be1ee600ef8898803be1f8e0f628039c244c00e710410039c163c0cf9000b83378002e1d6e000b81918002e1202000b81fb8002e07f2000b81788002e0cca000b83588002e0d5e000b85fb8002e071a000b88ba8002e22fa000b816c8002e1a5e000b87ee8002e1d12000b86d68002e06ca000b838b82262001306af0004c1ac400130f790004c450c0013100f0004c3ee4001303f90004c0fdc001303c90004c194c001300ef0004c45fc001310f90004c4604001300730004c0f5c001301bf0004c00240017069b0005c2c5c00170b2b0005c24cc001706970005c1a4c0017068f0005c1a2c00170b670005c056c001701310005c0c8c00170eb70005c002c01e705fd0079c44bc01e70fe30079c466401e70f190079c458401e70fdf0079c25b401e7092f0079c0b7c01e702e90079c1a8c01e711910079c157401e711890079c07841605) (ReplayFast.packedGroup 3 0x119834e804660d320119834a804660d22011983468046607f20119808e8046614820119808c8046e0dae011b80928046e026a011b83518046e12da011b87468046e16d2011b84ab8046e147e011b82c08046e0bf6011b84308046e0d1e011b83498046e0d2e011b834d8046e07e6011b88658046e0dce011b86168046a026b0eb7009ac0fe4026b03f7009ac0e44026b1009009ac3c74026b06e5009ac35540dc5012581fb80496178e0125851e8049622ca112a808dc0f940237068f008dc1a4c02370697008dc1a6c02370719008dc0c9c02370ef9008dc44e402370d8d008dc418c023709ed008dc42b40237029b03734046621f201198071804660d220119834680466023a0119852080466167e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x94d008cc3ad402330119008dc0f9c023710a5008dc196402370a9d008dc0f7c023709ab008dc2a9c02370fc1008dc255c0d690119887c8046603ee011984a68046616ca01198345804660d1e0119834980466173e011986c3804660d420119834b804660d360119858f8046616260119856f80466161a011983aa8046607e6011981fb80466157e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb65008cc1a2c0233068f008cc1a4c02330697008cc1a6c02330b1f008cc43e4023303d1008cc1a7402330699008cc1a5402330691008cc0fdc023301a5008cc07dc0233) (ReplayFast.packedGroup 0 0x233))))))
def a6 : List (Nat × Nat) := [(4,0x71409c049), (5,0x7141fe0f106f033c19a04e), (13,0xa083c01900c1050026012207903801840bc04f026012008203e), (57,0x1c08d5e17c03f81f40f206102b015007801b), (119,0x72035019e0c5058028013a091), (121,0xba00dc06683041700a004e81e40c2059), (125,0xe4068033c1820be05802bc10804e), (127,0xe283e81d60be05e02ec13408b), (140,0xd601c50b005041b80c9060827010007f03e01b00c205e02d01640a004d025010404001c), (148,0xf206102f013c09204101f00f0060020), (152,0x7c03c01c80e006a03201700b00548280132091), (172,0x76b08f03c01c80c105082780fc0780380184082030), (178,0x38a0f006a81c0098048), (213,0x141066032018209c03f81c40c2041), (223,0x6803341820af0500264122084), (232,0xe046af0b001e40c205e028010404001d), (268,0x2fc046018205802080f4032011), (275,0xe285801980c804f0270100071030817804001e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f981d7807e60f1e01f983a4807e6072e01f984e7807e607fa01f981de807e61b7601f980d6807e603f2022b8213808ae19a2022b8726808ae1a02022b8058808ae1946022b8014808ae013a00948058c1aac016306a70058c031401630b650058c1a2c0163068f0058c1b84016306990058c1a740163007b0058c02c4045701a90115c29ec13b9002984dc800a60d4e002980d6800a60d5600298062800a613fa00298651800a60e82002980f6800a6038a00298014808ae0f32022b881f8257a03f306a700fcc156403f30e9b00fcc1aac03f3000700fcc23bc03f3007b00fcc027403f309fd00fcc311c012901dd811a8077606e201dd85d0807760d5a01dd8355807760d5201dd83538077606aa01dd80ee807e6055201f98155807e6173a01f9815b81ff203bb035500eec08d403bb037100eec2e8403bb06ad00eec1aac03bb077900eec19ec03bb02b500eec0acc1ca90079811a801e606e200798353801e61cb600798218801e60ab20079849d801e60d22007985b2801e61e1e007985f7801e61742007981f3801e60d1600798347801e60dc20079834c801e60d3a007983b0801e612da0079874d801e61cb200798356801e60d5600798354801e6038e007980ee801e600f201f98229807e61b7a01f9876e807e606aa01f9835a807e60b7201f98379807e60a5201f987c0807e6089601f981c5807e615e201f983e3807e6056a01f9815581de200f300b1003cc027c00f3007b003cc01e403f3037100fcc1a9c03f30e5b00fcc10c403f3055900fcc24ec03f3069100fcc2d9403f30f0f00fcc2fbc03f30ba100fcc1a2c03f3068f00fcc1b8403f3069900fcc1a7403f3076100fcc25b403f30b6300fcc3a6c03f306ad00fcc273c03f309e900fcc36ec03f301ad00fcc025403f303b300fcc016403f3079100fcc19ec03f303fd00fcc0ef403f3000700fcc375403f3086d00fcc245c03f30171072e406a6127601a98348806a616ca01a98218806a617de10de8063c2db4018f04610063c123c018f04850063c031c1ef9018784eb8061e0ec2018780c18061e024e018783908213a0287001300a1c1f8c0287010905cb404de16ca013785b3804de16e60137800b82d22026b056706d340476023a0135840c804d61d7a0ec28092c08ec2075011d819280476065207c8808dc18cc113d00d383c48034e0d6600d3856f8034e173e00d385868034e07f200d382b38034e0d2e00d3834d8034e0e3200d384c88034e052200d381498034e076e00d381dc8034e077a00d381438034e051200d386148034e1d4600d3817f8034e0f7e00d381218034e048200d3811d8034e1d4a00d386c28034e206a00d3808d8034e0d8a00d383328034e21e200d3808e8034e101200d387e38034e1e5200d3875e8034e1ffe00d3840c8034e01a6012583ed8049601ce012581ce821ba023b0789008ec1acc023b10f1008ec3a8c023b0c29008ec090c023b0ea5008ec40d4023b05e1008ec0fe4023b0567008ec0ee4023b075d008ec3c0c023b08ff008ec1ebc023b10fd008ec3aec023b05e7008ec1824023b0803008ec441c023b1003008ec0f8c023b00d3008ec039c10e1011b83598046e15be011b85868046e07f2011b82b38046e0d2e011b834d8046e0e32011b84c88046e1d32011b81dc8046e0796011b83c58046e164e011b83d88046e01ce011b84d18046e12d6011b80698046e0d72011b81fa8046e1976011b87fd8046e1fd2011b878d8046e195a07ca808cc159c023303b9008cc3aac023303bd008cc17840233068d008cc22dc02330747008cc2024023303b3008cc09e40233027b008cc0ca402330c29008cc3a8c02330c69008cc0c1c02330ea5008cc0bdc02330d47008cc39cc0233031f008cc3af402330ea7008cc18ac02330621008cc3ffc023302af008cc179c023303c1008cc17d4023305f7008cc0af4023307bb008cc0ea402330253008cc1f7c02330d85008cc0e64023300d3008cc0384023300e5008cc041402330b65008cc2dac023300130485404160dc6010585f7821aa019f08b70067c0edc019f02870067c0a24019f086f0067c30d4019f0ea30067c0ec4117100bb81e2802ee16ca00bb8345802ee0d1e00bb834a802ee0d2200bb8346802ee016a00bb805d8033e0dbe00cf879182902017f05f1005fc2d94017f068b005fc43dc017f00cf005fc0f14017f068f005fc1a4c017f0697005fc1a6c017f08fd005fc3de4017f0691005fc1a34017f02ed005fc09b4017f025f005fc09cc017f0a3f005fc2904017f00bf0082c1b9c020b0fd30082c30ac020b0f050082c2504020b11510082c445c020b0ecb0082c10d4020b0fc30082c2934020b04590082c358408b500db85b28036e21f200db834e8036e0d3200db834a8036e0d2200db88528036e020a00db82b58036e1f6e00db85038036e02d200db82a48036a020b0b650082c1a74020b06990082c1a54020b06910082c4294020b068b0082c1a3c020b06930082c32d4020b03e70082c1a5c020b069b0082c2c7c020b0adf0082c43e4020b0105008cc05a4023301f9008cc069c0233011b008cc217c02330861008cc213c02330851008cc0f8c02330183008cc16ac023303df008cc168402331087008cc3f541f11010585b2804160d3a0105834c804160d2a0105834880416214a01058345804160d1e0105834980416196a0105834b804160d360105858f8041615be010585cf80416161a0105857e804160eaa0105887c8041607ee0105843d804160cbe010581ea804160212010580828046602860119808c804760236011d882a80476158a011d86eb804760b6e011d81f5804760b02011d81f7804761aa6011d875a8047616d2011d8351804760c1e011d83d4804760d6a011d85bd804761426011d80d4804760ac6011d8374804761542011d887781b7a0237068b008dc1a3c02370693008dc1a5c0237069b008dc43e4023703f3008dc0fe4023703e5008dc061c02370aa7008dc3cd4023706a3008dc45340237105f008dc2dec0d69) (ReplayFast.packedGroup 3 0xc50115c2d940457068b0115c1a3c045706e10115c1a640457069d0115c2d8c0457093b0115c3a6c045700950115c28840457009d0115c0284045701710115c05b4045709dd0115c2d2c045706e70115c397c0457029d0115c328c07f901f98353807e60d5201f98154807e604f201f981d9807e60d5601f985b2807e60d1601f98347807e60dc201f9834c807e60d3a01f983b0807e612da01f980ee807e60d4a01f98062807e6046a01f981b8807e61cb601f98218807e60ab201f9849d807e60d2201f98787807e617de01f981dd807e61cbe01f985d0807e607ce01f98217807e60d1a01f985ac807e60daa01f985b1807e61d3601f98356807e6173a01f983e2807e6075201f98159807e616aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22d802d808b600b2022d85d0808b6053a022d872f808b607fa022d84fe808b60e82022d84db808b60e72022d8475808b61d3e022d81db808b600ea022d8051808b6197e022d84ee808b6073e022d8616808b6187e022d82cc808b6126e022d8216808b610da022d80b1808b600de085c8115c1a9c045701ad0115c156c045703bd0115c1aac0457) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x22b8062808ae16ca022b8345808ae0d1e022b8370808ae0d32022b834e808ae16c6022b849d808ae1cb2022b8356808ae076a022b8115808b60766022d84e1808b600a6) (ReplayFast.packedGroup 0 0x22b8353808ae0ab6022b81de808ae0d56))))))
def a7 : List (Nat × Nat) := [(20,0x358955038812c07002000fe07901800b4052026012005c022004), (60,0x38812d078833c1800af04f827008003e0100070032016), (88,0x38812d06002b015009c03f81e40c804001800b403801a), (93,0xcbc0d4067828013808402080fc06e01c), (95,0xe7e63607203501920c105b82c014209c04882100d8054028010407e01c), (99,0x1d58e0612e06002e815c0a804f02100c804f02000c0050004), (103,0x2580ee072032417c0bb05b82bc15208e01e00c005a00c), (105,0x1ac0cba5d20e2830017c0bb05b82c415e0ab054027011c08802080e005a024), (109,0xd601c5064830413808003f81c40c205e026810404001c), (130,0x5fa2e884a01580a801c00c004c008), (140,0x6ed2fd03c01c80d406783241800be05d82dc1620af055023810804d02080e806c02d), (141,0xdd05d027013608a), (142,0xe406a033c1940c9063030015e0a104f0270130084), (146,0x33c1920b7053026411c087), (154,0x1f80c0056027007a02d), (155,0x5d008802781380900278134060020), (161,0x4b023804d022810406002d015008003a014), (195,0x6b10b802000e2064027813406002d), (212,0x4a01800ac05402700f206702000dc06001c), (238,0x3880ff078833c15e09f), (252,0x7101e20de067830015e0a704f827008001c), (277,0x1c409603c41800b104e01fc0f20400148090038016)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f08018c1d840063096d0018c1a94006306ab0018c2d7c006306a30018c3234006306b50018c07fc00630f950732400b6076a002d85b2800b60d16002d8347800b60dc2002d834c800b60d3a002d83b0800b60f2a002d8823800b617ae002d87878292a005706a70015c2d940057068b0015c1a3c005706e10015c1a640057069d0015c1d840057096d0015c05fc005706b50015c06b4005706ab0015c03140057055b0015c0f9c0057093b0015c1a440057068d0015c3a6c00570e590015c1aa4005705390015c16ec005701710015c01bc0057008b0015c29240057002b0016c0254005b0a9b0016c0274005b01cb0016c1bd4005b01ff0016c21d4005b08690016c0e8c005b0e4d0016c0e64005b03d10016c00c4005b04270016c17d4005b026f03e6400ae1276002b8348800ae0d1a002b8037800ae0116002b8524800ae16ca002b8345800ae0d1e002b8370800ae0d32002b834e800ae0ec2002b84b6800ae02fe002b835a800ae02e2002b82dd800ae0a72002b8353800ae035a002b82ad800ae07ce002b874d800ae1cb2002b81d2800ae005a002b843a800ae0732002b8015808ae0df2022b8432808ae10d2022b80ff808ae07a2022b8017808ae1c9a022b8213808ae04de0c208015c143c005703990015c0e94005706a70015c06b4005706ab0015c03140057055b0015c2d940057068b0015c1a3c005706e10015c1a640057069d0015c2d8c005706a90015c0e8c005705050015c00ac045707410115c109c04570f210115c17d40457082f0115c1fcc045707dd0115c10b4045709b90115c0ebc045703d10115c00d4045707810115c21a4045701c304a9400b6074a002d8353800b616ca002d8345800b60d1e002d8370800b60d32002d834e800b60ec2002d84b6800b602fe002d835a800b6035a002d82ad800b607ce002d874d800b61cb2002d8354800b6038a002d8378800b610ca002d8434800b60746002d80ff800b61c9a002d81e8800b6005a022b8213808ae0bea022b813781e1a00df0b650037c1a2c00df068f0037c1b8400df06990037c1a7400df07610037c25b400df017f0037c1ad400df01710037c16ec00df05390037c1a9c00df01ad0037c1aac00df00c50037c156c00df03e70037c3a6c00df0e590037c1aa400df0a590037c340400df0a210037c288c00df0a8d0037c01bc045701ff0115c3934045703a50115c0e8c045703d10115c15ec0457002d0115c160c045704270115c257c04570f010115c17d4045707870115c10b4045703af0115c09bc045709d90115c00dc045703fd0115c005410b10089849d802260d4e008985b28022613860089821c80226086200898345802260d1e00898370802260d320089834e802260ec2008984b68022602fe0089835a80226035a0089835580226018a008985b1802261d360089872c802260112022b829a808ae00e2022b8455808ae10e2022b8115808b61696022d8537808b6045a023184ee808c60b320a208115c10e4045706ab0115c10c4045708ab0115c14d4045700890115c0ee40457093b0115c1a9c04570b650115c270c0457068b0115c1a3c045706e10115c1a640457069d0115c1d840457096d0115c05fc045706b50115c06b4045700c50115c156c045703e70115c2d8c04570e9b0115c0214045700a10115c02cc045701a90115c2f0c04570a510115c2784045700950115c39840457050f0115c287c0e81008783558021e0d4e008780628021e16ca008783458021e0d1e008783708021e0d320087834e8021e0ec2008784b68021e02fe0087835a8021e0ab6008781f38021e1276008783488021e16c60087872c8021e077a0087814e8021e054a008781508021e0872008782188021e1386008783728021e17de008780388021e045600878043808c6115602318438808c6045a02318042808c60166023180d4808c6178602318528808c613c202318730808c60a1e0231850f81d02045b06ab0116c01c4045b06a70116c0314045b055b0116c3a6c045b0e590116c38ec045b084b0116c2b9c045b05190116c144c045b05990116c16ec045b07410116c14241445008785b28021e1276008783488021e0dca008782188021e0d16008783478021e0dc20087834c8021e0d3a008783558021e0d4e0087803d8021e010e022d80d4808b61786022d85a582772045706a70115c2d940457068b0115c1a3c045706e10115c1a640457069d0115c1d840457096d0115c05fc045706b50115c06b4045706ab0115c03140457055b0115c3a6c045700110115c027c0129017f84f7805fe1e1203fc8008c1aac002306a70008c031400230b650008c1a2c0023068f0008c1b84002306990008c1a74002307610008c113c00230eb50008c24ec002306910008c2d8c00230e9b0008c156c002301ad0008c08ac0023001100bfc0ed402ff053500bfc14dc02ff053900bfc2fbc02ff0e5f00bfc2b9c02ff02a100bfc014c02ff03fd00bfc025402ff00a10661400460456001181d8800460d4e001180d6800460ab6001181de800460d56001180628004607ce001185b2800460d1600118347800460dc20011834c800460d3a0011849d800460d22001185b1800461d3600118354800460dc6001187cc80046052e00118152800460be60011829d800460a7a0011821c8004607fa001184be800461f46001185738004600e2001184f58004608a2001184248004613ba001187308004603e20011803f8004601420011850c800460cba0011804a8004607ea001187268004607ae001181d98004600ba00118652800460e82001181cc800460022017f8538805fe0fc6017f8431805fe075e017f80bf808b6079a022d8412808b6069a09348115c1a9c045701ad0115c156c045703bd0115c1aac045700c50115c24ec045706910115c2d8c04570e9b0115c396404570b650115c08ac045b06e30116c3e64045b02970116c0a94045b04390116c0ff4045b0a730116c01c4045b08eb0116c25f4045b07410116c1d0c045b005d0116c02840129) (ReplayFast.packedGroup 3 0x1cb83458072e0d1e01cb83708072e0d3201cb834e8072e00560ae68014c1a9c00530b650014c1a2c0053068f0014c1b84005306990014c1a74005307610014c25b40053017f0014c1ad4005301ad0014c156c005306ab0014c031400530e9b0014c0274005300950014c01ec00530b630014c24ec00530e590014c1b9c00530e5f0014c00b400530f0f0014c14d40053086f0014c23ac00530df30014c28dc0051006f8353801be035a006f82ad801be0d56006f8062801be1d36006f804e801be012a006f80e2801be010a006f80f6801be07ce006f872c801be0d5a006f8442801be10c2006f8734801be014a006f82c2801be12be006f85f4801be0b7a006f8687801be0af6006f872f801be0a6a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17f0014c1ad40053006f0014c072c005306e70014c00b40053007b0014c397c005305350014c396400530fcd0014c1a9c005301ad0014c3404005309dd0014c0f74005301c50014c07b4005306ab0014c0314005306ad0014c00a4045700a50115c196c045708830115c27e4045703e90115c16f404570f0b0115c25740457038f02254072e16ca) (ReplayFast.packedGroup 1 0x14c2d940053068b0014c1a3c005306e10014c1a640053069d0014c24ec005307610014c25b40053))))
def a8 : List (Nat × Nat) := [(8,0x7102580f106002c413807f03c8100038016), (20,0x38812907e83e81e20c004e02000fe0400148098038011), (21,0x7101e20c004e01fc0ca04001780a404c01c), (22,0x1c406002bc13804001880a4038011), (24,0x1ac438817e0be05e01fc0fc06001a0070011), (55,0x6b131b174438812907882000fe07903700a404c011), (67,0x1c4078830016209c04881fc08001c), (68,0x7102580f106002b815009c03f810005a01c), (191,0x7101f20f1060027008001c), (229,0x7101e20c004e01fc0de04001780a404c01c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e50018c0e7c006309390018c022400630a7b0018c312c006303330018c2774006303e50018c3b24006308e10018c0d7c006303c703ef400b60d4e002d80d6800b60ab6002d8355800b6018a002d874d800b603e6002d804a800b603fa002d80f6800b616ca002d8345800b60d1e002d8370800b60d32002d834e800b610ea002d84fc800b60fde002d8017800b60b7a002d82c1800b6084e002d84af800b61e42002d801b810b2005701710015c16ec13f1002981da800a616ca00298345800a60d1e00298370800a60d320029834e800a60ec2002984b6800a602fe0029835a800a60d5600298353800a6018a0029849d800a60d5a002981d9800a613860029852f800a6126e00298015800a617aa002980f6800a200570b650015c1a2c0057068f0015c1b84005706990015c1ab4005703b30015c0ed40057093b0015c1a9c005709c30015c297c005709370015c2e840057005b0015c1aa40057008f0015c021c0057069d0015c1d840057096d0015c05fc005706b50015c0f9c005706ab0015c0314005700a70015c3984005703db0015c05c4005705bb0015c3b24005709f90015c19c4005701c30015c0e7c00570ae50015c10b400570163042e400a616ca00298345800a60d1e00298370800a60d3200298356800a60766002981da800a6127600298353800a613860029852f800a6126e00298348800a61e1e002985f7800a600a60029872f800a600b600298043800a60d3a002983b0800a612da002980bf800a60d6a002980d6800a60ab6002981f3800a60d5600298062800a60d1a002985b1800a6089e002980fa800a603fa00298014800ae00ca002b83be800ae13f2002b83f7800ae08a2002b81f4800ae0b76002b82de800ae177a002b8730800ae21e6002b803a800ae14f6002b858d800ae126a002b8462800ae1372002b85c8800ae027e002b801b800ae084e002b879082902005301fd0014c07d4005301ef0014c1a64005306ad0014c0ecc00530a5f0014c24dc005306a70014c01640053005b0014c0f9c005306ab0014c03140053069d0014c1d8400530e590014c1aa400530a1b0014c2ef400530e610014c43cc005300750014c2c6c00530a1f0014c21bc005309350014c1ce40053039d0014c2704005303310014c30ac00530a050014c1fac0053074b0014c31541271001181da8004616ca00118345800460d1e00118370800460d320011834e800460ec2001184b68004602fe0011835a800460d4a001185b180046089e0011849d800461cb200118355800460d5200118353800460052001181d980046011e001184e18004600a60011802d8004600b200118016800461cbe00118008800ae0056003180f7800c603fa003187c1800c61436003183a0800c6177a00318475800c60b5a0e9e8015c00440057093b0015c1a4400570b650015c0ed400570f0f0015c2fbc0057002d0015c2e84005706a70015c1a2c0057068f0015c1b84005706990015c1a74005707610015c25b40057017f0015c1ad4005701ad0015c0f9c005706ab0015c03140057068d0015c2d8c0057044f0015c1aa40057002b0018c1d04006309fd0018c071c00630a1b0018c2ef400630e610018c02c400630a190018c063c0063065b0018c0ea4006300350018c1124006303d70018c2904006302350018c2e74006307c10018c2de4006303af003c400ae16ca002b8345800ae0d1e002b8370800ae005a002b849d800ae0d22002b81da800ae1e1e002b85f7800ae0d32002b834e800ae0ec2002b84b6800ae02fe002b835a800ae1972002b849c800ae1742002b8353800ae035a002b82ad800ae07ce002b8355800ae018a002b8227800ae0d5a002b81cb800ae0006002b8436800ae02e2002b85de800ae1cc2002b850c800ae031e002b832d800ae07ca002b8224800ae07ae002b8193800ae185a002b818b800ae197e002b817d800ae050e0c288008c00b400230ba10008c2d940023068b0008c1a3c002306e10008c1a640023069d0008c1d840023096d0008c05fc002306b50008c1aac002306a70008c031400230b630008c3964002306ad0008c07b40023007b0008c004400570f830015c1d04005707390015c23ac00570cb10015c029400570bd5049b400a60d4e002985b2800a60d1600298347800a60dc20029834c800a60d3a002983b0800a612da002980bf800a60d6a002982ad800a60d4a0029849d800a60d5600298015800a603da002980e2800a603b600298037800a60052003180e5800c60d46003180188022e1cbe008b84fd8022e1402008b80b882772005706a70015c2d940057068b0015c1a3c005706e10015c1a640057069d0015c1d840057096d0015c05fc005706b50015c06b40057055b0015c1aac005700c50015c113c00570eb50015c2d8c0057009f0015c022c00570f850015c00ac02db01cb00b6c27fc02db0cab00b6c330c02db0bbd00b6c07c41431009f81da8027e0d4e009f85b28027e0d16009f83478027e0dc2009f834c8027e0d3a009f83b08027e12da009f80bf8027e0d6a009f80d68027e0ab6009f81f38027e0d56009f80628027e1276009f83488027e0d1a009f85b18027e089e009f874d8027e0dce009f872f8027e005a009f87878027e0a6a009f86508027e1a02009f80d48027e1532009f80f78027e013e016d8058805b6177a016d8730805b6012a016d81d4805b6006a016d850c805b6031e016d832d805b6074a016d8520805b60892016d81eb805b6046a0b9c8014c1a9c00530b650014c1a2c0053068f0014c1b84005306990014c1a74005307610014c25b40053017f0014c1ad4005301ad0014c1aac005300c50014c24ec005306910014c1a3400530e590014c1ab4005301ed0014c01ec005301c50014c01bc005301cb0014c1b9c00530e5f0014c2e840053002d0014c14d400530fcd0014c3404005309dd0014c00a402db10f300b6c05b403f303ef00fcc0ad403f3044900fcc27e403f3065b00fcc16f403f303d700fcc276403f30a4100fcc07e40ef1) (ReplayFast.packedGroup 3 0xa408008c24ec002306910008c1a3400230b650008c1a2c0023068f0008c1b84002306990008c1a74002301fd0008c1a9c002305590008c06b40023077d0008c1144002307ef0008c0f44002309f90008c16f4002305530008c00ac002301f50008c07cc002301ef0008c07b4002301eb0008c0ed4002306ab0008c031400230e9b0008c3964002306a90008c0f9c002300110016c2924005b00870016c00a4005b00950016c21d4005b002d0017c0e94005f05830017c0e64005f002f0018c257c006304270018c39a4006305f50018c3c84006307dd0018c3084006306730018c10b4006305ef0018c1774006303af0018c09bc006303b70018c0574006309b90018c3394006308590018c04f40063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11849d8004616c60011834c800460d220011834e800460d1a001183b0800460022002d84f2800b6208e002d8543800b61e66002d8825800b6143a002d8429800b60dce002d85a3800b62086002d80be800b61d42002d8372800b61dbe002d81fe800b6000e002d84db800b60266002d8097800b6084e002d801a800b60896002d8224800b619a2) (ReplayFast.packedGroup 1 0x1185b2800460d1600118347800460d4e001182ac8004603fa0011845f800460056001180fd8004603ea001180f680046035a0011835580046018a00118356800460dc2))))
def a9 : List (Nat × Nat) := [(8,0xe205fc1fc0c004e02000fe079034010005201c), (20,0x7101e20c004e024410007f02000a404e01c), (21,0x5e010007f03c819406e029)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d845680076003a0a0c804cc3e1c01330df1004cc1b0c013306a5004cc3c9401330edd004cc1a8c01330211035a4016e13de005b835a8016e12da005b83b08016e0d3a005b834c8016e0d2a005b81d08016e0d4e005b802f8016e00b60099882b802661f2e0099879881b9a012b06a7004ac1a4c012b092b004ac378c012b0f3104e2401b60d1e006d8492801b61dbe09308031c051c11bd006183558018600660061872c8018603d2006180f58018614fe00618474801861a2207408021c1aac008706a70021c0314008700ed0021c07dc0009002383518008e0d4a002381c38008a007f0693001fc1a3c007f068b001fc24ac007f0e6b001fc39bc007f0e5b081e4008e0d5a002383548008e0d46002383528008e0596002381be8008e16a20023873383aba000f03d90003c16d4000f05bb0003c2ef4000f0eb50003c16f4000f05b90003c0fa4000f05550003c3964000f06ad0003c1aac000f06a70003c2594000f09450003c244c000f06a30003c1d8c000f069b0003c24cc000f08c50003c1a5c000f034d0003c1b0c000f06930003c2d44000f068f0003c1a94000f068b0003c080c000f00210003c1c74000f083b0003c01b4000f00e10003c07a4000f08b50003c001c0047092b0011c0fbc00470a330011c3e4c00470a390011c393c004703bd0011c28d400470b6b0011c4134004709bb0011c413c16e500218380800860a0607068003c2ef4000f09650003c2514000f09130003c1a8c000f06dd0003c1a6c000f09330003c1824000f06970003c0d34000f0f530495400060d4e000180d6800060086000184e7800060a4e00018011800060d5600018019800060ab2000185d9800061d360001872c80006027e0001809d800060272000180528000602ba000180b180006000e000180008008617920021801c8008600820021804c80086015a002180f48008621ba002186ec800861c960021804a8008613d2002182888008600c2002182978008600a600218375800861e82002182dd80086037600218002800860e0a00218384800860a0208868003c010c000f09cf0003c04fc000f00a50003c058c000f015d0003c04e4000f013b0003c1a9c000f01ad0003c149c000f00230003c1aac000f00330003c1564000f0bb30003c3a6c000f0e590003c20ec000f0a8f0003c00e4000f00990003c02b4000f01e90003c4504000f10dd0003c3764000f00950003c27a4000f00610003c14bc000f00530003c1bac000f0f410003c16ec000f01bb0003c0014000f07050003c1c24000f05010443400161cb2000583558001603ae0005850c800160b6206728000c04ec000306a70000c06b4000301630000c05740003015b0000c010c000305270000c008c000305590000c2ecc00030e9b0000c3964000306ab0000c0f540003071d0000c0544000301530000c0014000300950000c0264000300970000c026c0003009d0000c1e5c000310dd0000c376400030d1d0000c392c00030a030000c1c3c000300010003c221c000f05350003c2954000f01bd037a4001602a60005809d8001602c2000580b18001602ba000580ad8001607ae00058021800160a4e00058353800160046000581d3800160d5600058019800160756000582ac800161766000581d6800161cb2000582978001600b20005802980016000a0007841f8001e00720007806f8001e007e000780e08001e0f2e000787258001e1406000784438001e11d2000780108001e0dfe0007867b8001e000e006382a98018e00c600a784fc8029e07ea00a781018029e014e00b1879e81082014f03a10053c2bcc014f069d0053c1a64014f06950053c0f44014f03a70053c208c014f07e10053c2544014f07cb0053c2554014f0a330053c42e4178d000780358001e0d4e000782ac8001e1d360007872c8001e10da000780de81bb2000b06a70002c016c000b00530002c0164000b052f0002c054c000b00430002c149c000b00230002c2ecc000b055b0002c3964000b06ab0002c0014000f00610003c001c014f00a70058c392c016308870058c140401630d270058c3d040e0100a780a88029e0a4e00a783558029e006600a785d98029e0d4e00a782ad8029e1d3600a7872c8029e008200a780578029e0dde00a783cb8029e0b6a00a782dd8029e0e0200a783838029e0a0200a7853d81c3a014b00430052c149c014b06a70052c008c014b06ab0052c00cc014b01ad0052c2ecc014b055b0052c3a6c014b0e590052c3024014b0db50052c0104014b003f0052c026c014b01eb0052c04ec014b0cf50052c2fb4014b0dd90052c0254014b09e90052c0184014b052f0052c1bbc014b05b50052c16ec014b01bb0052c196c014b0d350052c075c014b0707038e4027e029e009f838e8027e0aea009f873f8027e0a3a06fa8045c0cd4011706ad0045c1aa4011702c90045c2b94011702610045c253c0117090f0045c186c1ed90089835380226035a0089835580226018a008981028022602ae0860803dc0e3c00f70f37003dc1f4c00f7064103e8401e607d2007982dd801e61e16007981ee82ef200eb07d1003ac2f1400eb0369003ac0d8c00eb03df003ac1b0400eb0865003ac16ec0d99006f8137801be1e72006f87578209200cb03350032c09bc00cb09ef0032c1ad400cb01f70032c073400cb07650032c1ab400cb06ab0032c1a9c00cb0ba10032c3c3c00cb029d0032c3cb400cb00370032c32f400cb0c2b0032c31ac00cb06a50032c3d7c00cb03e50032c06b400cb08c10032c2f4400cb0a170032c0fbc00cb06a30032c182415c500378137800de13de0037835a800de0d52003782fa800de0d5a00378353800de0bba0037810e800de105e003783e6800de047e00378156800de07a2003781a0800de1d4a00378018800de0d4a0037866f800de14d600378351800de07d2003781c7824320063038b0793400be0d4e002f83f7800be160e002f80d6836f2005b03af0016c0a74005b0be10016c3614005b09b90016c08cc005b0d250016c0cd41929) (ReplayFast.packedGroup 3 0xd68052c390c014b03f90052c098c014b06110052c08a4014b0de90052c32241ec1009d813183d9a01370c3b004dc181c0137027d004dc0a54013709c7004dc272401370d9d004dc20d4013705e5004dc17bc01370c29004dc30ac01371095004dc094c01370e51004dc2bfc013702cf004dc0ae401370631044e4019e028a006780a68019e02920a84801dc13fc007704fd001dc0514007701490384400d60dc20035882c8291a003b0e59000ec2204003b01d9000ec15bc003b0e9b000ec1aac003b06f7000ec2374003b075f000ec1434003b00fd000ec2014003b056d000ec195c003b0107000ec019c003b001d001ac00d40077003b004dc236c1419001d829a800761522001d8426800760a3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xded007ec1ba401fb068b007ec249c01fb0693007ec2c9c01fb0f9d007ec275c01fb0761007ec409c01fb03f9007ec0fdc01fb0d69007ec132401fb00f7007ec2b34172900c580c680316111e00c585e580316034a00c582a583012016305fb0058c17d4016306a90058c1acc016305ff0058c09bc0163032d060f4029e0ace00a785318029e01ce) (ReplayFast.packedGroup 0 0x7ec1aa401fb06af007ec063401fb0d1b007ec068401fb))))
def a10 : List (Nat × Nat) := [(0,0xe201fc0f2059014807c03a019), (2,0x1c40bf04e810007f03b01ac07c01a), (3,0x1c407081e40ea06a03301680ac04c01f008003a01a), (14,0x1c40b4051828812a04001f40f407403901c00d406903301900be05c02c01540a204e01f00e004c02000f8058028012), (16,0xae81c80d406603201680ac054), (17,0xed61c407a03840fc07c), (22,0xd625d20e203c415e09c04c0244082021), (23,0x6b10e205e010007903801a00b0038), (24,0x7f83d81e20e106b035017c0bb), (26,0x32f07101800ac02000ac050010), (27,0xed61c40bc03c41c20be04c824410a080), (29,0x7d03901a80cc06403081740ac007), (31,0x32e07102800f10600278138091), (33,0x71028208003f81d80d601a), (45,0x38809103c019c080027), (48,0x2aa07102fe02000f8074028011), (49,0xbf81e80c205e02d812803a01a), (50,0x1dac388141078838415e09c04c8244100041), (51,0x3e81c80c205d02b006002a004), (54,0x6340e2024405c02c), (55,0x4001fa0e106f0340132091), (58,0xeac7030bc04001fa0f1077034016008003c81d80d4038), (60,0xe0610007e83e81e20bb03c81d40e406a), (61,0x7e83c41d80e106803341760b0), (68,0x7102fc07f03c81b80c204f), (69,0xe203f41e20e106f027c122065), (74,0x65c0e20244080027), (76,0xed67563a08710102061), (77,0x1f80c505d82d815e0ad04e824410c03a), (78,0x34016009d04c824411c084), (79,0x38813a08481fc0f806002e815009802200e803400c004), (82,0x3441600ad04e826412208e), (83,0x30010006c02080f807003001780b404800c), (88,0x7803841720ae04c824411c088), (98,0x18008003881a00c2050027810407c03801800bc052026), (126,0x3301900c005b02000f2071030814008203e01b00c005e029)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14585c7805160d66014581fc8051607ee01458301805160782014582f6805160bce0145805c80516028a014783498051e164e014788138051e21fe014783b08051e12da0147835a8051e042e014788108051e034a014780fd8051e039e014784788051e01ae014788118051e0dbe014782a78051e0ad6014783528051e1bbe014783518051e1c72014781a88051e070e014781f08051e06fa014787198051e16a2014786e78051e0f560147861c83baa028b00b900a2c04cc028b05fb00a2c17d4028b06a900a2c1abc028b018d00a2c17fc028b0b4d00a2c0164028b110b00a2c1c64028b099100a2c1acc028b03f900a2c180c028b03c100a2c17b4028b05e700a2c1a3c028b09c500a2c1a2c028b092f00a2c04e4028b06b500a2c25b4028b097700a2c3e44028b076100a2c2d74028b102d00a2c1a1c028b0acd00a2c276c028b01a100a2c0214028b013b00a2c0fd4028b0e0d00a2c3fa4028b035100a2c22bc028b013f00a2c26fc028b0a7700a2c13b4028b113500a2c0ebc028b0c9b00a2c2cec028b034f00a2c3d3c1d49013f8196801ba02770e15009dc38c409d90139805c804e60d5e013980c6804e60d660139810b804e602ea0139807e804e615f2013986d2804e61a7601398074804e60a9600d68099c0164026705f50099c1aa40267110b0099c1c64026705fb0099c1abc026705ff0099c2f1c026709e50099c25c402670b270099c3ad4026706930099c1b0c026709250099c249c026709c50099c2ad402670b350099c030402670133009cc065c0273019303b1404ce0bf6013382fa804ce0d5201338357804ce13ca01338816804ce2216013385e3804ce12e601338593804ce0d2601338347804ce0d160133838c804ce12e20133875a804ce0d86013384c9804ce16ba01338343804ce185e01338566804ce0bfe01338497804ce124e0133834f804ce13220133884f804ce0c0601338669804ce07f2013381fb804ce07820133843f804ce01d201338042804ce039201338099804e601ae01398083804e607e20139807a813aa026700e90099c17ec026705f50099c1aa4026706af0099c1acc026703f90099c180c026703c10099c17b4026705e70099c0fd402670ff50099c3834026703510099c22bc02670133009cc0364027303af009cc2cec02730ea5009cc0cec02730f4f009cc253c0273034f009cc0cb4193501338050804ce010a013382a0804ce0a9601338048804ce037208728083c21fc020f01c90083c0284020f00850083c03a4020f05f50083c17ec020f03c10083c289c020f00d70083c0ebc020f05410083c152c020f054f0083c024c020f0d750083c21ac020f03a50083c26f4020f039906104030607f200c181fb803060ece00c18078813aa00b305f5002cc1aa400b3110b002cc1c6400b305fb002cc1abc00b303f9002cc0fdc00b30603002cc17fc00b30e0f002cc016401830bc70060c27940183101d0060c25c4018309730060c2c9c0183102d0060c3ad4018306930060c1b0c0183068f0060c2494018309270060c271401830ab50060c2cd4018309930060c1a2c01830b5d0060c1a1c01830c2f0060c2b34018300c10083c065c020f01930083c1d8c020f07670083c03c409d500c18349803060d1e00c18345803060bea00c18493803060bf600c18354803060d5e00c181e0803060bce00c186ab8030610fe00c185138030616ce00c1807480306009e00c180288030611e200c186028030616ca00c185b980306125200c182b380306049e00c18498803060452071e802cc1aa400b3110b002cc1c6400b30e0f002cc2e3c00b306af002cc37b400b306b3002cc0fe400b303f7002cc0f0400b305eb002cc178c00b30b4d002cc030400b30925002cc1b9c00b3076f002cc24fc00b30693002cc1a2c00b30b27002cc409c00b310ff002cc1d8400b309d7002cc26e400b3096d002cc1c8400b31031002cc1ad400b30d1b002cc069400b3019d002cc069c00b301cf002cc23c400b30cab002cc1b7c00b300590083c0f14020f00bd0083c2c44020f11530083c2c3c020f06a50083c38d4020f02f50083c44cc020f0aa10083c2084020f03830083c3044020f0f070083c0ddc1d490059868d80166039e005980fd80166034a005983b08016612da005987ce801661372005986b48016601fa00598549801660cd60059857d801661fa2005982598016600b2010782b38041e0ad6010781d78041e00a2010780258041e08760107807b8041e0e82010782528041e0d46010785b98041e08ce010781cd8041e1cae0107811482e8a018306a90060c2d340183110b0060c1c6401830e0f0060c1abc018303c10060c0634018300c10083c1b74020f09b90083c25b4020f0b270083c1ad4020f06930083c1a3c020f09270083c2714020f0ab50083c24bc020f00fd0083c049c020f012b0274403f602ea00fd8549803f60a960bca8060c1aa4018306af0060c063401830b4d0060c442c018307190060c383c01830ded0060c1a44018303f90060c0fdc018303c10060c40c4018300c1007ec02e401fb00c5007ec24bc01fb06e3007ec1a3c01fb0693007ec2c9c01fb1027007ec1d8401fb0f9d007ec25b401fb06b5007ec38bc01fb0d69007ec068401fb0495007ec03dc1c4d00c5805c803160d5200c5835780316031a00c585a680316221600c581fb8031600a600c58062803f602ee00fd80ba803f609da00fd835a803f61c6200fd84b6803f6033a00fd80d0803f6034600fd83b0803f6223600fd859381a4a018306a90060c1abc018310310060c063401830b4d0060c442c018307190060c383c01830ded0060c1acc018303f90060c0fdc018305e30060c249c018306e90060c231c018306930060c1a2c01830b270060c43fc018307610060c27c40183096d0060c1ad401830d1b0060c069c018300fd0060c0f14018300c10083c2c44020f0b090083c454c020f0b0f0083c1a94020f0e350083c0bd4020f11330083c2084020f03830083c43ac020f0b650083c013c18e5) (ReplayFast.packedGroup 3 0x5780f18015e028e005783518015e165e005785838015e12be005786748015e13a2005780c08015e00ae0101826480406020207f080a3c180c028f076100a3c25b4028f06b500a3c17ec028f05f500a3c1aa4028f06af00a3c37b4028f014900a3c1a94028f0aab00a3c4094028f086100a3c217c028f0c1300a3c051c029b0ae900a6c2df4029b001f05b3405260bf6014982fa805260d5201498357805260d6601498301805261c72014981a880526070e0149809f80526028e014981e280526203e0b0880a3c17ec028f03c100a3c19ac028f072d00a3c3d2c028f0c9b00a3c1b7c028f024f0607405160266014582fd805160bea01458354805160d5e014580c6805160bfe014585a68051600b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5785a68015e00b2005785c78015e0bf6005783578015e1bda005781fc8015e07ee005783018015e0782005780c68015e028a005784938015e0dd2005784638015e0d26005783458015e164e005788138015e21fe005783b08015e13ae0057870b8015e12da0057835a8015e2042005780ba8015e034a005780fd8015e033a005780d08015e039e) (ReplayFast.packedGroup 0 0x5782ff8015e0bea005783548015e0266))))
def a11 : List (Nat × Nat) := [(43,0x7803301900b9057026408202f), (44,0x7803801980c805c82b8132041), (96,0x38a0f006603200e0065), (98,0x7c03301900c005b02b815008003881840a004101c00dc05e029), (126,0x6002000f2071037014008203e01c00c0052026), (131,0x6da357838417209904001e40dc05402080f806e03001780a404c00e), (153,0x7803301900b905702640e0041), (156,0x714180079038810407003701800bc052026), (157,0x6af0b803e01980c804001e00e206e0278104060029), (159,0x4001fa0e106f033c132091), (164,0x65e31a97402800ff07e83841720ae04c8200082030)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11f883d81132020705fb0081c27940207069d0081c1a64020706e10081c1a3c0207068b0081c17fc020704930081c3334020704dd0081c2f1c0207092b0081c1a5c0207069b0081c1c64020705f50081c1aa4020703f90081c0fdc020702ef0081c1abc020706b30081c17ac0207040f0081c2f34020703af0081c3c6c020706dd0081c342402070c9d0081c2d9402070cef06e9402f60bf600bd84f2802f60d3a00bd834c802f60dc200bd8347802f60d1600bd82fa802f6098e00bd82ff802f6092600bd8029802f60d5200bd8357802f6125600bd8336802f61b0e00bd8525802f60e2600bd8589802f6199a00bd8566802f60c0600bd834b802f60d3600bd838c802f6132200bd8669802f607ea00bd81fc802f607ee00bd8177802f60d6600bd8065802f6040a00bd843f802f609be00bd803f802f6064a00bd81a2802f61dea00bd875e802f6027e00bd8663802f61afa00bd81d7804da00b305ff002cc17d400b305fb002cc0164017b069d005ec1a64017b06e1005ec249c017b0e1d005ec17ec017b05f5005ec1aa4017b06af005ec0164017b069d005ec1a64017b06e1005ec2494017b018d005ec17fc017b068f005ec24bc017b068b005ec0fd4017b092b005ec1a5c017b069b005ec1c64017b0991005ec3a64017b03f9005ec0fdc017b02ef005ec1e84017b066d005ec1acc017b0603005ec0f04017b00bd0081c066c0207019d0081c0684020701a30081c341c0207111b0081c2d9c020703c50081c032c02070d150081c3c4c020706b90081c1a94020703af0081c096c0207025d0081c085402070f910081c2f34081900bd82ff802f60bf600bd802c802f60d3a00bd834c802f60dc200bd84e2802f60bea00bd8354802f60d5e00bd8492802f6031a00bd8347802f6125e00bd8345802f6125600bd857e802f6162600bd8336802f61b0e00bd81e4802f6134200bd858e802f607ea00bd834b802f60d3600bd82f4802f60bce00bd805e8040e12da010386c68040e1f220103827d8040e159a010380808040e0206011f83678047e1d46011f80b58047e10aa011f81f18047e0306011f84548047e1262011f83278047e0f66011f83da8047e045e08148081c0fd4020705f50081c1aa4020703f90081c0fdc020702ef0081c17ec020706af0081c1acc020706030081c18ec020702f90081c1afc0207017b0081c35e4020708550081c139c020703df0081c0824020704e10081c0c94020703450081c3bd40207024903ef4040609f6010182fd804060bea01018354804060d5e010180c6804060e32010181fc8040607ee01018177804060cda01018359804060c06010182f6804060bce0101871c804061d620101868a80406078a010184ed804060142010180918040602020103842a8040e02d6010385f98040e0d9e010380818047e0266011f81e98047e06f6011f84578047e1226011f83fd8047e0dba011f80aa8047e07d6011f808f805160b0e0b208099c17ec026705f50099c1aa4026706b30099c0be40267066d0099c0fe4026703f70099c0bbc02670d150099c3ac4026706af0099c180c02670e390099c390402670ea50099c0ddc02670d1f0099c1fec0267037d04144040607c6010180bd804061152010181bc81afa017b03f5005ec17d4017b06a9005ec0fe4017b03f7005ec0bbc017b066d005ec17ec017b06af005ec1acc017b0603005ec17b4017b05e7005ec1ad4017b0203005ec3894017b0d79005ec1a94017b0931005ec0f8c017b0d15005ec33f4017b0e1f005ec2eec017b0ea3005ec20a4017b0e41005ec3a94017b02fd068f4016607ea005982fa801660d52005981fc8016607ee00598177801660cda005982fd801660d6600598301801660bfe005982f6801660bce005983b08016612da0059835a80166042a005981018016613720059835280166064a005981a2801661dea0059875e80166115e00598122801660492005987528016605ee005983ef80166184607ba802bc17ec00af05f5002bc1aa400af06af002bc1acc00af03f7002bc180c00af05ff002bc17b400af05e9002bc179c00af0b8f002bc015c00b3092b002cc1dac00b306e1002cc1dc400b30b27002cc409c00b3068f002cc249c00b309c5002cc1d8400b309d5002cc275c00b309e5002cc1cac00b3068b002cc25b400b30b5d002cc387400b30f9d002cc1ad400b30687002cc05d400b30059005ec0fd4017b020f005ec080c017b0215005ec1d3c017b06a5005ec26e4017b0e39005ec0d44017b013f005ec26fc017b0815005ec04bc017b00bd0080c0684020300850080c2c04020308550080c1fc4020309310080c0f8c020309b70080c33f402030e330080c1ecc0203039b0451402f6003200bd8395802f6151600bd86a6802f6078a00bd880f8246200b306a9002cc1dc400b3092b002cc2c9c00b30761002cc25b400b306b5002cc05d400b30b8f002cc1b8400b3068f002cc1a2c00b30f9d002cc387400b309d7002cc1dac00b31027002cc1cac00b30927002cc271400b306af002cc1acc00b303f7002cc0f0400b31021002cc067400b301a1002cc068c00b301cf002cc078c00b30bf1002cc32ac00b30ab1002cc29b400b30d07002cc446c00b303eb002cc06b400b309dd002cc2b3400b3054b002cc154c00b30b67002cc0f1400b306a5002cc215c00b30355002cc38e400b30b2d002cc1ff400b307c7002cc0e0c0e9d005782fa8015e0d52005785c78015e0bf6005783578015e1bda005781fc8015e07ee005783018015e0bfe005781e08015e00b2005780998015e169a0057802b802f6124a00bd8373802f60ede00bd849f802f60d2600bd8345802f6164e00bd8813802f621fe00bd83b0802f613ae00bd870b802f612da00bd8390802f60d6a00bd8810802f602ea00bd80d2802f603f600bd80ce802f6039e00bd80f1802f6195600bd84ee802f6020200bd8351802f6029200bd8352802f6017a10228080c275c020307610080c16e402030b2f0080c15ac02030b8b0080c074c12bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xbd81fb802f600ae00bd8177802f60cda00bd8357802f60d6600bd8301802f60bfe00bd8669802f613ca00bd8263802f609ba00bd8666802f6096200bd8525802f609c600bd8249802f603fe00bd834e802f61b0e00bd8589802f6159a00bd8389802f6042200bd8526802f60d3200bd826f802f61d6200bd8370802f6064a00bd81a2802f61dea00bd83a2802f60d1e00bd8663802f6075e00bd812e802f619e600bd8345802f608da00bd809b802f600fe0a0a802cc17ec00b3092b002cc17d400b306a9002cc015c00b307a1002cc1acc00b305ff002cc0164017b09e5005ec12c4017b0493005ec1a74017b0699005ec1b84017b00bd0081c0ef402070cb70081c366402070c7f0081c0884020703290081c30c4020702450081c092c020707eb0081c386c02070c3b0081c229402070645064b402f60bea00bd82fd802f600ae00bd802c802f6098e00bd8258802f60bfe00bd8249802f600a600bd8354802f60d5e00bd8495802f60cda00bd84f2802f61b0e00bd8525802f60e2600bd8589802f6199a00bd8566802f615fa00bd826e802f6178e00bd8301802f60d2e00bd834d802f60e3200bd84c8802f619a600bd81fa802f607f200bd81fb802f605de00bd83d0802f60d6600bd805e8040e149a010387588040e1a2a010381e28040e10fe0103803f8040e02ce010380818047e027e011f81108047e0652011f86188047e0dba011f860f8047e12b6011f80a08047e193e011f81d78047e04c6) (ReplayFast.packedGroup 1 0x2f600b200bd81fa802f60bf600bd8495802f60d2e00bd834d802f60e3200bd84c8802f60bea00bd8354802f607f2))))
def a12 : List (Nat × Nat) := [(43,0x1e00cc06402e415c099), (44,0x7e83c01980b90570264102040), (94,0x7803301720ae04c82040e0040), (128,0xe807173811abc2e010007f83f41920b905702640e2054028013406e03001780a404c00e), (153,0x10007f83f41ce0da06482e415c099)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdad00aac3a8c02ab06a500aac0f8402ab0f9f00aa405460bea015183548054600ae015183d0805460bf6015183598054606520151861880546029201518122805460496015180a9805461852015181d78054604420151830180546028a015184108054600b2015180a78054607f2015181fb8054605de0151833680546079201518357805460bfe015181e0805460bd2015182f38054602a2015d80ae805861d46016183dd8058607c20161818380586050a016183ef80586101a016183da8058606260161818a8058605ee016181d48058607c601618325805861d4a016184508058607a60161812b805860ff6016180b08059e0d6a016783518059e0f4a016780c58059e02ce016d87cf8055202cf092b00b3c1a5c02cf069b00b3c1aa402cf06af00b3c1a7402cf0afd00b3c1a6402cf09b100b3c1b8402cf0d5f048c4058612560161834b805860d3601618354805860d5e016184b6805861b1a016183b0805861bee0161827d805860d3a016184d0805861b0e0161858f805860d9e0161834c80586154a016183708058612320161832a80586124a0161849380586138a0161829f805860186016180d180586036e009080aec24ac02bb069700aec1a6c02bb06a900aec0fe402bb03f700aec0bbc02bb066d00aec0f2402bb06af00aec1acc02bb063b00aec0be402bb07b700aec1f7c02bb07b500aec0f7c02bb064100aec176402bb028300aec0c7c02bb03d700aec3ac402bb015b00aec25b402bb0d8d00aec1d8402bb069d00aec268402bb0d8700aec1a6402bb06bf00aec1b8402bb091900aec303402bb092500aec249c02bb09c500aec030c02bb01a104ef4056e1256015b83548056e0d5e015b835a8056e0d46015b83528056e0b72015b80c58056e02aa015b858e8056e1342015b88708056e1506015b80d68131202ab018b00aac16e402ab09b900aac04b402ab10e908704054e0bf6015382fa8054e0d52015383598054e0bfe0153881d8054e192e015383228229202a305fb00a8c17d402a306a900a8c1acc02a3032900a8c088402a305ff00a8c30ec02a30e1b00a8c325c02a3064504524053e0bea014f83548053e07f2014f81fb8053e05de014f83d08053e0cda014f82fd8053e0d66014f82ff8053e077a014f86cd8053e19e6014f81108053e0652014f86188053e1ed6014f83f58053e048a014f81258053e1876014f870d8053e192e014f832282292028b005900a2c17d4028b06a900a2c0fe4028b03f700a2c015c028b02ef00a2c1e84028b03c900a2c17ec028b06b300a2c17fc028b00bd00a2c1d84028b096d00a2c1a8c028b014500a7c0ef4029f0d9b00a7c3a4419e5014583018051600ae014581e4805160bea01458354805160f42014581fc8051607ee014581778051600b20145805e805160ec2014584b6805160d6a014584eb8051613a6014581ec805160bf601458357805161bda014582ff805160782014581d380516029e0145849f80516095e01458242805160ece014580ba805160e42014480a7c015c029f03c900a7c17d4029f06a900a7c1e84029f03f900a7c0fdc029f02ef00a7c0164029f00bd00a7c17ec029f06b300a7c3af4029f03d900a7c1abc029f05ff00a7c0634029f015100a7c0ebc029f026f00a7c0994029f014f00a9c10c402a7040300a9c26cc0921015182fd805460bea01518354805460d5e015180c6805460c060151802b805460792015183d08054607f2015181fb8054605de0151802c80546017a015183b08054612da0151835a8054613ae015184e9805460d660151875e80546064a015181ec805460cda015182ff805460782015181d38054612b2015181ea805460292015180a7805460806015182488054609160151858a805460302015180a2805460342015180f1805460ffe015187cf805460b660e4480a7c17ec029f05f500a7c1aa4029f06af00a7c0634029f060300a7c1d84029f096d00a7c1ad4029f09d700a7c274c029f03c900a7c37b4029f03f900a7c0fdc029f03c100a7c0e9c029f017500a7c0534029f068b00a7c1a3c029f06e900a7c1b84029f01450569405360c06014d83b08053612da014d835a8053602ea014d82fd805360bea014d8354805360d5e014d80c6805360b72014d84eb8053607f2014d81fb8053605de014d83d0805360cda014d8359805360782014d87ce8053616e6014d800c80536025e014d86a0805362162014d8870805360af2014d80cd80536033a014d81f5805360b02014d8678805361242014d861280536047a014d8342805360006014d82858218a029305f500a4c1aa4029307a100a4c17ec029306b300a4c17fc0293022100a4c30c4183d014783b08051e12da0147835a8051e02ea014780c68051e0b72014780ce8051e0342014780e78051e03c6014785598051e1562014785368051e1bbe014785668051e0a96014785968215a028b05b900a2c19b4028b03c900a2c0fe4028b03f700a2c1d9c028b00f500a2c2c54028b0d3f00a2c073c028b01e300a2c06bc028b0d590515402f60bf600bd8495802f60d2e00bd834d802f60bea00bd8354802f60d5e00bd8359802f607ee00bd8301802f60bfe00bd81e0802f60d3a00bd84d0802f60d3200bd8370802f60d1e00bd8492802f6124e00bd870e802f60d1600bd8497802f6031a00bd8718802f6033a00bd80d0802f6034600bd8683802f6223600bd85b3802f6078a00bd812e83c4a00b305fb002cc24ac00b30697002cc1a6c00b30719002cc17d400b306a9002cc0fe400b303f7002cc015c00b302ef002cc0f2400b306af002cc1acc00b30603002cc17fc00b303f5002cc0164017b00bd00a2c047c028b096d00a2c1d84028b069d00a2c2684028b069900a2c1b84028b068f00a2c249c028b068b00a2c24bc028b014100a2c1b74028b0ebd00a2c048c028b074500a2c2494028b0e1d008140506042a014181098139202470345077a4047e0d6a011f810781a8a020703af0081c09940207025d0081c2d9c020701370081c01fc1a0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x151802c805460bf601518495805460d2e0151834d805460e320151802b80546029e015182fa805460d52015183d0805460cda015181e4805461bda01518348805460d5e015183598054607ee01518301805460bfe015181e0805460bc6015182f380546044201518194805461862015180a48054604c60151812d80546075e01518122805460496015180a9805461852015180a880556100e015583d6805561b4e015583f5805560ba6015582ea805560bae015580ae8055602aa015b84b68056e0ec2015b836e8056e0d3a015b858e8056e1342015b857e8056e163e015b84ad8056e0d32015b84ce8056e0dc2015b88948056e0d1e015b80cf8056e034e015b84978056e1686093080aac208402ab092b00aac1aa402ab03f900aac0fdc02ab02ef00aac19b402ab03c900aac1abc02ab06b300aac1a8c02ab015b00aac0c7c02ab015500b0c0be402c302f700b0c1a7402c309a100b0c3a8c02c30ea500b0c1a6402c3080b00b0c31b402c306e100b0c246402c303ef00b0c0dfc02c3092500b0c249c02c300c300b0c37fc0d49015b83548056e07f2015b81fb8056e05de015b81e48056e0d5e015b83598056e07ae015b87588056e0626015b80ad8058607be07de80aac1ad402ab06a900aac0fe402ab03f700aac0bbc02ab066d00aac1abc02ab06b300aac0c7c02ab015500b0c0be402c302f700b0c20ac02c3082900b0c3a8c02c30381060e40576225a015d818a81f7a02ab031f00aac0be402ab) (ReplayFast.packedGroup 0 0x546028a))))
def a13 : List (Nat × Nat) := [(44,0x3c01980b90570264102040), (94,0x1ac01c20d405c82b813208404001c4090040), (129,0x2e8038414209904801c409e04d01b80c005e029), (143,0x76b07e03e0102071), (145,0x4001c20d40678324140099), (160,0x3f01f00c004081c40c2040), (162,0xfc07803841980b905702640e2040), (163,0x1ac4aa817107c02000fa071027811407003701800bc052026), (164,0x7803401920b90570280132091), (166,0x6b12e803781920b904c824010007d03880c005e029), (167,0x1e00c905c82b8132031), (168,0xfc07803301720ae04c82440e2040), (169,0xd806803241720ae04c825811c087), (174,0x3e01e00ef07203601a00cf06482a011004f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3834d8000e0e320003802b8000e029e000382fa8000e0d52000381fc8000e07ee000381778000e0f42000381e48000e0d5e000383598000e0c06000382ff8000e000600b184b6802c60ec200b1834e802c6163a00b184d0802c615fa00b1858f802c6017a00b1834c802c602aa00b184ce802c60dba00b18370802c6065200b180a4802c604c600b184ad802c60d1e00b18492802c6075e00b18345802c6125e00b185b2802c620ca00b180d382242000701450001c0164000705fb0001c24ac000706970001c1a6c000700570001c053c000705f50001c1aa4000703f90001c0fdc000702ef0001c1e840007066d0001c0f24000706af0001c1acc000706030001c17fc000703c10001c1ad4000700030058c1a7401630b1d0058c2684016306990058c1b840163068f0058c2494016309270058c27140163068b0058c24bc0163018d0058c435c01630b5d0058c05d4016310650058c1a1c01630bf10058c0674016301a10058c068c01630c530058c0fac016301ad0058c0f14016300c30058c1a94016309190058c0df41e0d000383018000e0d6a000380a28000e00b20003802b8000e029e000382fa8000e0d52000383d08000e0cda000382fd8000e0d5e000383598000e07ee000382ff8000e0ec2000384eb8000e000600b18110802c6065200b18618802c6029200b18131802c60162014781d78051e1372014780968051e028e014b80d38052e1572014b84f88052e1a96014b86398111a028f0daf00a3c1c84028f0b1500a3c2d1c0921000384eb8000e0ec2000383018000e0d6a000382fa8000e0d52000383368000e0bf6000383578000e07ee000382ff8000e0006014786d78051e0e420147858a8051e0922014782058051e025e0b468001c180c000706b50001c051c000705ff0001c17d4000705fb0001c0f04000705e30001c179c0007019b0001c0674000701a10001c073c0007014b0001c1a2c0007092f0001c3e7400070b730001c05d40007014d0001c000c02a3053704364053613ae014d83b0805360bea014d83548053607f2014d81fb8053605de014d83d0805360bf6014d8357805361bda014d835980536029a0151849f805460986015180c6805460ece015184c1805461986015181d780546078a0f1280a6c17d4029b06a900a6c0fdc029b03c100a6c05d4029b110f00a6c0fe4029b02ef00a6c17ec029b06b300a6c3a9c029b07a100a6c30dc029b05ff00a6c3e34029b068500a6c08dc029b103b00a6c0ecc029b08a500a6c191c029b0d3700a6c3094029b01b104904052e0d52014b86f68052e0d22014b83468052e13aa014b85ac8052e13ae014b84e98052e0ec2014b83578052e0d1e014b83738052e0dd2014b83708052e031a014b857b8052e184e014b87aa8052e1a9a014b848d8052e0296014d87ce8053616e6014d85d2805361c8a014d81e2805360196014d81db805360d4a014d81be80aea0297069100a5c1b8c029709c300a5c276c0297085700a5c0f14029700cb00a5c0edc029706a500a5c0df40575014784eb8051e0ec2014782fa8051e0d52014783368051e0792014782fd8051e1bda014783488051e0d1a014783578051e07f2014781fb8051e0bfe014780a38052e0dc2014b857b8052e184e014b85698052e0e42014b858a8052e0336014b80ce8052e0342014b80e78052e0296014d8373805360dd2014d83b6805360192014d8371805361386014d80ba805361956014d86838053610ae014d83f88053617ea014d85228053616c2014d803b826da019309d70064c1d8401930f9d0064c2d9c019300c905d24052e0bea014b83548052e07f2014b81fb8052e05de014b82fd8052e0d5e014b83598052e0bfe014b83458052e125e014b87ce8052e16e6014b85b38052e1306014b81d78052e193a014b80228052e1372014b85b28052e1d7a014b81a782562028f068f00a3c2494028f092700a3c1a2c028f092f00a3c0634028f0b7300a3c2d9c028f017500a3c04bc028f0d0700a3c068410a10145802c8051600ae014580a7805160bea014583548051607f2014581fb8051605de014583d0805160cda014581e4805160bf601458357805161bda01458301805160bfe014581e080516028a014784108051e02a2014787018051e02aa0147835a8051e0d46014780ad8051e0ec2014784eb8051e1372014780a68051e0296014783708051e0d1e014784928051e124e014784e28051e0d16014784978051e2162014787ce8051a029709d700a5c1d840297069100a5c1aa4029703f900a5c0fdc02970af700a5c2e6402970ad300a5c306c0297072100a5c27c402970d5d00a5c052c02c3019d00b0c069c02c301cf00b0c078c02c30c9d00b0c21e402c3068b00b0c1b8c02c30b9100b0c1ba402c30cab06ac4053613ae014d83b0805360c06014d835a805360b72014d82fa805360d52014d81fc8053607ee014d8177805360f42014d81e4805360bf6014d8357805360d66014d875380536029a016183708058615ee016185cc8058615a60161860d805860e42016184f8805861aba016180a58058603f6016180d3805861502016181d78058610f2016182b2805861e26016185c8805861236016181e280586132e0161816881a92029b05ff00a6c1a3c029b092500a6c1a2c029b014d04974056e1256015b83548056e0d5e015b83598056e0d3a015b84d08056e0d32015b80c08056e0dc2015b85238056e0d1e015b84928056e124e015b84e28056e0032015b83458056e1bfa015b81e28056e0186015b80648056e0196015b848c8056e16ce015b83528056e1d4e113280aac17ec02ab092b00aac1a5c02ab069b00aac1c6402ab05f500aac1aa402ab06af00aac1acc02ab05ff00aac25b402ab0d8d00aac1d8402ab06dd00aac1a7402ab09a100aac2bf402ab0b1f00aac256c02ab069900aac1b8402ab0a4700aac1a3c02ab092500aac249c02ab001900aac3f6402ab068b00aac24bc02ab0d6d00aac2d9402ab03c500aac032402ab0b6700aac09641c25) (ReplayFast.packedGroup 3 0x8382ff8020e0926008386668020e098e008385e38020e0d2e0083834d8020e0d5e008381d78020e016200838041802f600fe00bd85e6802f6148e00bd812d802f604de00bd8236802f61ac604de8058c27940163069d0058c1a64016305fb0058c17fc016304930058c17d4016304c70058c014c016306a90058c1abc01630a4b0058c24ac01630d870058c1c4c01630b130058c333401630acd0058c1a5c0163069b0058c1c64016309910058c1acc016306030058c178c016305e70058c21fc01630a0b0058c215c016303c50058c030c016300cb0058c11b4016303b70058c246401630a4d0058c3a9c0163025d0058c0aec016311330058c0df410410003802c8000e0bf6000384958000e0d2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x458357801160d66004582368011616720045863a80116149a0045875880116193a00458022802f609be00bd8226802f6064a00bd81a2802f61db600bd84a7802f6122200bd867d8138a016305fb0058c17d4016306a90058c1acc0163032900a44020e13ca0083834e8020e0d32008382fa8020e0d52008382fd8020e12560083857e8020e1626) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x458345801160bea004583548011612560045857e80116098e004585e3801160c060045834b801160d360045838c801161322004586698011607f2004581fb8011605de) (ReplayFast.packedGroup 0 0x1160bf6004582078011613ca0045834e801160d3200458370801160d1e))))))
def a14 : List (Nat × Nat) := [(1,0x3c01980b905702640e2040), (34,0xbf05f01e00c905c828013c09904802000e006b026810005e021), (65,0x1e00e406a02e4142099038010006002f), (88,0x3c01920b90570280132091), (100,0x1ac4ba012e04f01b80c803701800bc01c004)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x558354801560d5e005586f6801560d22005583468015616b2005587aa8015607ee0055837480156091a005583c28015608d600558345801560092005585ae80156144e00558335801560d0e0055802a802ce01ba00b3861782602010b05f50042c17ec010b06a90042c37b4010b11530042c02c4010b09e50042c2f1c010b014f0042c19b4010b03c90042c1abc010b03f70042c17fc010b03c10042c017c010b06930042c1a5c010b09a10042c361c010b0b130042c1a6c010b07190042c25c4010b09730042c020c010b0eb50042c035c010b06c30042c0374010b00e90042c1c4c010b09930042c0114010b06e90042c1234010b07850042c11ac010b068b0042c2cf4010b00490042c2d74010b09810042c1a1c185d005f83548017e1bda005f88a98017e0d5e005f83598017e07ee005f83478017e124e005f84e28017e0d16005f84978017e16e6005f87a58017e16ce005f800a8017e170a005f83bd8017e1652005f85c18017e01ba005f80748017e16ba005f88378017e1b4a005f83438017e12de005f84218017e185e005f828e81d0200b30057002cc02c400b30003002cc053c00b305f5002cc1aa400b303f9002cc0fdc00b302ef002cc1e8400b3066d002cc17ec00b306af002cc1acc00b30603002cc17fc00b303c1002cc17a400b305e7002cc30dc00b30ea7002cc3c4c00b310d9002cc016400bf00e9002fc021400bf00a1002fc02cc00bf005f005ec02f4018706930061c1a3c018709c50061c24bc01870ab30061c024c018700d70061c3014018703f50061c048c01870fef0061c381c0187091d0061c38e4018702d10061c1a84018709290061c2e9c213d009382fd8024e0bea009383548024e0d660093861b8024e0782009382a08024e0ac6009380498030e125200c381d28030e16b607c2805ec017c017b05e7005ec17a4017b03c1005ec17ec017b05f5005ec17fc017b06a9005ec015c017b066d005ec1e84017b014f005ec000c017b00b1005ec1acc017b03f9005ec0fdc017b02ef005ec3c4c017b0ea7005ec30dc017b10d9005ec0164017b00e9005ec2794017b0bc7005ec37b4017b0691005ec1a34017b06af005ec180c017b0697005ec361c017b0b13005ec1a6c017b06a1005ec1c64017b0971005ec25cc017b0cd3005ec3ad4017b06c3005ec264c017b0713005ec2d64017b0f55005ec01a4017b0077005ec020c017b072d005ec035c017b0569005ec01fc017b0445005ec06b4017b02d105264020e0bea008383548020e07f2008381fb8020e05de008382fd8020e0d66008383018020e07ea008380918383a00ff0541003fc15a400ff0db9003fc270c16c90077866a8374a00d30e0d0034c28f400d3056b006b4017e0bce005f82f48017e0782005f82fd8017e0bea005f82ff8017e0d52005f802b8017e0cda005f83d08017e029e005f80018017e0162005f83598017e07f2005f81fb8017e05de005f87898017e1d4e005f861b8017e21b2005f802c8017e00fe005f84f28017e178e005f83578017e1bda005f84938017e0dd2005f823e8017e091a005f820f8017e099a005f83c28017e1c0a005f83498017e0d16005f85ae8017e0d2e005f83438017e0d36005f86178017e0e32005f84c78017e00a2005f864d8017e0dba005f86e98017e0c320eda802cc279400b306a9002cc1abc00b30ded002cc0fe400b303f7002cc016400bf0927002fc1ba400bf047d002fc123400bf041f002fc133400bf04d7002fc1e1400bf0693002fc1a2c00bf0b5d002fc03dc00bf0eb5002fc006400bf0d87002fc1a1c00bf06c3002fc300c00bf0c2f002fc1c4c00bf0d7f002fc360400bf0a11002fc01dc0e810059840a801660d5e005986f6801660d66005981fb80166008a00598349801660d1e005984e2801660d1600598497801661b4a0059847c8016616e6005981db801660a620059800c801661a06005985458016616ba0059860180166032600598343801661b22005985268016605a2005984948016615da005982b180166142a0059839b8016600b2005f85ba8017e185e005f83b38017e0aee005f87408017e1d6a005f836181d8a00b3039d002cc2dcc00b309b7002cc225c00b30863002cc326c00b30069002cc089400b30ab1035e4011613ca004585e3801160d2200458346801160d2e004586c38011616260045834d801160e32004584b88011612e60045875a801160d86004584c9801160e26004585ac801161eaa0045843f8011610920045802e8011613860045802f8011616ba004586bf801160d0e0045803b80116185e07408001c015c0007014f0001c17d4000706a90001c0fe4000703f70001c0bbc000707a10001c19b4000705fb0001c1abc000706b30001c180c000705ff0001c24ac000706970001c1a6c000707190001c2644000700030022c2794008b04c70022c3334008b04b10022c292c008b04930022c361c008b0b130022c2b34008b07130022c020c008b00b10022c103c008b0045002cc340c00b30a8b002cc282c00b30a4d002cc0f1400b30e370236401160bf6004582fa801160d5200458357801160006004584f28011600ae004583368011607f2004581fb8011605de004580a7801160962004580418011601620045883f80116081e004584958011616260045866680116159a0045857e801160bfe004582498011609ba0045826380116178e00458301801160d2e0045834d801160e32004584c88011619a60045802c801160f4200458359801160bd6004580f88011600fe00458042801160166004580e48011603be00458655801161afe004584c780116008a00bd8789802f6017a00c3826f8030e12b600c386848030e18ea00c382268030e149a00c386e98030e05a200c386778030e09b200c386858138a017b05fb005ec17d4017b06a9005ec1acc017b03f9005ec0fdc017b02ef005ec1e84017b0f13005ec3a9c017b04c7005ec180c017b0325005ec0d14017b0123005ec253c017b081b005ec138c017b02d1005ec342c09b1) (ReplayFast.packedGroup 3 0xb382fa802ce0d5200b381fc802ce07ee00b38177802ce0cda00b38359802ce0c0600b382f6802ce0bd200b381fa802ce010600b38091802ce0e3200b384a3802ce1fde00b38802802ce19da00b3809983a3a00ab05f5002ac17ec00ab06a9002ac37b400ab1153002ac02c400ab0bc7002ac1a7c00ab09e5002ac053c00ab066d002ac0f2400ab0691002ac1a3400ab06af002ac180c00ab05ff002ac1a5c00ab09a1002ac361c00ab0b13002ac2bf400ab069b002ac1a8400ab0719002ac25c400ab0973002ac334c00ab0083002ac3ad400ab06c3002ac1c4c00ab0993002ac2d6400ab0f55002ac0154016700450059c03a40167066b0059c3d2c01670f2f0059c1b8c016709c30059c041c0db9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x85000ac159c002b0569000ac158c002b0055000ac1a4c002b0929000ac1a3c002b0927000ac2714002b068b000ac24c4002b0b73000ac3d2c002b0b67000ac2d94002b00150059c02cc017b0a27005ec19ac017b0111005ec044c017b00dd005ec038c017b0843005ec2164017b039d005ec0ea4103900b382fd802ce0bfe00b38058802ce102a) (ReplayFast.packedGroup 1 0xac000c002b0057000ac053c002b05fb000ac17d4002b06a9000ac1abc002b0ded000ac1acc002b05ff000ac17ac002b05e7000ac02c4002b0059000ac454c002b))))
def a15 : List (Nat × Nat) := [(1,0x1e00cc05c82b8132040), (10,0x7803301720ae05002640e002f), (34,0x1974c6c1c509703c01c80ae05402400e004f01f00dc06002f), (47,0x31a030016c0ae054027812004101e00e006002f), (52,0x1cfc2800fc07c03c018007002080f8070030), (59,0x6b032e83f41a80cc050027c13a099), (63,0x18d816c0ae05402700ec06e02080f807a03801b80c005e00e), (65,0x37683c01920b90500264102041), (73,0x65c09b03781720a004f826410804101f00f406e026)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6df0088c1a5c02230b5b0088c1a6c022307c30088c4194022303a50088c08e4022301a10088c068c022311110088c3a9402230a8b0088c326c02230cef0088c252c09a9010782fd8041e0782010782fa8041e0bfe010783018041e0d52010783578041e031a010780618041e01ae010784938041e138a010785458041e0342010780508041e1c62010780498041e0d3606968061c069401870e2d0061c38c4018706930061c1a6c0d2d00b9800c802e6031a00b98335802e613e600b9806e802e6021a067e8042c17d4010b06a90042c0fdc010b03f90042c03d4010b00f70042c1d9c010b00570042c1e84010b02ef0042c000c010b00550042c02c4010b00150042c053c010b05fb0042c1abc010b0ded0042c180c010b05ff0042c0f04010b09250042c1b9c010b093f0042c1a4c010b068b0042c24bc010b06970042c2dcc010b069b0042c1c64010b00830042c0214017300b90061c1ad4018700b30061c032c0187066b0061c030c020f00e50083c0694020f0bbf0083c39ec020f0c0d0083c2d74020f0687087a4032e16e600cb864d8032e00a200cb84dc801da0187066b0061c0374130500bd838c802f600b206dc805cc1c640173096d005cc3e4401730059036e402ce0d6a00b38351802ce0ad600b380c0802ce01ae00b380d282982010b06930042c1a5c010b069b0042c1c64010b00830042c17d4010b06a90042c1d9c010b05fb0042c1acc010b03f90042c0fdc010b02ef0042c1e84010b0f130042c3a9c010b0c6f0042c1abc010b06030042c0d14010b01230042c2564010b0c910042c206c010b03d50042c0b44010b06df0042c23c4010b00e50042c0694010b01cd0042c0784010b0e310042c3034010b099d0042c4174010b06b50042c16e41a09005582fd801560bea00558354801561bda0055835980156078a005587898454a002b0003000ac17d4002b06a9000ac0fe4002b03f7000ac015c002b02ef000ac1e84002b05fb000ac37b4002b06b3000ac005400ab04b7002ac0154010b00850059c0f1401670f1308a940216002a0085802b80216000600858492802160d260085834b802160d360085838c80216096e0085802a802160106008582fa802160d52008582fd8021613ca008586f6802161886008580a780216078200858058802160812008585e780216087a008581fb8021607f20085807b802160d5e008584c5802161632008586ed802160cda008586c3802160d420085807a802160dce0085834580216178e00858177802160d66008583018021600b20085836e80216064a008581a2802161d7a008584ac80216129e008581a480216147a008586e9802160ad6008587a5840a200b30051002cc256c00b30985033540156124a00558349801560d2e0055834d801560e32005584f2801560bea00558354801560cda005586c3801560d42005581fb8015607f20055807b801560bf6005586f6801560dce00558345801560c0600558260801561886005582ff801560912005585e380156029e0055835780156075e0055802a8016600b20085806e802161306008585b98021604c60085813780216087a0085825e802160ad20e96802ac091400ab0925002ac1a4c00ab0697002ac1a6c00ab0719002ac17ec00ab05f5002ac1aa400ab0ded002ac1b9c00ab068b002ac310c00ab09e5002ac180c00ab03c1002ac0e9c00ab03c5002ac2c2400ab1153002ac2c3c00ab025b002ac097400ab0b89002ac102400ab0e0f05e740056178e001580018005600ae001580a7800560bea001583548005607f2001581fb8005605de00158336800560bf6001586f6800560d2200158346800560d5e0015835980056002a0055802a80216078a0085805c8021616160085858480216156a008588a9802161b52008585878021608fa0085820f80216099a00858345802160d260085812d8021604ba0085812c802162266008585ac8021601ee0085807a8021616ca008585b9802160d2e008587aa8021609a2008581fa802160d36008584ad83f6200ab03af002ac279400ab0bc7002ac053c00ab05f5002ac1aa400ab066d002ac0f2400ab05fb002ac1abc00ab0ded002ac180c00ab05ff002ac0154010b06970042c2684010b0d870042c2bf4010b069b0042c1a84010b07190042c334c010b00590042c0374010b00e90042c05a4010b007d0042c09bc010b0e0f0042c1b74010b0c9f0042c256c010b0b7f0042c372412ad007d834b801f60d36007d838c801f6178e007d84b8801f61d6a007d8361801f61326007d84b9801f613ca007d8354801f61626007d81fb801f6008a007d8374801f6091a007d83c2801f60d16007d84c1801f616ba007d8343830ba00b303af002cc053c00b305f5002cc1aa400b303f9002cc0fdc00b302ef002cc19b400b305fb002cc37b400b30691002cc1acc00b30603002cc17fc00b303c1002cc17b400b305e9002cc179c00b300d9002cc19ac00b30069002cc0fd400b30fe9002cc383c00b30eb1002cc345400b3025d002cc099400b30745002cc22bc00b30829002cc431c00b30815002cc04cc1d1d005581d780156029e005582fa801560d52005583d0801560cda005581e4801560c06005582ff801560bf6005581e0801560bda005582f4801560d2600558347801560d160055802a8016601b200598335801660ace005982b4801660ac6005981fa801661262005985b2801661252005981318016604ca0059840a801661c1e0059838c80166128e005987f780166200a005986768016602660e8e802ac17fc00ab068f002ac24bc00ab068b002ac17d400ab0927002ac271400ab03af002ac17ec00ab06a9002ac1abc00ab06b3002ac0fdc00ab03c1002ac037400ab00e3002ac039400ab00e9002ac03ac00ab0e2d002ac2acc00ab0ab1002ac23e400ab097f002ac3bec00ab007d002ac065c00ab0113002ac064c00ab0531002ac1d8c00ab0b5d002ac1c6400ab0687002ac267c00ab0b23002ac30bc00ab0acf002ac260c00ab0b67002ac096c16e5) (ReplayFast.packedGroup 3 0x111876d804461036011181c28044605ee0111811c8209a020f00cb0083c0d14192100fd82fd803f60bea00fd8354803f60d5e00fd80c6803f6024e00fd802a803f61bda00fd8348803f60d1a00fd8301803f60bfe00fd81e0803f6018600fd806b803f60ad600fd8083803f60ad200fd85b9803f60f0a00fd8524803f60d1600fd84e1803f60d1e00fd807e804460d260111835a804460832011184b6804460ec200768083c0154020f05fb0083c0f04020f05f50083c17fc020f06030083c1aa4020f06af0083c0634020f00c30083c035c020f056b0083c1504020f072d0083c1acc020f0ea70083c30dc020f0c6f0083c37b4020f03f70083c17ac020f00b90083c0144020f01070088c1a4c0223))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xded007ec1a4401fb06b3007ec17fc01fb03c1007ec03f4028b092f00a2c1b8c028b068f00a2c2dcc028b069300a2c02e4028b005100a2c326c028b010700a2c0444028b04a300a2c15ac028b01810514404460bf6011182fa804460d52011183598044607f2011181fb8044605de011183d0804461e2601118753804460c06011181a2804460246) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5fb007ec17d401fb06a9007ec1abc01fb0085007ec063401fb0127007ec015c01fb07a1007ec0fe401fb03f7007ec0bbc01fb0003007ec015401fb00b1007ec053c01fb) (ReplayFast.packedGroup 0 0x7ec005401fb))))))
def a16 : List (Nat × Nat) := [(10,0x1e00cc05c82b8132070), (42,0x6a02e415c0a004c821008203f), (44,0xe046af2aa030010006102a013c09a04502080f8060011), (62,0x65d31b04b82200f007202d815c0a804801c009e04d01f00c005e020), (66,0xf006602e415c0a004f826409a02e), (89,0x76b07e03e0180080038813c09a04101f00e0060029), (92,0x6002000e204f026811408203e01800bc040011), (94,0xe046af2aa038018008002a013c09a04502080f8060011), (97,0x5041f00b605702a010808003881b809e04d01f00e0060029), (101,0x32e97401fa0e006a033014009f04c8240082021), (126,0xf006602e415c0a004f826410004d), (131,0x65d2e803f41a80cf066032414009f04c8240082021), (136,0xfc07803841920b9050027c13a099)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8585b380216124e0085804281a4a012305f50048c1aa4012303f70048c0fe4012300f70048c17ec012306af0048c0634012303af0048c180c012301030048c45742269008584b6802160d2e0085834d802161672008587c880216007a0bcc8024c17d4009306a90024c0fdc009303f90024c03d4009305fb0024c1abc009300190024c06340093012f0024c180c009302170024c1ad40093096d0024c385c009303f50024c053c0093066d0024c37b4009305ff0024c1a2c0093068f0024c1ba4009306930024c270c00930a8b0024c1a5c00930d870024c06840093069b0024c1a8400930d8d0024c38340093010107f44005e002a001780018005e00ae001780a78005e0bea001783548005e07f2001781fb8005e05de001783d08005e0bf6001783578005e0d66001783018005e01620017802a8005e010a001780488005e002e004981fa80126042e0049810d80126010600498091801260e320049823b80126097e00498269801261c0200498278801260d360049857080126009200a180c6802860d2e00a1889a802860d2600a188ae802860d1e068a800bc17d4002f06a9000bc1e84002f03f9000bc0fdc002f02ef000bc0154002f05fb000bc37b4002f0691000bc1a34002f06af000bc180c002f05ff000bc0f04002f00170050c2dcc014307850050c29140143068b0050c270c0143068f0050c1b9c014301390050c1a4c0143018d0050c007c01430d070050c1054014306970050c2894014301a10050c30340143069b0050c05ac1f11001782fa8005e0d52001783d08005e07f2001781fb8005e05de0017802a8005e0bf6001783578005e1bda001783018005e0bfe001781e08005e025e001780508005e124a001783738005e0d26001783458005e0d2e001787a58005e16ce0017834d8005e0cd60017800b8041e01ba010780d28041e1086010786d78041e01fa010780c48041e030a010784ee8041e1f12010783628041e021a088c807ec069401fb00c3007ec2d1c097100a182fd802860bea00a18354802860d5e00a18097802860f4200a181fc8028607ee00a181778028600aa00a186f6802860d2200a18346802860d6600a18301802860bfe00a181e080286031a00a180498028600a600a1805c80286018600a1879780286009200a1806b8028608ee00a182b580286064a00a181a2802861d7a00a184a7811ea00a706a90029c1abc00a700190029c133c00a704750029c014c0143004905134024e0d52009383578024e031a009386f68024e02ea0093868d8024e1526009380d28024e033a009382a58024e0cd6009385ed83d2a012305f50048c1aa4012307a10048c0fe4012303f70048c0bbc012300550048c02c40123014f0048c0f24012305fb0048c37b4012306910048c1abc012305ff0048c24bc012306e30048c1a3c012306e70048c1ba401230b730048c3d2c012306930048c0634012300190048c04bc012306970048c1a6c012307190048c020c0123066b0048c301c012300b90048c03a4012301a50048c141c01230bc10048c268401230daf0713402160bea008583548021600ae008583d08021607f2008581fb8021605de008580018021600aa0085805880216002a008580a7802160792008582fd802161bda00858348802160d5e00858359802160c06008582ff802161d4e0085804280246133e0091838c802460106009180488024e1342009383b08024e12da0093835a8024e012600a18243802860dc600a1820280286025e00a18050803f60cd600fd806e803f601d200fd80d2844f2014300850050c17fc014300570050c02c4014300930050c1014014305fb0050c17d4014306a90050c37b4014306910050c1b8c014307a10050c053c014300030050c0054014303f90050c0fdc014302ef0050c0154014306b30050c3a9c014303c90050c267c014307190050c020c014300910050c0144014301070050c326c01430111024d4024e0c060093802b8024e0792009380428024e0bea009383548024e0f42009380a78024e00060093800a8024e0162009381fc8024e07ee009381778024e00aa009382fd8024e0d66009387538024e133e0093838c8024e0106009380488024e1342009383b08024e12da0093835a8024e0d5e009381e08024e012600a18097802861c0a00a182038028600a601388049c180c012703c90049c17d4012706a90049c1e84012703f90049c0fdc012702ef0049c0154012705fb0049c1acc01270ea70049c0244012709a10049c1d840127096d0049c1ad4012701750049c275c01270f130049c1abc01270ded0049c0f04012700930050c1b9c0143068b0050c028401fb018b007ec1c8401fb04bb007ec167401fb059b007ec0b4401fb0de5007ec1cb4095900a18301802860d6a00a182fa802860d5200a181fc8028607ee00a18177802860bf600a18359802861a3600a1854980286034a00a182b5802860cd600a1808381a8a012706030049c1ad4012701750049c17d4012706a90049c0fe4012703f70049c0bbc012705fb0049c1abc01270ded0049c1acc012705ff0049c063401270d1b0049c2a4c012701a50049c06740127054b0049c15ac0127066b0049c2f6c012701070351402460bf6009182fa802460d5200918357802460bfe009181e0802460d260091834780246124a0091849380246138a0091834580246125e009180c68024616e6009187168024615160091806b80246014200928042c17ec010b05f50042c1aa4010b06b30042c0fe4010b03f70042c015c010b02ef0042c1e84010b0f130042c3a9c010b00030042c0154010b00b10042c0054010b0bfd0042c1abc010b06030042c17fc010b03c10042c02140123018d0048c03f4012303f50048c085c0123021b0048c082c012300830048c048c012304170048c13dc012304f90048c1c64012304d30048c1284012302d10048c1a6c012300530048c2a2c012304db0048c1a5c012300a10048c14fc01230c990048c0244028b03a500a2c1624028b03eb00a2c30940db1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x569039d4017e0436005f810b8017e0bea005f82fd8017e0d52005f86f68017e22a6005f81d78017e0d5e005f83018017e0782005f83738017e097e005f825c8017e0d16005f81328017e026e005f821f8017e01ba005f82b481cea009305f50024c1aa4009300150024c17ec009300030024c385c0093021b0024c085c009300170024c015c0093014f0024c0f24009306030024c17fc009303c10024c012400bf09a1002fc13c400bf0693002fc099400bf005f0042c15a408a9004982fd801260bea00498354801260d5e004980c6801260c060049810b801260d6a0049870b801260436004986f68012622a6004981d780126029e004981fc8012607ee0049807b8012601ea00498024802160122) (ReplayFast.packedGroup 2 0x24c17d4009300030024c17ec009306a90024c37b4009311530024c005c009303af0024c0054009300570024c053c009306910024c1a34009306af0024c180c009303c10024c085c0093005f0024c0124010b09bf0042c1e14010b0e010042c2914010b04010042c341c010b02650042c2d64010b00e90042c1b54010b))))
def a17 : List (Nat × Nat) := [(11,0x1e00cc05c82b8140099), (36,0xf006602e415c09e04c8240102029), (41,0x3e01980c005b0278100078037013008203e01800bc052011), (73,0x1800b6054027812008003c81c40a004101f00c005e029), (126,0x14107c033016c0ae0540210100071037014009e03e01c00c005c029)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9181a2802461dea00918789802461afa0091816a8206a010b092f0042c1a3c010b06930042c1264010b04970042c2c9c010b10270042c085c010b0eb50042c1d84010b07210717401760792005d84d4801761f3a0b268029c069400a701690029c17ec00a705f50029c1aa400a706af0029c37b400a706b30029c0fe400a703f70029c180c00a705ff0029c0f0400a703af0029c096c00a7025d0029c096400a70e030029c003c00a703c90029c194c00a700f10029c442c00a707190029c383c00a70d210029c006400a70e290029c38540939001980c2800660226001984ce8006617d60019835a80066027a087a8007c1aa4001f0e030007c0694001f01690007c1a44001f068d0007c0fdc001f00150007c003c0033068b000cc1a3c00330693000cc1a5c0033069b000cc1c6400330e0f000cc36bc003300190029c292400a70053002ec104c00bb09a1002ec2ae400bb09f106394014e0d36005380d28014e02d2005387188014e181a005380c48014e02260053881981ca2003300190029c0fdc00a701a50029c36bc00a706970029c1a6c00a701690029c037400a708430029c012400a70053002ec38c400bb0c0d002ec042c00bb0189002ec044c00bb065f06c54014e08aa005384d08014e1a36005383b08014e13ae07208024c05a4009300dd0024c0fdc00930b490024c2684009309b90024c2ae4009309f10639400660d2e0019834d80066034a001980b480066022e0019808a800661a36001987188006609e20019822a8006618e609a08007c1aa4001f0e030007c0694001f01690007c0374001f03f70007c2dcc001f0b650007c003c00330117000cc045400330a89000cc346c003306b5000cc457400330f91000cc086c0033089104cf4003e01ba000f84b78003e039a000f80d28003e01ca000f83548003e07ee000f85a48003e1086000f88378003e133e000f80078006617620019838c80066187a001987c8800661c1e0019835a800661b5e0019873d8006602ea0019868d80066177e0019845f80066030a0ed8800ac380c002b0169000ac0374002b03f7000ac24bc002b06e3000ac1a3c002b0b73000ac2d94002b0693000ac1a5c002b069b000ac1c64002b0e0f000ac005400330b49000cc26840033049b000cc2ae4003309f1081940056125e00158347800560d260015834b8005602d20015806e80056022a001585448005620660b6e8001c17ec000705f50001c1aa400070ded0001c1a44000706af0001c1acc000703f70001c180c000705ff0001c0f04000700570001c0f24000707a10001c053c00070003000ac005400330017000cc0ebc00330245000cc09240033024b000cc01240033025b000cc097400330259000cc380c00330091000cc017c003300dd000cc02140033018d000cc024c00330053000cc24bc003306e3000cc1ba400330b73000cc2d940033005d000cc006401430b490050c210c01430bc105d840216124a00858373802160d260085834580216125e0085834b8021616e60085834d80216010a00a1870781c62012700e90049c0634012700530049c21fc012706e30049c006416e5009183548024607f2009181fb8024605de00918753802460f420091861b80246078a00918584802460fda0091812a8024616aa009187528024605f60091844480246104e0091832382292009300170024c0ebc009300150024c000c009300570024c053c009303c90024c17ec009305f50024c1aa400930ded0024c1a44009306af0024c0fdc009306030024c17fc009303c10024c0e9c009311530024c01240123092f0048c1b8c0123068f0048c1b9c01230b670048c1a4c012306970048c1a6c012307190048c024401270b730049c024c0143066b0050c1cec01430e0f0050c15a40143026505b24024e025e0093800f8024e031a0093806e8024e01c6009380748024e20de009384218024e108e009385988024e1cf2009387118024e1b8a009382888024e10fa0093828e81bea012305ff0048c01240123092f0048c1a3c012306930048c1a5c0123069b0048c1c64012305fb0048c17d4012306a90048c37b4012306e70048c1abc012306910048c1b8c01230b670048c007c012300150048c0634012306e90048c000c012311530048c005c0123024b0048c0914012303af0048c015c0123014f0048c1e84012306b30048c0fe4012303f70048c180c012303c10048c0ca401230c310048c098c0123026f0048c054c01230b650048c017c01230e0f0048c15a4012301690048c289c01230b870048c2e0c0123005d0048c2d74012306870048c30bc012306850048c2c4c012300f90048c26e401230adb0048c04b42065004982fa801260006004982fd801260d52004986f68012622a60049800b80126075e0049800a8012600ae004980a7801260f42004981e4801260d5e00498359801260c06004982ff801260782004980248024604c6009181378024600be009180b48024600a6009180c4802460242009180c680246030a0091808980246124a00918373802461b2200918349802460d160091834b802461b16009185b2802461fe21032802fc19ac00bf073b002fc085c00bf021b002fc15a408ad005383548014e034a005387168014e0d260053834b8014e0d360053838c8014e1c1e005380618014e1342005383b08014e1372005384b68014e025a005385a381ad2009305f50024c000c009305fb0024c1aa400930ded0024c454c009300170024c0ebc009300150024c015c0093014f0024c1e84009306af0024c1acc009303f70024c180c009305ff0024c0f04009300490029c19ac00a700e90029c017c00a7012f0029c021400a7018d0029c024c00a700b9002940216025e008583548021607ee008580d2802161b5e0085806e80216124a0085807e802160d26008580c480216030a0085808b802160d2e008584ee8021610860085834d802160d8a00858086802161f12088c802fc1a4400bf068d002fc2dcc00bf0785002fc291400bf068b002fc341c0dcd) (ReplayFast.packedGroup 3 0x93838c8024e1322009380018024e0bf6009383578024e0d66009381fc8024e0c06009383098024e1e26009381ed8024e05aa009385528024e1fd2009387188024e0276009382088024e025e0d1a8048c17ec012305f50048c1aa4012306b30048c0d4c012303f90048c0fdc012306030048c1e84012302ef0048c0c94012303450048c3bd401230f130048c35f4012302d5040d4005600a6001580d28005601ba00158001800560bf6001582fa800560d52001586f6800560d2200158357800560d66001581fc8005607ee00158301800560bfe00158497800560dc6001583478005616e6001585b2800561936001583498005600ba0015800a8024606a600918042802460f420091817780246064a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xea5006ec1aa401bb06b3006ec3aac01bb0235006ec0b5401bb0ec5006ec18dc01bb07fd006ec228401bb0647006ec2abc01bb0ee5006ec0a3c101100c3830f8030e167600c383eb8030e07ea00c381e68030e1b5e00c380508030e031200c380c28030e133a00c385528030e130e00c381c3802ca01430d1b009d4024e0bea009383548024e2216) (ReplayFast.packedGroup 0 0x1bb))))
def a18 : List (Nat × Nat) := [(1,0xf006602e415c099), (7,0xc6c14107c03c01c00cf06602d815009c04801c409e04802080e0060020), (10,0xa083c01980b904f82701320900388104060028), (12,0xd5e16007c038019e08003881bc0cc064028013c092020), (36,0xcba1c50a083e01c0080028013c090030010007402200e), (41,0x2820f006602e414209f04c81c4082030), (46,0x1974ba01c5088033009e049018008003a011), (47,0x5001f00e006002700e204101f00e0060020), (66,0xe285c01f00cc06402a00e204f0240104060028), (72,0x7803841920b9057828013e099), (73,0xb803c01a80cc06402e414009f04c82401080710240104060029), (80,0x6af0b803e01980c804001c40dc0500278104060029), (97,0xd5e17007c03841bc0d806a833c1980c80628300140071027812008a04101f00e0060029), (110,0x1fe0f807803901bc0d606a030016c0af054028013e090)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b81268042e1d4a010b8881830a2020706a90081c1abc0207012d0081c0fdc020701a50081c36bc020701f70081c073402070ded0081c1a44020706b30081c2a94020700fd0081c38a40207092f0081c1b8c020700f50081c1a3c020706e90081c1e84020706930081c3f4402070afd0081c268402070cf90081c44a402070d83054e403e60d5200f981fb803e60d5e00f980d2803e60d6600f98078803e61b5e00f980b4803e6077600f9834d803e6129200f9858b803e6165600f98499803e6221600f9834b803e61d8200f9849e803e6024e00f98349803e605aa00f98166803e6172600f98347803e6124e00f98345803e6125e00f9807c8040e0206010b868d8042e14c2010b80898042e0306010b80848042e0cbe010b86c1824c2020705630081c0694020700ed0081c03ac020706a90081c1abc020701030085c062c02170cdd05684040e0d16010383578040e181a010380938040e0d66010381fb8040e0e5e0103832a8040e0e4a010384988040e0212010380b58040e1b06010386c88040e1126010380ab8337201f301a5007cc303401f306a9007cc0fdc01f30daf007cc348c01f300fd007cc1c9401f3016b047b403c607ea00f1810b803c6043600f18105803c61c1e00f18723803c609ee00f1838c803c605aa0dc08007c000c001f05fb0007c17d4001f06a90007c1acc001f06030007c003c01e300f1007cc03e4020703f50081c085c0207021b0081c082c02070e0f0081c391c020704f70081c1c64020702d506e0403e6034a00f98029803e6001e00f98078803e601f2010382fd8040e0bea010383548040e0d5e010383598040e07ee010383018040e0782010386d78040e0206010b88858042e020e010b870a8042e1c62010b80508042e025a04e88083c442c020f01cd0083c05a4020f01890083c0484020f01850083c044c020f099d0083c2774020f0f890083c2fac020f06b50083c2c9c020f08bf0083c1a4c020f0bbd0083c1a3c020f068b0083c2d94020f004f00e84040e0bea010383548040e07ee010382fd8040e0d5e010380d28040e1b5e010380298040e001e010380788040e01f2010380018040e0d660103811a8040e07f2010383018040e0792010383368040e0f42010381778040e0442010381948040e107a0103849e8040e1e26010387538040e0fb60103839e8040e052a0103816a8040e0bae010387618040e05f2010387518040e07c2010380808040e0312010380c58040e154a010383688040e0d36010384cf8040e19ba0103834b8040e14c2010383498040e030601038347824c2020306a90080c0fdc020301a50080c36bc020301f70080c05a4020300fd0080c0404020701270081c1cbc020704370081c4494020704ab0081c013c020701570448404060d6a0101835480406133e0101827880406099e0101827a804061312010180ab8279a01fb01f7007ec069401fb0175007ec346c01fb0725007ec04b401fb010f007ec13cc01fb0c710265403e60bea00f98354803e618de00f98001803e60bf600f98359803e6046a00f986f6803e60d2200f98357803e607f200f981fb803e60c0600f982ff803e6078200f98497803e60d1e00f98374803e60d2600f9834b803e60d3600f9838c803e61c1e00f986d7803e601ea00f983d0803e605de00f98110803e6065200f9841e803e61e2600f98753803e60fb600f9839e803e6052a00f9816a803e6059a00f982e9803e6123e00f98552803e60dbe00f983e1803e60e5e00f9829f803e6074a00f9824e803e60d8a00f988488127a01eb03f7007ac1abc01eb0daf007ac24bc01eb068f007ac1a4c01eb0085007ac2c9c01eb0653007ac04ac01eb0761007ac275c01eb09b9007ac127401eb072106b4403c600a600f180d2803c6000600f182fd803c60bea00f18354803c60d6600f1811a803c60d5e00f181fc803c60c0600f182ff803c6065a00f18048803c616fa00f1841b803c6221600f18309803c61e2600f1838c803c607b600f1816a803c6132200f187f4803c6154a00f1800a803c6010a00f18329803c61c52049c800ac1aa4002b110b000ac2a94002b0719000ac2644002b0fe9000ac07dc002b01a5000ac0374002b0e31000ac04ec002b00a1000ac1324002b04ef000ac043c18e1000f80298003e034a000f80018003e0bf6000f82fa8003e0d52000f86f68003e0d22000f83468003e0d5e000f83018003e002a000f8007803c6193600f1863c803c60d1600f18347803c60d2600f18061803c6012200f18593803c6204e00f183b0803c613ae00f1870b803c612da00f18390803c61c5e06b48061c1a5c0187069b0061c1c6401870e0f0061c26e4018706dd0061c332401870eb506b24003e002a000f80298003e034a000f80b48003e0006000f82fd8003e0bea000f83548003e0d5e000f83598003e07f2000f81fb8003e0c06000f80078030e079200c380958030e01e200c380bb8030e221600c3838c8030e01ba00c38061803d61c1e00f58690803d600320a08806ec1c6401bb0991006ec04ac01bb0fe9006ec2a94141100c382fd8030e0bea00c383548030e0d6600c381a98030e046a00c383578030e07f200c383018030e0bfe00c382f48030e0bce00c3871c8030e05aa00c383e28030e0f8200c3811b8030e012600c388818030e167600c386998030e185200c381fa8030e101200c3813f8030e0ba600c384468030e07c607b48049c17ec012705f50049c1aa4012706b30049c08d4012702d50049c1f14012702390049c0fe4012703f70049c180c012705ff0049c3c4c012702f5006e4003e002a000f80298003e034a000f80018003e0bf6000f82fa8003e0d52000f83598003e046a000f83578003e1bda000f81fc8003e07ee000f83018003e0bfe000f81e08003e001e009381a98024e0122009388858024e01ea0093816a8024e0f8a009381238024e0472009380618024e01ba0093817a8024a01eb0719007ac264401eb0fe9007ac36bc01eb0aa5007ac38c401eb00a1007ac04bc0821) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x110b0086c1c64021b09910086c3fa4021b0daf0086c0054021b0aa50086c0214021b06530086c38a4093900f980d2803e60d5200f98357803e60d6600f981fb803e601e200f986d7803e601f2010d838c80436154a010d8081804361992010d836e804361d6a010d84b6804360d6a010d807e804360936010d807a804360cda0b148081c1aa4020703f70081c1abc020701a50081c36bc02070aa50081c1c64020709910081c07dc0207012d0081c040c021b084f0086c2144021b06b50086c3374021b01570086c235c021b085f0086c259c021b05a10086c16ac12c1010b82fd8042e0bea010b83548042e0d66010b811a8042e06aa010b816a8042e0f8a010b83e08042e046e010b811c8042e04a2) (ReplayFast.packedGroup 2 0x10d81fb804361b5e010d8885804360d6a010d84b680436133a010d83b0804360276010d859380436125e010d834981a3a001f00530007c0694001f00030007c17ec001f05f50007c1aa4001f06af0007c1acc001f03f70007c180c001f05ff0007c0f04001f000f0086c042c021b00f90086c0244021b))))
def a19 : List (Nat × Nat) := [(7,0x2820f006602e413e099038810407c030), (10,0x5041fc0f8078033c1980c805b01c40c804f02080f8060029), (73,0x1fe0f006f03501720af050027c132090), (97,0x32e87142e00f807803800e20600278104060029), (110,0x1abc2e00fe07c03c00e20640278124082029), (120,0x38a0f8078038019e0af04f82040e2041), (122,0x38a17007c03801980c806002a010007102080f8060028), (124,0x2820fe07c03c01c00cc06002d815e0a8050027c13a07102080f8070030), (126,0x5041fc0e0067833016c08003c81c40dc04f02080f8060029), (128,0xa083f81f00f0070033c1980b6056027010007103701a809e04802080f8060029), (129,0x6af0a083f81f00f007003301800b60540274100071030810407c030), (131,0xe285041f00e0067833019009c04001c40de0640278104070029), (133,0x3fc1720af050027c13a099), (134,0xe285c01f00cc06402a0100078038813c082030)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f0020c1a2c008303af0020c1ab4008303f70020c266c0083014f0020c098400830b670020c058c00830f430020c283c00830d3d0020c34c4008300410057c02bc02a3057d00a8c2fb402a30bb700a8c1c040e39014f83478053e0d16014f85b98053e029a014f86598053e1b96014f878b832ba029b055f00a6c15a4029b0aef00a6c0364029b09a700a6c038419c1014b80af8052e1396014b832e8052e124e014b81f58052e0bee0830807bc158c01ef06ad007bc0fdc01ef03f9007bc03dc0297004700a5c00cc0297071100a5c21640297004100a5c02bc02970bed00a5c150c0151014981a580526069e0149875280526203a0149819e8052606ea014981ae83842028f06ad00a3c0fe4028f063f00a3c0ebc028f0c8f00a3c3d2c028f0c8b00a3c176c028f061100a3c08a4028f0ceb00a3c2f94028f0c8900a3c0c34028f0c3100a3c3f1c028f061300a3c08840fb50145831d805160c72014581ad84422027b03f9009ec0fdc027b02ef009ec0bc4027b04a9009ec194c094d012f81118363a004f0c6f0013c1a54004f0c2d0013c3b1c004f02d30013c0fe4004f02d50013c0b3c004f012d0013c24c4004f06e90013c155c004f06910013c1b94004f0b670013c1a3c004f0d950013c0f14004f06010013c0fdc004f03fb0013c3f1c004f0c630013c0ebc004f0d190013c2e1c004f00e10013c03ac004f00ed0013c009c025f0e9d0097c3a8c025f03730097c09dc025f0df50097c339c025f08130097c203c025f06690097c0e24025f021f0097c0bf4025f07f506d04009e0736002786378009e0dbe0027829f8009e16ce002781fb8009e07c2002781458009e0fd2002781d98009e14f2002786fc8009e004e012f804e804be16ca012f8019804be1cee012f8340804be1e7e012f837e822b2025b0c2d0096c04ac025b0c3b0096c30a4025b08c90096c09fc025b0d9f0096c1844025b0d9d0096c3a8c025b0eb90096c0c1c025b080d0096c226c025b06170096c3f1c025b074d03f5404ae0bbe012b8300804ae1196012b813a804ae1d3a012b814081fa2024f0f450093c3bc40c25012184b6804860d6a012182dc80486039a012180f0804860f2601218476804861c7a012185de804861cc6012186c4822fa022f038b0786402de016e011784d883302022b03e3008ac0d9c022b08f503604044e1576011385e98044e1eb607c4806ac096c1dfd004b83568012e18de004b834a8012e1c56004b85b38012e009600d48083c1d64020f070d0083c17641b3900d783ae8035e1daa00d787ed8035e06ce00d781b78035e1d4600d781ac8184a016b02d5005ac34bc1f49008d83548023618de008d86f6802360d1e008d83748023611e206de8028c15a400a305630028c110c00a3065302204013e009e005182fa801460d5200518637801460bf60051835980146046a005186f6801460d22005181fc801460782005182f4801460cd6005183968014601ae005182a7801460ace005182b5801460ad200518046801462206005182e380146016a005180288041e020e0113836f8044e1b2a011383478044e0d16011385b98044e052a0f5c8083c1a34020f0a5b0083c431c020f0ca7063c402d60bf600b582fa802d60d5200b58359802d61d4e00b5811a802d60bc600b583a8802d60eee00b58166802d6182200b583e2802d604720ea48046c0eec011b05fb0046c17d4011b06a90046c1acc011b008d005ac02d4020f09b90083c1ddc020f0b270083c0b34020f0add0083c3c4c020f024f03cd402d60bea00b58354802d618de00b582fd802d60d6600b5811a802d600a200b5805a8041e0d16010784988041e16ca010785b98041e052a0107805280272016b05fb005ac17d4016b06a9005ac1abc016b0ded005ac1acc016b03f9005ac0fdc016b0603005ac1a3c016b06e9005ac1a4c016b06df005ac2c9c016b10ff005ac0b34016b0761005ac27c4016b0c57005ac25b4016b0355005ac1ad4016b10610352402360bf6008d82fa802360d52008d86f6802360d22008d81fc8023607ee008d8301802360bfe008d8497802360dc6008d807a80236118e008d83478023616ca008d80fd802360d26008d808580236164e008d887f80236204e008d87e7826e2009f05f50027c1aa4009f0c6f0027c17ec009f06b30027c08d4009f0ded0027c1a44009f03f90027c0fdc009f05ff0027c0f04009f05eb0027c0ef4009f09e30027c3ea4009f008d0027c096c009f083d0027c24bc009f06e30027c231c009f11310027c1a3c009f0f2b0027c1a4c009f06df0027c2c9c009f05630027c02d4009f09b90027c1cec009f004f0083c2d94020f0deb06754014e0c06005382fa8014e0d52005382fd8014e0d66005380018014e01e2005386378014e046a005386f68014e0d22005383578014e07f2005381fb8014e0bfe005380fb8014e00a6010781de8041e1f52010780468041e04b60107841e8041e125e010784638041e2262010783478041e1e56010783498041e0dbe010785938041e21fe010788138041e016a010784dc8041e1f9e0107871c8041e06aa0107816a834ca00a705fb0029c17d400a706a90029c1acc00a703f90029c0fdc00a700530083c003c020f03c50083c041c022707a10089c0bbc1e25010780d28041e0bea010783548041e07ee010782fd8041e0d5e010783018041e0d66010780018041e01e2010786d78041e00a6010782ff8041e021a010780428041e022601078083804561a360115871880456025a04e88083c17ec020f05f50083c1aa4020f06af0083c1acc020f06030083c0f04020f0aa50083c042c020d011382ff8044e0c06011382fa8044e0d52011382fd8044e0d5e011383598044e0006011380788044e034a011380428044e07ee011386d78044e00a6011381e08044e01ba0113870a8044e021601068042c0434010b03f70042c36bc010b00850089c194c02270d210089c38a402270185053a40446021a0111853080446111a011180b980212021f061f0087c18cc1d49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf8012802be199600af8770802be1d0600af8492802be1c3200af80cc802be01b200af806f802be01d200af84cc802be0e3600af8617802be16ba06868012c1a4c004b068f0012c1a2c004b0b6b0012c157c004b0c870012c2d94004b09290012c158c004b03d10012c1ab4004b03f70012c0984004b00250057c2d9c015f00390057c02b4015f00330057c2664015f0bad0057c30bc015f0b5d03434009616ca002585b5800960a4e002582af80096190e002581e8800961d5a002581308009607a6002585b3800962072002585fc8009602c6002580198009617560025838e800961b6a0025829080096004a00af8617802be0e0200af8343802be0b2e0b5c8020c24a4008305270020c15a40083) (ReplayFast.packedGroup 2 0x29f096d00a7c1b74029f0e8100a7c4144029f0c2f00a7c3acc029f068700a7c378416b900af8349802be0d1e00af8345802be16d600af82af802be190e00af8494802be0ac600af81e8802be0d5a00af8359802be040200af8106802be041600af8066802be07e600af8807802be07ea00af85dc802be1fea))))
def a20 : List (Nat × Nat) := [(18,0x32e15541f20e106c82e814209c04c02440fe07c030013c08203e), (19,0x38a0ff07c83b81c80d406782c015e0a9048822c108080027810405c02c), (32,0x65c31a15501fa0f907203841800ba05081fc0f806002d016009e04101f0074032004), (37,0x17402800c005d02b813c0800308104078038), (39,0x14007003301900b9057828013e09904001c408203e), (40,0x7141980c805d027008203d), (41,0xd5e14107803801980b904f82640e2041), (66,0xe285c01f00cc06402a01000710278104060028), (70,0x2fc85001800ba05b0200082030), (87,0x76b32e15541b20c005d028413809804882040fe041), (90,0x10007f83e01dc0e406f03501740b605802bc13e08e), (91,0x7563819abc2fc0e004001fc0fa06402a013c08203b), (106,0x1800be05b827c132091), (107,0x2000ff07883901a80cf06282c015a084), (123,0x2aa02e810807a02f013c09a04101f00ec03e01d), (131,0x7603a81b40cc06582c015a091), (135,0x6e835818a09b), (136,0xe285c01f00cc06402a0100071036013c082030), (137,0x3781a00c505f02dc1600a004f826012208e), (138,0xeac72d0be03c41da0ad04001f40f203b), (139,0x1fe0f107703841a80d006282c0152084), (144,0x70332e87142820f804001f40e206401e00ec070037), (147,0x10007c83901c20d40678314140084), (149,0x7c83b81600af05682a411c087), (150,0xf9077039019e0c505d02c015e0ad0548278122084), (151,0x3201500a70508244112084), (158,0x38a0f006a82b00e002c), (162,0x7883b81ce0d006602c01580a9), (163,0x2e803b419e0ba0568278082021), (164,0xe284001fa0f9078039c1ba0d406602740e0060), (165,0x31a05f82000f907a03240fe07a037015c09e03e), (166,0x155018005802080f80760300100074032011), (167,0x76a2e815541c0060)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x338353800ce0d560033877e800ce11fa00338736800ce1e42003385b2800ce1cde003385b3800ce01c600338076800ce0066004d859f8013614d2004d8617801360d0e004d85ae801360a5a004d82c8801360a62004d82c9801360b2a004d82cb8013614fa004d873f82592008f069d0023c1a64008f06950023c1a44008f068d0023c25b4008f069f0023c0cd4008f08fd0023c3964008f06ab0023c1a9c008f068b0023c416c008f068f0023c1a4c008f06970023c1a6c008f09770023c25cc008f0b590023c30bc008f06870023c1b54008f004d0023c1b4c008f0f210023c0d04008f033b0023c01bc008f0b570023c3174008f00470038c00cc00e30a370038c33dc00e306c50038c038400e300e30038c2fb400e30a690038c14ac1379004d8345801360d1e004d8349801360d2e004d834e801360d32004d834a8013620b6004d8348801360d1a004d819a8013611fa004d872c801360d5a004d8354801360d4e004d81e880136009a00718577801c619ee0071806f801c601d20071852b801c614a6007181d2801c6011e007185ab801c619fe0071836b801c600d600718006801c60d760071819f801c6066e0071875f801c61d5e08248035c1a2c00d706910035c1aac00d706e30035c3e6400d70e5b0035c25d40dcd00398100800e6040e003981f9800e60072006b84f7801ae2006006b80a8801ae1322006b8345801ae0e32006b8347801ae0d36006b834b81a4a00730201001cc1a8c0073096d001cc1d840073069d001cc1a6400730695001cc1a440073068d001cc1a7c007303d1001cc082c007300cd001cc0fcc007303f5001cc0fe40073100f001cc3184007300390035c1a2c00d7068f0035c1a4c00d706970035c2e7c00d70b0d0035c361c00d70afd0035c1a6c00d70f590035c1a8400d70ddb0035c25dc00d709730035c400c00d7106b0035c2d6400d70c2f0035c0d0c00d703390035c0d1c00d701270035c3afc00d706d50035c1b4c00d706130035c1b6c00d706b30035c312400d711150035c34f400d7001f0373400e6040200398351800e618c2003981fc800e607ee003981e8800e6040e00398066800e607ea003985b2800e602a2003987c8800e606860039819c800e61d5a003981a3800e60d36003984a4800e6162e00398885800e6190e003985b5800e60d2e003987ac800e6024e00398769800e60abe00398293800e60d2600398012800e60d66003987a8800e618ba0039831a800e60d1e00398302800e601a200398854800e616ce00398817800e618a200398493800e605b200398160800e614ca00398768800e61f6a00398492800e600d600398040800e6012e003981f2800e62236092e8012c1a4c004b068f0012c1a2c004b0b650012c24a4004b06ad0012c0fe4004b061d0012c0804004b020d0012c081c004b100f0012c0fd4004b0c870012c2dac004b0025001cc00e400e30f910038c053c00e309490038c2c5c00e300af0038c054400e303430038c049c00e3110b0038c1acc00e300d10038c438c00e30f590038c1a3c00e3068b0038c41ac00e30f510038c445400e302a70038c2d9c00e309250038c3ec400e300330038c34a400e30071049840546084a0151824080546185e015185ae81a1a015f03f90057c1874015f0b170057c2524015f0f590057c081c015f020b0057c0fd4015f00a90057c335c015f00ab0057c1acc015f0ebd0057c3c6c015f08250057c0d34221500ab81fc802ae0c3a00ab858b802ae129200ab87ac802ae201e00ab81fa802ae07ee00ab81fd802ae054e00ab87f3802ae221600ab8564802ae060600ab8180802ae166600ab8745802ae06da07348054c0fe4015301270054c403401530f150359400e60d5a003981fc800e60c3a00398106800e607e6003981fa800e61772003987fa800e60ca20039801c802a6068600a9819c802a61d5e00a98771802a60d6600a9878a802a622b600a98773802a60bfa00a98307802a61f7600a98309802a61e9200a98815802a617c600a981df802a6146200a9816182aa2007303f3001cc2ee400730527001cc157c00730693001cc1a3c0073068b001cc24a400730563001cc1ab4007303f9001cc1874007303d1001cc08340073020b001cc0334007303f5001cc332c007300af001cc2d7400730687001cc30bc00730523001cc149400730999001cc00e4015300ab0054c20ec01530bc90054c02a402a303d500a8c108c02a303ef00a8c0dac0f4d00af81f9802be1fea00af85dc802be0d2600af8106802be019a00af8807802be07ea00af81fc802be0b2200af82c9802be0b2a00af85f5802be129200af858b802be1eca00af8056802be0d6600af8770802be1d0600af8492802be1c3200af80cc802be0e3600af807480362015b03f50056c17f4015b060f0056c0a9c015b0aeb0056c429c015b0fed0836400960d2600258347800960d16002585b28009616d600258293800960abe00258643800961252002583568009607f20025830e8009607a20025810080096041a0025810580096019a002581f980096201e002581fa80096015a002585dc800961fea0025805780096004a01518068805460bfa0151816d8054605c20151812f8054605d20151866580546211a015185b38054602c601518019805461b6a0151829080546185e015183438054616ba015182c8805460a62015182c9805460b2a015185f5805461a52015184a480546124a015187d3836ca015b06930056c1a3c015b068b0056c2d94015b0b6b0056c149c015b055f0056c321c015b09290056c158c015b06ad0056c0fe4015b061d0056c0f44015b02010056c0834015b02070056c082c015b00cd0056c403c015b03f50056c3e44015b09490056c2c5c015b014f0056c0984015b00250056c09cc015b0b670056c335c015b06b30056c058c015b00330056c3adc015b0db50056c1484015b0c2f0056c1a1c015b0b5d0056c14c4015b05330056c1204015b0bad0056c2a7c015b00ad00a8c0ef402a3103900a8c430408fd) (ReplayFast.packedGroup 3 0x9330009c3fdc00270f1b0009c2334002702a10009c0a74002703af0009c09a4002702610009c24bc002709310009c431c002709250009c036400270b650009c2d9c002705350009c004c010300e10040c039c010308f30040c042414c50071834d801c60d2e007181fa801c6077a00718068801c6009a00718630801c6162e00718359801c61ff2007187f58442a009b06930026c3364009b0e5b081e400ce1f220033834d800ce0d2e00338349800ce066a00338037800ce07ae00338026800ce00660071866c801c61cb6103c8026c09bc009b03350026c01bc009b03f90026c3184009b09490026c2c5c009b0ebd0026c1acc009b0fe70026c4284009b02a70026c442c009b02210026c320c1bdd))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd8359800361d6e000d875e800360026000d81e5800361066000d81b580036120e000d845d800361186000d84cf80036190e000d83b48003607a2000d88638003607be000d806c80036125e000d8006834aa00270b170009c1acc00270eb70009c2524002703f90009c0fdc0027055f0009c1a6c002706970009c1a4c0027068f0009c442c0027) (ReplayFast.packedGroup 0 0xd858b8003616d6000d82af800360d36000d834b800360d26000d834780036066a))))
def a21 : List (Nat × Nat) := [(6,0x1ab8bf45d00e284001fa0f10708350180098048810407c030), (18,0xcb855506c82e813809804882040fe041), (25,0x3b51740aaa10007e83c41c209904881fc08203e), (28,0xaaa0fc070836414009c04882040fe041), (35,0x3b51ac0ba25550e204001fa0f1070836414009c04881fc08203e), (38,0xcb81c40788244082031), (53,0xc6c5d10e204b81e204f01f00c0050026), (56,0x76a35715541fa0f10488204082031), (84,0x38a10007e83e41c80e106a0340140084), (85,0x35707141fa0f107083641820a004e0244102041), (86,0x35703f41f20f1072034018a0c10500244102041), (87,0x357155438a0fd070836414009c04882040fe041), (168,0xba055507e03e00f8078)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xe87004bc27dc124d007181d7801c60ca200718344801c60c12007187fe801c61ad6007185ff801c6190a00718647801c6049e00718847801c61d4e007183e1801c61d4a00718316801c60c4e0e108019c1a4c0067068f0019c24bc006709250019c03a4006700ed0019c38b40067071b0019c2d74006706870019c007c00670ffd0019c3a1c0fc9001f83498007e124a001f84948007e15da10a28006c0804001b020d0006c081c001b020b0006c0334001b03f50006c1ad4001b0cd70006c4574001b01510006c3e44001b03350006c1a6c001b06970006c01c4001b000d000fc1aac003f06ad000fc23f4003f0e6d000fc007c006709330019c28dc0067036b0019c0ad40067007b0019c2734006702a50019c0a74206d001f847e8007e1cda001f872c8007e19ee001f80768007e01d6001f80748007e01ce001f80708007e0066001f85b58007e0abe001f87c88007e0d36001f834b8007e0d26001f83478007e003e009784968025e011e009784928025e012e00a381da8028e195200a384988028e20b200a383c58028e0a5a00a3829e8028e16ba00a383438028e185e00a382918028e208a0d38804bc1a4c012f0925004bc1ab4012f0609004bc1aac012f06a7004bc1a3c012f0335004bc24bc012f1037004bc0db4012f02a1004bc394c012f07d1004bc2d94012f03e5004bc2f24012f00a303ad4023e053a008f841c8023e06d20e94800fc23f4003f0e6d000fc3964003f0cf7000fc03a4003f00e7000fc038c003f00df000fc0384003f06ad000fc1aac003f06a7000fc157c003f0693000fc1a3c003f03a1000fc004c003f092f000fc007c011f03bb0047c01b4011f05350047c1e2c011f00a30047c239c011f0bc9077440206053a00818764802060fa2008181b1802061e760ea2800fc1ab4003f0609000fc1aac003f06a7000fc1a4c003f0335000fc2494003f1037000fc2714003f08f9000fc394c003f00a3000fc2f2416c90013872c8004e0d56001383548004e0d4e001383478004e076a0013872d8004e1952001382f98004e124a001384988004e20b2001384ba8004e0f16001381d98004e011e001381d88004e0aa20013841f8004e07320ca48006c081c001b06b50006c082c001b0cd70006c0804001b01510006c3e44001b00710006c0fd4001b00cd0006c0834001b115d0006c00cc001b0b6b0006c157c001b069b0006c1a5c001b06930006c1a3c001b03350006c3e74001b069d0006c1a64001b06950006c1a44001b03f70006c0fe4001b100f0006c3184001b0b170006c003400270f790009c0fec0027060f0009c09cc002702a70009c3f9c002710ed0009c02bc0027110b0009c401c00270b650009c3b340027100b0009c0f5c00270ebf0009c149c002703d50009c3abc00270ebb0009c0f9400270ec90009c2d9c0027062b0009c24940027001f0009c406c002710850009c1e2400270d510009c353c002710690009c24bc002703b30009c0e64002705f90009c0d841025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xcd859d8033604de00cd8889802b2015f09ef0057c1acc015f0f9d0057c1a74015f06990057c1a54015f06910057c04fc015f11130057c4034015b0f9d0056c1a74015b06990056c1a54015b06910056c0984015b03af0056c09a4015b0b670056c431c015b0b850056c0364015b0c2f0056c0394015b00e70056c03a4015b06870056c2d74015b052d0056c14bc015b05310056c23e4015b09250056c3134015b0c410056c1a4c015b0e750056c1e2c134100a3838c8028e0dba00a385178028e16ba00a383438028e185e00a382b88028e0ae600a382ba825ea012f03f5004bc0ef4012f00d1004bc429c012f0eb70359400ce001a003384f7800ce201e003381fc800ce041a00338066800ce07ea003384a4800ce162e00338595800ce1eca00338038800ce0d66003380198025e077a0f108038c003400e309ef0038c0fe400e30b2b0038c2c5c00e309490038c3d9400e302010038c083400e302070038c0fd400e300ad0038c0a9c00e302730038c429c00e3014f0038c3f5c00e30fed0885400ce0d360033834b800ce0d2600338492800ce033200338347800ce13de003381fc800ce16560033858b800ce1292003387b2800ce15c200338359800ce1dc200338788800ce1d6e00338618800ce126200338152800ce0ace00338497800ce0aba00338019801c612d6007181d7801c6024e007180388025e12520097804b8028e1dae00a386008028e1b2600a386408321a012f07e5004bc0f8c012f) (ReplayFast.packedGroup 0 0xcd875b803361d0a00cd8057803361d7a))))
def a22 : List (Nat × Nat) := [(6,0x1740aaa0f804882040fe041), (9,0x18d038812e09604601e20a9048813c09a03e01c00c0040019), (15,0x65c2bf04e825c0ba05702b00dc04f01f00f0052004), (25,0xd5c5d02aa83f41e20ae04882040fe041), (56,0xd5c5d02aa83f41e20c104882040fe041), (64,0x2000fd07883901a00be05b82bc154091), (71,0x7102000fd078833c15e091), (75,0x1c507e83e41e20e40680204082031), (81,0x6af2e815541c0060), (86,0x1740aaa1c5070830015c0ac054028412204f02080f8070030), (87,0x5d02aa84001fa0f907083781a00c005702b0150091027810407c030), (102,0x5fa2e8155438a10007e83e41e20e4070834019e0c506002b8158091027810407c030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2255 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2255 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2255 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2255 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2255 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2255 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2255 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2255 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2255 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2255 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2255 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2255 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2255 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2255 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2255 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2255 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2255 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2255 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2255 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2255 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2255 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2255 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2255 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2255 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2255 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2255 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2255 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2255 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2255 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2255 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2255 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2255 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2255 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2255 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2255 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2255 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2255 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2255 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2255 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2255 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2255 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2255 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2255 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2255 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2255 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2255 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2255 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2255 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2255 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2255 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2255 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2255 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2255 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2255 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2255 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2255 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2255 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2255 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2255 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2255 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2255 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2255 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2255 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2255 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2255 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2255 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2255 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2255 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2255 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2255 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2255 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2255 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2255 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2255 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2255 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2255 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2255 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2255 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2255 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2255 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2255 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2255 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2255 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2255 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2255 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2255 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2255 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2255 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2255 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2255 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2255 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2255 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2255 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2255 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2255 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2255 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2255 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2255 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2255 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2255 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2255 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2255 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2255 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2255 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2255 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2255 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2255 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2255 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2255 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2255 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2255 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2255 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2255 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2255 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2255 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2255 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2255 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2255 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2255 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2255 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2255 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2255 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2255 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2255 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2255 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2255 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2255 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2255 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2255 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2255 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2255 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2255 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2255 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2255 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2255 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2255 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2255 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2255 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2255 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2255 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2255 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2255 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2255 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2255 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2255 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2255 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2255 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2255 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2255 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2255 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2255 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2255 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2255 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2255 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2255 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2255 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2255 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2255 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2255 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2255 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2255 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2255 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2255 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2255 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 36, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2255 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10532) : outRef i%2≠0 → outRef i/2<2255 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he123_144 : i<9216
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
      · by_cases he144_154 : i<9856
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
          · by_cases he149_151 : i<9664
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · by_cases he152_153 : i<9792
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
        · by_cases he154_159 : i<10176
          · by_cases he154_156 : i<9984
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
              · by_cases he157_158 : i<10112
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
          · by_cases he159_162 : i<10368
            · by_cases he159_160 : i<10240
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
              · by_cases he160_161 : i<10304
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · by_cases he163_164 : i<10496
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10532 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10532 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10532 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10532 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10532 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10532 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10532 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10532 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10532 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10532 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10532 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10532 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10532 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10532 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10532 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10532 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10532 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10532 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10532 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10532 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10532 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10532 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10532 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10532 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10532 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10532 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10532 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10532 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10532 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10532 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10532 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10532 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10532 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<10532 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<10532 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 15, newAt (2240+i.val)<10532 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2255) : newAt i<10532 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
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
          · by_cases he7_8 : i<512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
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
      · by_cases he13_15 : i<960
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
      · by_cases he18_20 : i<1280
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
          · by_cases he25_26 : i<1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
