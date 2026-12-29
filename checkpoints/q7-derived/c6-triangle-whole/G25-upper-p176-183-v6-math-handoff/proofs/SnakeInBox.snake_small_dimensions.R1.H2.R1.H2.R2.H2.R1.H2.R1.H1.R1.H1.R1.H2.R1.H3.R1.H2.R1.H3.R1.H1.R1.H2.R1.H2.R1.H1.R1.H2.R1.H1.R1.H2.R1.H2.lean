import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xa9dda3e6f5887b21a886921b487321c2a676c6459aa99aa76a79aa5ca95aa4ca90aa34a88ea16a7ccca44bc8c9e2748a2845e85c64ba43b34b952e20c8422a45d822845b422545a8461118c45f324c39f324021928742fd0c0844d0be85ae16941ef07b845211441410d7430e04dc1dc else 0x7af9f6e64b592e64e992f64ed940a9b1c24737ea6b5e857a35e89bf072f568c5a640015a6169ca9a5b876e0db8672e2a9baa06a7852094815269495525dcc7aa693b04ee6a7f4a9d2b66921a4472352b1a9a1b766dddb78a778f0f6cc9bd96cc5bff37f4dee37d8dfc37b4dfbaa2ea7e) else (if page < 3 then 0x9982669a63a5429522549950692fa44a917a546911a45643b90ea437a38290fa36e8daa49a8dea3769056ba20e291457c25f197bf5f023635ab16af5aa61e097ae1df9ae25bd8372681836a67e97b5fb19799faf978a46a91b20c4811633f81023758de9f968dda0ab7b3609a8119ebf else (if page < 4 then 0x7591d4a7519d2b749dd13738dcd27329cc072d1c9c71c1c287049c066fcdbe06f01b8a52893be4be52b846211213cb4e0032b0a3026945db11dc3be0cb02360672994a656989a02e817a02a816a0669779e6e79d9e9a79c9e967a99c529369c667139b466cd9b6a91e9b429229b3e9bf else 0x686d9ff504540e503140a4fd13f14d453504d3d34e4d353484d153394ce130b4c25308483120b4825206480920047e51f847d91f247c51c1468d19f46710b742990803a30e7939a4e3b3868b072c00af92bb0ab52ab8aad2aacaaa2aa0aa72a98aa02a5ca952a30918245891575c5d6d))) else (if page < 7 then (if page < 6 then 0x6ec4910701090f6f79bd82439bb56ec19bc379564526911202660186444818341e907141c099405948c722e08b70dd822b07d41f1078c1e107781da04f08e00790181058414004a2ae2ab7eadbab45d2e73d9cee711dc467111c4270f5c3c70edc366ad5ab369d9a74687da1e6875a1c else 0xab2aac9ab22ac7ab1aac5ab1003f0f21f5e318e92555210086115005610d1f3a55a9aea5569ada74a8fd971e9aca5fa94fa5427e79aea41b993632d97223469701f137c4a5b98d05eed82b209b7b01ec36ef5c94748dd19745d2f7697dcc873119d742c50b042bdc006ff9bfb67e1bd5) else (if page < 8 then 0x212167471e10586d0108e370cc40736d84772d9ec4ab49689227001341b106a41a5068419905c00448b322c88af22b48a822908a125e14254d8921b7189b986f51b137289ca972a9c886fe5bf86eb5a89743006c06c1a2c74e9d439f9277158f5d6c757ead9ab62ad0ab3eaceab32acb else (if page < 9 then 0x8dbe93987ba864a1962017fde002821620088099ec0d367c6a14a831a1668330d302d66f904397f69fdf87dd40175d260284869823f300a6a5e566c5df2adc5a5c2085fac1fd4554162522e76314da8b3999187e71dead567a92252c6a1af45581ec00e024f3635ae206bd55f901948c else 0x9b5212ca6320046fd5bd20d201c9a015f5479de8103ddc1ab5bc16e254ed6df4004209258a1806104e764cfc1a44d013ff39d4e7c67f44465bb4aea6121abb154c005401901040110c50b342c910b96e75bd5840553d551152c269090c3cb2ba43e925302519ee41c27f6e6cca03e339)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x205c7fb43e1b8e1f747db71c5b916ca42506f9c4215e9450107dc2e36e49b9c70b1c634d8d21c5099a2d6c51a8a6a2d3644875b156ebdc61509da2e46b51ae6fd03b83ae0c4b6e41bca9fc9b9ba06d4055b3d9ad0ea113e70a49495ebc1545b643c94b5cc86280c1d504b895160b4373 else 0x1bdc95d05753a15a69b2a9075f032611c149ff9d08849e48c4515c76437d537977ead62788ffd0a0501545f917d4bcdc600bce5a39b21f046e7919171f877f7e5240790309197bc91a68635ca70b2089500b90beab696570bd00a80f883f171d4db6029db8b053891b7470202ab75831) else (if page < 13 then 0x547d0c6129c0d5364c81e4e500cd0ce942c102417920447814b0899a368810500a88a01fbdf6483848131e69c2a105037d5b607025a21393902d212a4ca6bb0425ba76e9a00b757265c7400e1f73e90c03aac88d52c4acb327c2840b9d26b1bc83de5e0026a5e0438a36bc4c91428581 else (if page < 14 then 0x60697e6105c2e60121d0aa59213f8ce820aa68526c71c80989c1633886120ae36743f451f08883cbd000445a5326e6a8623dac8dd14d424a6a006e04834b1b6e3dc533a7088941b8e0175fdc7f96c154b747928391788df3fe04cf5b91f683e7c4118cc11a7261611e0afd48a5265c7b else 0x7105d4073c636673ca5143a35c4071169a4026c0c17f387ee40ac78a49b6630213c7f89422318a09cfd0909de6f73bc0b171391ca4d814184c4d4124d4dde777a1f4222d9dea75de35a45d426799e07cd4acc9f60849c2b1ff9aa815059373dbd0f64ece4568cb082559b9669a068286))) else (if page < 18 then (if page < 16 then 0x98454588cda44698d04de16c593d3686439a0357aa9f9551b0a019796aa87fc377c2cc70b5d09741c15573dc57784aead3534144915d480d0560589595965440081e806f4ebb5128c374a68ec454652a130ec1ff07f968412a9e5b12b527a21849683a209c420820d164d61227ea968a else (if page < 17 then 0x71d184ba44e13e00b64446b69af400ce717951292997966ce7455d149516935a57271194fa944a688c7b46c815c3e046f8915e3605726ae0a66e6a679a26d2a0d26a564d891d9af8dce1e110791fb07a74b3d078700d6dd71e93160f801e6990c83f51cd91e803e6cb46501c89875cbc else 0x2c9649a1a275636d083c1081ba41e190bb65c9f8d799de497bcc80f7151976259d6620f943ef65f96519abd66b87d01bc72deac346e1bfdab090c10f8439d379020600d406f61181b41e1d4889141c811e3e9d173d5ff69ac4887a1123f38f7cea173a5ae49b723677131e78943a135)) else (if page < 19 then 0x81249831ee68d650da00a5ef81b50fb4feb1f2cda06e05df887d63f23a65a18685cdc014dcfcb876169291716f668959451ffc7664d7477990f5cf97179d39717cc8d9481f7a36907bb7121aeb071c0ce73f16a4233dd1d1b99cb273948fd366d6f17141d0b0ce56ec16ae77c08dc7e3 else (if page < 20 then 0x647112b5da4fce648c9d901889a3031c17a78d1fcf7f20a31080635f055c7da9b61fec8cee5bf498df558065317372c95a6f2438d1f0c7bf0b048853cc80571e647981da0d9203400c01ef80561f624142196413219078d218c5a2950c77c650d9707124866216076d8f98c7e77e5f7b else 0xab8c981205437e3758dd407a433608b83830f0077b66312d04359fe06f2102a649569b5fbdae536cdd1b73d0a5f3668c71260943c49a4f5531f543850dcf565151d5a37f8c6d31b8db95900db550e5d593640ee338f9d0637154a7361d93c40d14ab4ab125e5e3a52f15da086)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xa1858b37a6b137ab88bf5166b13220434175c89f91e3879f5e56b13ac4eb13ac4eb13ac4eb13ac4d45a1bb8338ac4d0bb01ad94e1f607ac11207a446c1a308db6b130b7ab1320c03e31e8845aac4eb135f098660f88779905c83f1c4c7ad05017e83f040001c547141c58a8204fc001 else 0xac4eb130cddd61ac4eb13ac4eb13ac4ce0eac4eb13378eb13210884122f66481e86b13ac4eb13ac4ce0345d8818ac4d1b70ce81a11e3eb13ac4eb13366cfb64781ffe112548e4711db8002d4270cd51eaac4c89b46e0df91072b1327c0fb82b0a61c1e8cdc2ac4e6e50ceeb131c147aa) else (if page < 3 then 0xac4eb13ac4eb13070eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4d7aaac4c806ac4c340ac4eb13ac4eb13ac4c343ac4eb13ac4de710ce6b13ac4eb13ac4eb13ac4eb13ac4eb1322ad1e6ac4c127209d69dac4eb13ac4c7a9ac4eb13ac4eb13 else (if page < 4 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4d681ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13))) else (if page < 7 then (if page < 6 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4d1d8ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb1359b2b13ac4eb13ac4eb13ac4eb1321f2b13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13) else (if page < 8 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb131e96b13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else (if page < 9 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb130faab13ac4eb13ac4eb13ac4e46cac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb1308b6b13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4e45bac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13) else (if page < 13 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else (if page < 14 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13))) else (if page < 18 then (if page < 16 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4c336ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else (if page < 17 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4d865ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13)) else (if page < 19 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else (if page < 20 then 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13 else 0xac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13ac4eb13)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x2b2147f206102c8127c81840b2057e2061028804788144092011c205102480478814409a011e205102780470814409e011a785070817c0a204fa703380dc05e028013c08c00ea6850696147a2843e8213ba084de8212fa084b682129a0847e8211da08446ec0f603b00ddd81ec07602bbb01d80ac0373603b00f8070037019009802d6e07701b805edc0ee037013ef017809c01fac07602f015f602f015802f580ec05a02bec05e02d015e9014809c0139c06e027003e701b80bc04fb80bc04e007ce037014809f7014809c00fb80bc052027ba01d00a8036e807403600de806c02a00db603b00e806fb00e806c017d807c03a01bae03700b801eb80dc03e017a201100680268804401e009a20110078036200f0068026780bc02200f9e01f008803e7804401e007bc02200f003cd00e804401b6807402200de804401a005e804401a00b9202900880269008802400b48044012007,0xaa60a900a620a340a0609d809aa097c094e0920090a08dc08780862084c08360820080a07f407de07c807b2079c07860757072806f9069506660637060905db05ae05800553052504f704c9049c046e0441041403e603b8038c035e0331030402d602a8027a024c021e01f201c401960168013b010d00e000b40088005a002d0000) else (0x152099044821724132089043c081c40c20418103c8184083020790388106040fa061020c081f40e20418103e81e40837f0a0ff03d81dc0bffc0f6077037df4283ec0d605b01dff03d816c077f40f605b01df903b81d40b3e40ee075034ff03b815c06ffc0ee06701bf903b815c06fe40ee06701bff03c81dc06f710a0c081c40da051e206d0348147881bc0da051e206f03681a6de169b7852ede147fe06f02780bf881bc09e02ffe07103780bf881bc0ce02fe206f03580bff81c40de06bb685a7881b40ca02de206d03580b6d214be206902480a7c81c40d2029f20710348127c81a40ca049f20710348197881a40ce029b08507081740b2051c205f02c81470817c0ba051af8426f815c09e01ffe05f02b813ff81840be057c205f02b813ff81840be05bfa06102e80770817409a01dc205d02a8077e81740b601dba05b0268077081740b601dac8546b214b,0xa690a3a0a0b09dc09ad097e094f092008f108db08ad087f0869083b080d07df07b107830755072706f906cb069d06870658062a05fc05ce05b805a2058c055e0530050204d404a6047804620434040603f003c2039403660338030a02dc02c60298026a023c022601f801ca019c016e0140011200e400b60088005a002c00160000)) else (if page < 3 then (0x3a41ca0c9054fc83a41ca0a98083fc1c20dfff06f833c13ffe0df06d827ffc1c20df04ff0837c19e09fff070837c19ffa0dd06a8337f41c20dd066fe83841ba0d5e106e835419bfa0dd06d8337e41b20c904cf08364192099d906a8324133e20e10688327c41c20d1066f8834419a0c9e10688334193e20e1068833fc41a20cf064f0834419e0c9e1068833c19bdc0de068033c19408e02767833419608bfa05f02f01760b2055026bec17609b01dfd82ec15603bbb055826c0777a0bb04d80efd817c0b805b82c814c096f705b825c06fee0b705380dedc14e09701bf782bc14e08fef05882bc14f620af053823fc41da0b1056f682b41560a5bb05782ac117d60bb05682aeec15a0ab045dd82bc15a0abe705b82bc14f6e0af053821f9c16e0a9053db82a414e087b705782a414fbe0a104f826f6c17609f04ddd827c13608bd90508264113b20a104c825684132095044d0827c132097d705b826412f6e09904b821edc13e09904be7827c11e08bcd056823410b9a0ad046822f24152099044e48264112085,0xc360c070bd80ba80b790b4a0b1b0aec0abd0a8e0a5f0a300a0109d209a309740945091608e708b80889085a082b07fc07cd0777074806f206c306940665063605e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 4 then (0x3f40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3ae057d502ae88146bc05f5a02dab015d480a69c04f4a0259f00fce80766c0372e0179500ac7803e3401b1600b89004c3801e1400b0107f83dc1bf0107f83ec1bf0107e83d41bbfe0fb06d82effc1f60eb05dfe83ec1b60bbfd07d83ac177fe0fd07d82ee020f907b8367dc1ce0d705bff83dc1ae0b7ff07b839c16ff20f706b82dfe41ee0e705bff83e41ee0b7ff077833c15ffe0ef073833ffc1de0eb057f883bc19e0affd076833415bda0e506682b7f41da0e5056fe83b41ca0cdf1076833415bfa0f10768337b41d60cd056fe83c41da0eb,0x80207ed07d807c307ae07990784076f075a07450730071b070606f106dc06c706b2069d06880673065e06490634061f060a05f505e005cb05b605a1058c05770562054d05380523050e04f904c904990469043a040b03dc03ad037e034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7803801900700300123801980c80300130091fc0e005701f80c002ef807002b80f00600177002b80e606001778038015c07003000bbf01900ae03e012005dc00c8057018009002efe07002b00fc0600167e038015807c03000b3e01c00ac03c0180059c00ac0398180059e00e005601c00c002cf806702b00f004e01670033815806002700b3c01900ac0380120059c00c8056018009002cf805702b00f002e0167802b815807001700b38015c0ac03000b8059fc0e005401f80c0028fc07002a00f80600147c038015007803000a3c01c00a80380180051f00ce05401e009c028e006702a00c004e0147f032015007e02400a3f01900a803e0120051e00c805401c0090028e006402a00c004801467032015004e02400a38015c0a803000b8051f00ac05401e0058028e005602a00c002c0146402b015004801600a3f81f007e03c008f80198060026008ff015807c016008ff81e009e03f01c003df00ce04f01e009c01ef806402780f004800f7c02b813c078017007be015009e03c00a003de009803981c0031e00e004c01c00c0018f006702600e004e00c78032013007002400638015c09803000b8031fc0ac04c01f8058018fc05602600f802c00c5602600e602c00c7802b013007001600638015809803000b00319c0ac04c0138058018cc056026009802c00c5702b013002e01600638015009803000a0031980a804c0130050018ac054026005802800c7f03e00fc078009ff03c00fc070009fe03c00f8070009c04103fe07f,0x1157110e10c5107c10330ff70fae0f650f1c0ed30e8a0e410e050dbc0d730d2a0ce10c980c4f0c060bbd0b740b2b0ae20a990a500a0709be0975092c08e3089a0851080807bf0776073a06fe06c20679063005e7059e0555051904d00487043e03f503ac0363032702de0295024c020301ba0171012800df00a30067002b00150000)))) else (if page < 7 then (if page < 6 then (0x1740b2055b6013e605bae013e6057b6057aa013b6055ae055a203100c8054026012008b0407a01d8203901bf500af5012ca015ca025002e5016809690128016b011ce023940475403a015e805400bb009dc0275009d600f005c7013801e7007801ee00f003c7004801e7004801ee009003f802400f2802400b1804ec00f180166005b002f002f6a3abf40396f16381ec2357ff03f01f007e03e01e3f81f80f003f01f00e1f80f807801f00f0070fe07c03800fc0780307e03e01c007c03c0183f81c007e0398183e01c00780398183f81e00e003f01c00c1f80f007001f00e0060f807803800f00700307803800e60700307c038019c078030013bc01c00ce038018009df00e006601e00c004cf007003300e00600267f038019007e0300123f01c00c803e0180091f00e006401e00c0048e006401cc0c0048,0x9c509a40990097c096809540940092c0918090408ad088c086b085708430830080f07ee07ce07bb07a807950774075507430731071f06ff06de06be069f067e065e063f0621060105ee05dd05ca05b805a70597057f0567054f053704ee04a5045c041303ca038e0352030902c00277023b01f201a90160011700ce0085003c0000) else (0xcb8635c6c5fbc685f9bf45d3bf05d1ba05a9b4c57faa8086042001800910038813405e0200088038019cc0d6064031c10d3a03d00f807803b015006bf81e00ef075039819d7003c81c40dc06803081400616004001840bc05c0280082fc07f03d01d80e206e03080fac007903881840bc0580280082fc08003f81e80ec05e01f5a00e00690330190090028fd07a8357f41ea0e5f907a8357e41ea0e5fd07c83d7bc1d60cbed0728297d41da0e5fb06f836fd41b20d5db06afe82f41777a0bb056dc82dc133720b7054fa02f01700b20520253d414b4a095e50568296b414a085a90528216b41520a5d504c82566412a085ab047822f2c11a08ba504482162c10be40ea055f2075032fd03c81d7d81cfb81cf781ac057bc0d604bf606f035ef03681af4819408bac0479c04794047ec0be05bf605d02ddf02e816fb815c08f7c0b2057,0xa1409fc09e409cc09b4099c0984096c092d08c9088d083607ed0789073206ce066a061305bc059a057805560534051204f004ce04ac048a046804530431040f03ed03cb0382036d03580336031402f202d002ae028c026a02480226021101f001cf01ae019a0186016501440123010200e100cd00b900a500840063004200210000)) else (if page < 8 then (0x2e008003881a00ca04d0180046fc08003f81e80e206701f00dfab1c0c0d40660327e03901bc0d4066032013805c022eac70303881bc0c804f9701b807c030017808e8207902a80f007003201200778813608f015c070026010007c035d58e2e0e503f81c40df7e04001fc0e606e01f75638183900f207103501a7341920a404c823010bbb0d5f7804001f40f205f02b80df901a80cc06402d01580a80220097203501980c8022009002800c004bb81c80d4066032008ada07203501980c8022b481c80d4066032008abe07203501980c8022ac81c80d4066032008a1207203501980c8022e405a02b015004401200500180097b03901680ac0540095dc0e405a02b01500255f03901680ac0540095640e405a02b01500252b03901680ac05400945c0e405a02b01500250903901680ac0540095040e803c01c00c8048014c6c5f905700bafd174415802cbf45d105400a3811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04ee8071507503980d4066e7c715073019b961c5c1cc066e2c6ed0720193811b641b405add86c306d016b6c1abc1a8054d606870660133ab1d041e0070aa808a0420028009550114086005001b441974190048ed20fc07c01f00f1dac1f0078e202eb880b6e200dbb583f80fddac1f807ce286ede046dbd60689d5c687d1065fd0c65dcbc637,0xf8a0f260ec20e830e140dc80d7e0d1a0ca90c5d0c130bba0b710b590b020a930a2409da0990094608fc08b2086807f907af0765071b06d10687063d05f3059c056a0538050604d404880456042403d803a603740342031002de02ac027a0248020901ca019801590134011e010800f200cd00a80090007800600048003000180000) else (if page < 9 then (0x1ec0de06c035c18c0968003841bc0dc06c0343801800a104e02601210107e03e01e00e00604041fc0f80780380181e00c005882b8150090e805c02a414c0a40447402e01600a905202232815409a0470230117e00c005882b0150090f006002c415c0ac0485180cc056027012008f4a035013809804b0057c83d81e80e806c02e3fc1f40f6077037817dfa0fa07a03b01b80bc8003fc1f40f607702fa000fd07d03d01b80bca5016809c04c025802a5006801800a404c008bc02000f207603401625806c01800b405400cd805c026412c0940446c02e014009904a0223801800a104f02701216e03f01c00de04e0176402a01200890430213c01d20e60720320151d80bc05682a814808c8003f41f40ec06e71010007f03d01b80bc04101055400f804401e004ed46db06d5f810007f03d01840ae03e01bdf810007f03b01840b603e01df40381de010007903a01c40ce0379700f806e03001780a8022007be02000fa07302e00f23c03e01b808003e01a008801f8813602c815c082026a081f40ca03c01c00c8028005e806ed03881bc0c802fe202cf0008203e01e00e006002f015009804000e8003841bc0d50680316000f107703b01a00a9e2010407fd00dda06a0330193811ac7880c5022cb80dc03e01b80c005e02a014da604c0063b817c0af055029811dc409b017c0ae0410134b807c03701800bc05400e003d540050018009c4027810406002000880300111c030815407601f00ef7037819e0cd063023809d55010a00a0037803a01800b805702b01520a605200c3f41aa0bc05c02c8148099eac70303881bc0c802f,0x1271122811de1195114b110110b8106f10260fdd0f940f4b0f010eb70e6e0e250ddc0d920d480cfe0cb40c6a0c200bd70b8e0b450afb0ab20a690a2009e3097f0940091b08b70853083b07e40780073606d20688062405d805c2053804ee04a404810442042a040703a3037e033502eb0287025501f101a70151011f00a2004c0000) else (0x4001e20ee074034015bca0cd05e02b415408ce203fc1f40f9077037b9c1920b705482901117a03f01f00f606a02d5d80fc07803b81980ad2a03500b805802b0054980cc02e014009c00dfe0fd07c8334177cc0ae054029c10dc80ac05402941090007f83f41e80dc05de002000c205e02e014008203e0180083901680ac02200e8054014006bc02000f207603881940717804001e40e805f02b80e2e008003881b00d004f0185e010007903b01740aa038b002000c205c02b81400412e02080dc05e02a008801e3807b02d80f004001d00a7f833c17c09f04d025811d7e03f81e80ec07102f00fabc07e02f81680ac04e00f5b00f806d035019009802c87013805c01e007802800d6c03e01c00da06402600b2dc07003781a80cc04e0175780c005f02d015809c01eaf01f80c005f02d015803d5003801800a204e02601229806c02e01340940440065e010007903b01d00b0038ac01e00b205602a01200317e04001fc0f407603700fadc07e03801bc0d40660274b80dc03e01800bc04c00e84012005001800480180096004001840bc0580280082c008003081780b805801058010006102e01600a00209401a007003001480980492803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc02000f207403401600717804001e40ec07403400e2fc08003f81e80dc05e01f5c010007103701a00a0030b802000e206e03601400612e01f00c005e02a013003a20050018008002200e004440060020008803801800888014006002000880380195803001640ac05402400623803c01000740340140064700b803c01000740340148801400600200088030011f20f607283601920b88b015803c01800b801b8417009904b02501110007e83d01b80cd056c001fa0fa07a0370177e80dc06c0354188094,0x14d7148d144413fa13b11367131d12d31289124d121111d5118b110e10ac10550ffe0fa70f500ef90ea20e4b0df50d9e0d470cf00c990c420beb0b940b3d0ae60a8f0a3809e1098a093308dc0885082e07d70780072906d2067b062405cd0576051f04c80471041a03c3036c031502be0267021001b90170012600dd009300490000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x94019c09203701800a402328034012406002901300468205d02a80f007003201276a03901a80cc06402d01580a96004001fc0c205702480800236004001840b80550248080023da8d5e07203501980c9ac40b405602a70235781840be054027c4009e0300100044018008e046af03c81840b4059e2050410007d030808003a00cbe02000fa07103581700771e03f818407c02000f806801dc409b01d8082029007801e5007103280e00600290046ec02d01580a9ac41ae05a02a74007001a80cc0640307140700182e982b005974c150028bf60ae01765f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04ed840d402a6db07001831a02b805da18190048ba20ac05400b00517e81580a801600a36c83801b406002d4e80d605b01f00f007600be205f823c08003f815c04001f8f01840ae03e01b808003e01ae046af02d01580a9c08d860d502d015bf41f40f807a03c41c00dc06002ef811abc1ae05a02a7f03f41f40f807a03801b80c005e6b006702b809c02ebc02000f207602a8114071c406081068203b01800b404001d005cb809e03e01800bc054026f807001e00d406603201823804d01e008003a01a00a5f010007d03a01c40d603b8e00f004001d00d004400b7804001e40ec07402480e220049018008002200e0065040f406e03601ac09402aa081e80bc05c02d81280354103b01780b0057023005a82046013005801c008003d0408802400a00300100058e017007602000f80740297e03f81d80e206102780fa38025010007401e00b,0x11dc1185112e10d71071100d0fa90f5d0f2b0edf0e880e3c0dd80d810d1d0cc60c6f0c3d0c0b0bbf0b9a0b750b500b2b0b060ae10abc0a970a720a4d0a280a0309de09b909940955091608d70880081c07b80779073a06ca068b061b05dc05850562050b04b4045e040703b00359030202ab025401fd01a6014f00f800a1004a0000) else (0x4001840b004d01e00740280118e01840b603b01000740292801c00c00520260088016f808003e81e40d603b016de010007f03c81d00d0037d6206102f815009ff20f4073832416e099f405e02e01640ad04c82168206903280f007003200a75638187102fc08003f81c40c805efd07a03ac1b80cd05deb107801c3880fd07a037019a0ad0520233880ff07e83e41c009c9701c40d603e01d80c005e026d6206a033019250071033810406e0290125c0100071034019c0c204f0186382b81500a7eae6b1e204d825c06701c00c005e02a00b58010007103081700b604f010554088014006002f0100074022008e201fc0fa020c680ae05400dc04f8d8ba20ae05400dc04f8d015c0ac01d80af5883800c15500520110050027341780b005682a8149f20e5066832415b9a0c9056826410bc08d5e07f030817c0a98d019a0bb01700b0051d58e0607f03881bc0c955022004f02480c004001d008fc839c17c0b7059025810fc407c835c17c0a604cf101f20c905782a4133550027b00c905c026412c085bf40f405e02e016409904280b0051bc0bb05b827c13409904776a35781f40e206d0334a0070030014808c011c80c005f02d01580a804e00f004ba001c80b405602a0048014006002740376808f9f1bb6fc08003f81b80d605e01d80deaa012402200a004d54027804401e004aa8110028012406002f01000440191c030813407802000e8050019da8d5e06a0330192c008003f81840b60580100076aa00bc02200f0026af07001800b405602a4400a0030010004401c005e046af009f0235781ce2005002780c0052020008801fb51c0efc08003f81cc09e03e,0x12e31280122911d2117b112410e5109c10460fef0f7c0f330f0e0eaa0e600dfc0dca0d730d0f0ce00cc80c570bf30b800b500b110ac50a860a610a2209d9099d0961091508c9087d081707c10777072d071506cc0659060305b7056d04fe048b0466044e03ea03ab036c02f90295025601f201b30167011000eb00c60062004a0000)) else (if page < 13 then (0x75638185c010007d03881b80a00490186002000d004101f00f00600290130092aa044010805002480c004001d008803b901900b405602a00b005002500900138817c08e02000fa061012808003bda8d5e17004001fc0e204d0148047ab1c0c38814104001f40cc030016d5409700f806e02f01500a4022004aa812801c00c005202601200440156e08003f81ac08203b01b80c005f2c08e00c005a02a010007403400ce204b0238030016808003a0059701b809e03e01b80bc052011e2050410007d026808003a0119701c40ce03e01b80c005e02aa082ec0fa07102080ec05a015be047010007d02d80ec04001de406a03301900580280128013200b0050025009002800c004f807803a81900b405602a004a5007102480e0052024008e7832416e0af04b022010ffa0ee075833c1760ad045ca00e204901b80bc052011b002000c20550248074023fc0e003f01a80cc0640304700b803b010007c03a00c8e00ec04001d00a00440177803c81d00e206102480e23c06102780f803e016008de010007d03c81600ae037e2050410007d03280c005bc407c832415a0a904cdfa2d383c01500700147f83c41d80e8070833ffc1d60cf06682ec15b5f03200b005002500249c0f807803a81900a90f03e01e00ea06402a7c83941520a604473f07f03f00fc07cfd07283341920a9e7e0fe07801f80e169c15009e014007b9f83f01e007c038703011df823c0bb05b82000fe07102780ec06e02000fde010007903a01a00c005a02a01200700180096002000e206e036014008203e01e00e0061780ac02000f207603a01800ac05401c0062f812c05d82000fa07101d80c005a01baa8110042014009e0450180080022008bc04a010007903b01a00600290045e02500b704001e40ca03701800a60008203e01c00b403a01a00a004788124070029012008002200cbf02000fe07603681ac07c03b8801c40c2030010004401c008bf02000fe07603701ac07c03b9700f8076030017809802200bb001f40e206102c014004001d9701b808203e01780a802200e8f017807c03b010007c03a00e9701c40d603e01d80c005e00e,0x184f17cf175216d2165615e5157214ff148c141913a9133812d41270120c11a8114410e0107e101c0fba0f630f0d0eb70e600e090db30d5c0d050cae0c570c000ba90b5f0b130aca0a810a3709ed09a30967092808ec08ad086e082f0817077f06e7065d05d2055404d4046303f20382032002bc025801f40190012c00c800640000) else (if page < 14 then (0x2fc07f03d01e40ec06e02080faf808003e81c40ca05c01e4700c205b01d808003a00ce2050410007902480c0052008aa811002800c00400170088020009c0c1e0070e204001fe0fd06f035ff41d80d5068033419208cfd07a03601aa0cd06482538812e02080bc05a011003eb10e203fc1fa0e1a082000f207103380dc060029e0607203501980c9da8d5e55409701c80dc06401f00ec06002f0070013880bf057fe83b41ca0bc05c02c8129c406f027c1340960477101f40be05e023c117c40a082000f206102a80f007002000ec700b8041010007402800ced46af037819009e02ffe07c83d4180011a082000c205502800f00700320120082c008003081780aa0500105c01000710328140060025e202fc13fac41f006102d01640a9c407f82ffc81840bc058028010407c03c01800830010004f02080f8078038010007c0278004101f00f0070030017808c04000e8801c40c203000e8044018008aaa0f006601c0099740120010aaa0e00540180051740130018ed45a702d01580a95541fc0e003f0182e8027803dfc0fc07c8300023740b4e022ba45a704f008803d7609f04d8218109fc0ce05701c40de064d906a82f01700b20525c010007103701940a0030d62073b802000f20710370140060029fd07d03781b60cf066826a3c05e01f008003e013b002000c205c02c013c0411e01f008003e0130075e010007d03c81a00ae038f007003001620ac0508270120089043e002000fe076037017808203e01e00e00411c02e008003a01a0067a02f016e0b205682a41297e814a08501600a28206d03280f007003200a5d82c015a0aa0520232000d004101f00f00600290130080011abc1fc071037819005fc541fc0fc03e01c40de02feac70307303900cc064,0x141e13ba1363130c12a81235121011c61170111a10c3108410200fe10f3a0f170ec10e770e2d0daf0d580d0c0cd00c520bfb0ba40b810b350b120a960a19099c093808f908d408950870083107f207cd0791076c072d06f106a8065f060805f0058c053604ec0495044b03f4037702ed02a3024d020e01b7016e00f100a5004c0000) else (0x1d041e00e003801839f83f81f007e03c55507c03c00f0070e203d815e0a904b73f07c03c00f0070e203f41b60aa04fd5507802780e001eaaa0f007001c00c1abc1c00730307d83dc1de0e4eac7032aa04b80e206401f00ec06002f0070012aa044010805002480c005e02000e8044009800b704f027013209604a02401112803c81240600290120047b587101fc0fc01063409602b815803b018009003a011bc04a010007903380dc060029e203c415a0a9b802000e206c0340184060011aa812c09400ec07002d0148098023fa0e106c033c1920a004fec03241520a004c8253f41f40e506e0334179ac43880810208083f41f60f906c82ec133c407702c015e09f0426b10e201f00f0070f005702400e001f0078012aa83f01c007c03055505702a005c028aaa0fe05601f80598d8aaa0f005701c005d55415c0ac01700b2aa838015c06001755507002b00c002caf04f823c1099e09f04782133415a08d04357e2aa804b3c15e08f042450218109ec0de06b833c19209904b75638183901920b805802a411006401b80bc04f80080028010407c030010004401c008fa07703b01d60cf06682abf81f80f90780104060020008f4037681c40d4069014f1026c06903380f8070016e202000f2074038819c07c016003eaf07001a80cc0640304b80dc03e01780a804c011f00700338190090028813a5c03e01800bc04600ebc02000f207303401078814002080f0060020c6812805401a00820370178093b51abc0e4071036819805bc407d02bc15a09afd07c82ec1700b20520253c01c00c80560144058011bf01fc0f4079030817807c037bf02000fe07a03c813c07c037fd07d03e01ee0f4070037c1b80c005e4a006e02f0148090022008,0x13cd138e134f131012d312941257121811d911a7117810de10510fe10f8a0f4b0ed80e740e440de00d6d0d170cce0c850c460bfd0bb30b740b1e0adf0aa00a610a1509d609970958092908fa08cb08a60877085507ff076506e80692062f05e3058c051b04cf0478042203d8038e034402de0285024801f2019c013800d400570000)))) else (if page < 18 then (if page < 16 then (0x1c407e83a81d00c905e02c415a0ab054df810007f03d01e40e203e01b80bfe41ca0bc05c02c815a094e204001fe0f90770267880b005782a63c03e01d808003e01d00b003b57033813c011007fe03e01c00810388106820b804c8258110080030816c0a003b0100077681b20c904cc001fe0fd0728370177c0c0fa07b0330190077fe0fd07a03b01b80bc05ddc010007903881b809e0490184400a0030016808003a01100473f07e03e01e0081020e87078038019c0cc028813a5007103280e0052026008eb10bc03f41f40ec05e02000f206102f81740a803800ef4009403800e206a03000e006e0300148090011cf81c00660320183b51bb41e0070ed46af07801c23803b010007c03a011002eb10e201f80f8070bf04b81760b704001fc0dc03e01d80dc06002f0077602c015a0aa04676a3a09abf0010007903881b80c2050024810407c030d621c40bf04b816e08003f81c40c8030017f5638184b80e206401f00ec06e030017803aaa04b825006501f00ec06e03001780a402380050024810407c0380180074022005e202b80fe079027810406002f0075f810007f03c81780b603b01bdf810007f03c816c09e03b01bd800f2071030816c0b00500104400e2061018007402200c003d540e204b825002f014804400dc40bf047810007f02d808003fc40bf04b810007f03380c005fbb0388141030816803e01d00d7102f0079038816008203e014f1026c07902b80e004c01fb802000e206702781240617003c81c40dc05002080a63806102a80f004001d00d4400c204d0180074022007e2047804001f00e804400f7804001fc0f205802a80de2005002080b403a0110076f033c1760b7050027c10910030813406001d008803b8808003c8194082030014d800f206102f0124082011e201fc0f20650208080029e009e03801a80cc06400f4780fe06101d807c03a016b801e40e206c03080a4023c407d02f015e09f045de00f20760388194083fa0cd05682a814808ce203d81700a904f821ef007d03c81840ae037,0x173516b7164615f015a61576151214d3148a13f213c31379132d12d71273120f11c3116a1113105f0fc50f860f540f220ecb0e8c0de70dab0d860cfc0c6f0be20b550ad80a670a03099f093b08d70871080d07a9074306df0688063105da0583052c04d5047e042703d1037a032302cc0275021f01c80171012700dd0094004a0000) else (if page < 17 then (0x3819740aaa06a0330193ab9a1c2fc0ce04001fc07dc20dd06b0337b01cc0dc067833419208cf003901c00b405602a00480140060027c83681b2099ee06a033c19a0c904f823809ddc0d406783341920af04f813b5781c80d406603200880140060027f83bc1c80afe106f835013fc20df06a033fa81c80b7054829fb41cc0cd056f5703976a3a081cbfc1be0d404fff83bc1c80cffd07083741adde0e406782bf7c1a80cf04fed03581a9d40e607271027406d03580f80357e8ba21c405780b00512801b80c00520260088017881700b004e810007103581840b605001f00c0041c40a082000e206503080e0060014008f101fe0eb05e02bc135c407f83e41bc0b1057827c12dc4019f6839ff101fe0fd07b0387880fd06782c015e0ade202e01600af056827c109c407f83f41ea0cf056fe83e81e80ec07082f3880ff06682c015e0adeac7030be02000fa07a03c81c40cc041dd8013fd07d03d01b80cd05e02b78813a03f816c05401d9600f006002d01180740232803c81c4070030014808e5c07102780f805e023008c780b604f01f00ec04001f008f1027405d02d80f80552802480e0060029011eb10e201ec0e005beac6b10e205f02f013a04001e40e807002c0150071ac438807b03801980c98d8ba21c407880b805955038812e094044006002f014808002200c8800c0040017008803000fc407882bc1537004001fc0e206502800bc023c406002000fe07102f010405fac438814107801f40f2054020f503841a00cd06482dc15a0a90447101fa0fb07c83601920adc681c401700b0051e00d206402400b805002700371015e0ad054e5f05c02c01520a404501e40e2069,0x131a12ce1275124611f01173114410e1107e100b0fdc0fad0f7e0f420f130efb0ed60ea70e780e490e1a0deb0dc90da70d5d0d110cba0c150b970b4d0ae90ad30abb0a7e0a3409dd0993094a090008800868081207c80771071a06c3065f061505cb058c04e50499044d03c00369033902d50271020b019b0144010500a300730000) else (0xb500e0048018009e02f00780138185f810007f03901b80c805e01f00ec06f7403880f90708303f41e80ec07403981b80d806a82ec1700b2d621c40bc03c01c008003f81e40e20500100076000fa07903881940c205c01e00bc023c08d5e1c408e01840b80560100074019c08d5e1c40be05e010007d03c81840a9c409600bc05a02400e8046aa008f7687101e20e00408107601920b804c8258128087e203fc1c80bc05782a813e084e203e41c80ad0558264109f20c905c026412c085e801c409704a01c006001800bc052011e820fe07001f80c1bb43880f8070020408374023809e04e013407602000a6b10bf02000fe079037015009e03e01bc7007802000e804c0190005c02080f8070030010007402800ced60fc07c0204083ac428207d03c818408203b01bf101fe0fd07a037819e0af056eb10bf02000fe07a03c81840a803e01bf101f20f0064830015c0a904c8242e804b023803b01800b40540250100074022006d6207903881a80d3ac4ba0555bf45d10e203c4058028e205f810007f03c81740b7da8d5e5d02aaf3e011c400c204901800a404001100671027407d03580f803400bbe01f40f407903080f003b2803400dc060029008801fb515540d4066032008801400600255408f00f807602000f805802200b0027102fc08003f81e40e206b01f5540e204400e2061010007402200e0034b00d604101800b404801d008f803800fe06f032018005fc406f035c19e0af04f826b5883f80e206f0324700c205b01d80b403a011e203fc1fa0f1e7e1c407f03e418007e03e01c3a81920b805b82a414c0a40447101e20af056f101f20f10600047fc1f40f6072035019e0bee2038413e099c005f02dc14009f04cdd007f837c1a801eed071507801c80e1dc0e406f03501a00cf064823809dfa0ed07302b7880f9075039017c0a904b6ed0e203f81f207e03e01839019e0be05782a814c084e406782f815e0aa053027f880fd07302c015a08c,0x166415fe1571153214a8140e139113111291123a122211d61180111c10c5107c0ffc0fbd0f710f0b0e8b0e410dc40d850d1f0cbb0c3b0bca0b300af10acc0a800a2909f709df097b092408cd087608030783071f069f063b05e5058e054f04f804c8046203ff03cf0392033c030c02c30284024501d501a6014f00f600a0004a0000))) else (if page < 19 then (0xcf06683241760ad054827c1134104001c40ca05001e00e006403000a76a357955038812e09403000e404101f00c005e0290100047e01ee0f00748390191d00d0e17007c03241760b705682a414c09904001e00e2061028010406002fe506482e016e0a90530223fc19e0be05d82bc14c09f04b00eeaa05382200ce06002f816e0af055025811c084030813c08203e01d80e0060020008803800dc408e008003e01d00a00338814107803300e004c0105d02aa071023c11c088038413809901f00c0040011e046af0e2050410007d030814007002000ef101f20cc04801840a3c407e83e41e00cf06483001780b104f8264120084e203e41e00c906002c415c0990487101fe0f906b827c1337403880ff07c835c13201ed6065d07f83d81ae09904b013809197c1fc0fd070836013e08f027012357871027407f02b015004601d9703000fc07203801980c804e02080f807803b01c00c005e026010003b2f974838814107f03f41f00e106402701300590208083f81fa0e1067832414209f047f6b0bc03f81f008003a016006fc407e83b41d60be04d76b0e205e01fa0e104001e40e806801c5d02aa83c01900700244081fc083d00c6c5d12aa071025c12c07880c0050011aa81c40a080c005a02000f80740237e8aaa0f805601e0059c402e010406002d01000740230007e83841bc0d00678334133740aaa0fc07801f00e1abcba05550700182e815541f80f803e01e3b51740aaa0e003071028208003f81d80d601ae203fc1e20cf057827f3c1920b7053026411c087e046af0b001e40c205e028010404001d8003881b809204101f00e00600290100046e815541f00e003c0183b81c80e106a033c19a08e0275540a080ec06002d015008003a006ed46af2e804b80de06603200f806e02f0148044009cfc1de0cf05781f80e1fe0f707202f81760b7057823806f1c02e00f004001d009f5635781cf8802d00980478817807e83901b80cd04001e40e2067e821c403e01e00e4070e205c026c080038819c0a003e01c00c0027ac428208003e81e40d005401d80e004001deac7030bc03fc1ee0e405b82000f207103300e35887101fe07c03076a39f83c00e155038812e09404401600ad05500c005e02901000440157804001e40e605801c5540e204b825002f014804401f0007f83b81c80de05f02ec16f740aaa007b002000c205e02c013c040011,0x1b281ac51a471986193d184817f217821659160215ab15041477142d1388131712cd12741201118e112810420f8e0f2b0ec50e7b0dfb0daf0d8d0d000c8d0c410bdd0b790b2d0aee0aa20a630a0c09c2096c08ec0862081607b307400699064d05dd0593056e053e04c0047403e9035c02c202830251019d015300ed008900640000) else (if page < 20 then (0xcbe14106702000bc054020eaf09403c01c006a0330180070030014809b8185f01f808003c81b00cc06401e00ef58871028210107e03c40f20410107102f007f03c81d00b0041ed61c409b03f81f003e013005abf00dc03e0170050012e807101c205500ad540e204780fe061010007c0220048e01840b603b010007400bc407f83c41a00cf064827c12c084c005c02b81580a90530290120088e203f41c80cd06482b41520a40460222e807101ec0be053027802f100388184060027010004400fc407f833c15e0a904f825b8811c02d808003a011002f102f20410100047880ff07e838415bc407e836015a0a004f0270132088e203f415a09e04e026412e0958003f41cc0bb05682975887101c20c003e01e408202f014f782b81500a70437383601a00cf06482a41118d03880f101700b38817c03e81e40c202900ef1028207d03c818407002000e805361837c19e09f03f01680adc407e03800f80600208044017c407e03e41c00c005781f00c002d0100047880fc070027c10007c03000b8058020008f1010007903881040600290100023880fc07c83241800af056827c132094008f102c013604001840b8057020809804155025003801b80c005202400880280098d0ba05550e203e015e09f03c010403a011d5c5550e203e013c09903c018408201d008dd00e2010405e02000f8074023c08d5e1c408e03f41b40bc04c81840a80250100076aa87101f00ae04001fc0f00410148044009da8c685550e202b810007f03081500820290100074022004ba05540e203c415a09c04c81e00c20410148080023da8d5e5540e202000fe06102a0104052026010007402200a0027101e20ad04c81f80f004101000478810007f83b81bc0ad04cf1015a0810208047880e506a82b41337403880ff0568204082011ba05540e203341920ad042810405201d008dd00e202b815a0810208046e8155038814106f027c07002f010007402200fe204001fe0e4067827eaa071025c11c037013c06002f0100074023fc0f8078038010207e020eed0e203c01c0081020f4107c03800f0060d5e5d00e203c4102041008f10082031008d540e20478238072020808003e01d008f101fa0f005802b415209f04cf1028207903581800be05d02d01580a804e02601040359e0c906002f81760b705782b014c09904802133c1920b7057826411c087,0x1af01a971a0a198a191718c0185a180e17cf175c17051694162415a6154d14e91492143b13fe13c1135012ec12a2122f11f3119d115e11071096103d0fd90f4e0ec30e520dc70d490cc90c3c0baf0b490aa20a15095408ad07df076e071706da069d064405b7055e04c4047a03ed0397034b030c02b302830203019f00ed00560000) else (0xd5e68732e95503880f1070027c12c08003c81800ae04101d80dc05e02c00e8044014006d5e1c40bf04b81c008003f81e40c004101d80c005e014aa81c409b04b825007602b80f807002f0148046aa07100b404101d80bc03a018008802ee807101f00f107002040c004101d80bc03b7403880f104c81e40c004101d80b803b10018009c040011006001eaa071010007903801800ae04101700a403c01d008802a6c07602b80f807003701900a400fa20cba5540bc047017009904b02000f207601d80e004001d008802ee815540178d0ba01c40a083c407803b01c00c005c02000e804644083dace821c40bf05f02740f80788380100079030016c07c02abc04a016e08003c81d00d003801b80c0052024da06a032416e09904a02235887102f00e003c81d80b4056ed61c408083c41c2020ed617807e03e00ec058020f6b0bc03f81f008003a01a006fdac2f80fc07c02000f405c01e7883901c20d4068033c19208e0276b10b003e01c008002f014004001dba0555039f3f0e203f41e00e105781f80f8070d5e1c407001e40e206a033018008203001700b403a018d6214107c02000f207103381840a803b01b808003bc40b804e810007103581a007c03000d76a357871010007f038810406002f00a75635787102820e004001f00f207103501900c005602400c005fc0c28207903881a80c804101b80c0053abc2820f807002000f207102d012407003701800838814104001f40f206b01f006b5787101e00e507082000f807002080c005fda8d5e1c404001fc0c804101800bf5785041f008003c81c40c204901c00dc060020bf02000fe079038816c07c03b01b80bfb587101ca0e103f01f3581a1c1fa0fa07282f00c205d00ef101000710358140082030017806a7406b02d80f807803b017806b581a1c38816007f83f41dc0d50648264110080038818404001deac6af0a083800fa07903881800b405401d80e006fc40a082000fa05501000775887101e00e104001e40e204101800bfb587101c80e106781f80f9ac43881410780384100079038810403e01de065d02aa871010007d03c81c408203000ff101e009e04001fc0f2070024810406002f00f6af2e815541e0070e2050410006102b814009204101300778185e02e00f804001c40c204901c00dc061c08d5e1c404001840a0041018007c03bac438814107f83c01c20800388106080875797442f012e094038015c0a804001e40e206002080f80760370187003200e206a03481900c0029d621c40a082dc10007903880c005e029bf02000fe07102d813c08203bff07c83b81bc0db05d827f5884b81e006401f00ec06e030017803bf81f80df05f02ec1640ad04d023811808b,0x1eb81d9c1ce81c4e1bce1b411ac11a6a19b61945186a1845179e178916c8163015da1574152814cf146914031393132012fb128811d4112d10af102f0f610ee10e3a0dd60d490cd60c3c0bbe0b720aff0a8e0a2a095c08b5085e07de078506f8066b05d305940516048904090396038202a7024401c40160010a008a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1342 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10979 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x80000000008000000000200000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000002000100000000000000008040000102000001008000020880900020020440
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10980 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10980 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10980 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10980 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10980 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10980 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10980 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10980 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10980 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10980 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10980 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10980 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10980 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10980 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10980 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10980 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10980 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10980 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10980 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10980 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 62, refAt (1280+i.val)<10980 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1342) : refAt i<10980 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10980, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1342) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10980, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1342
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f7845080e4201630a0f0058c0e4c016302e90058c03e4016302eb0058c262c016307130058c1b6c016301f50058c03bc016300e90058c0164016300550058c1084016300b1017bc197c05ef05fd017bc27b405ef02e3017bc26e405ef00c9017bc0e0405ef0385017bc0e2405ef081f017bc23340f9d00c9805b8032606fa00c9817680f02016f0549005bc1d740a8d00b18476802c6070e00b18507802c6072600b18174802c601f200b18175802c6131600b18389802c60db600b180fa802c601de00b18074802c600be00b1802c802c600a600b1802a802c613ba00b18210802c6108600b181cb802c6083600b183d0802c613de00b1817b802c600f600b183c0802c601b200b18010802c608ae00b1825f802c614d600b18025802c60e4200b18173802c6064200b18164802c6058200b18163802c60a1600b1824c802c600d600b1804e802c6012a00b1803a802c6091e00b181ae802c600a200b18026802c6016200b78064802de016e03db81ed8113608b6044d82268132e0996050e84f7c15c413df052f04f7c0e2413df058304f7c0e1413df038104f7c0df413df08ef04f7c0bb413df03c104f7c152413df075d02a3423be055e08ef80fd823be072e08ef81c9823be139608ef8018823be137208ef82e3823be071e08ef8171823be05ca08ef8450823be12a208ef81c8823be13ea08ef837b823be014208ef804f823be091e08ef802881c1a08370a0f020dc0e4c08370421020dc0bac0837098b020dc1c4c08370055020dc015c083707b9020dc0ba4083700f9020dc1b6c083701f5020dc03bc083709dd020dc210c08370397020dc103c08370407020dc145408370009020dc0b4c083701c7020dc014408370569020dc1654083708c9020dc01ec083700d9020dc10f408370457020dc12fc083707cf020dc17bc083702e5020dc0e2408370385020dc0e040837037d020dc018c083702ed020dc0f0408370549020dc1d740a8d02ed844d80bb6102605388031c103c00c700530031c262c00c70a0f0031c22ec00c705c70031c103400c704970031c141c00c704cd0031c106c00c70063017642326070e08c981cb82326072a08c981c9823260ae208c98297823260b0608c981c782326114208c981c8823260e0e08c983828232603ca08c981da823260e6e05aa83dcc008c0f73043103dcc1f44081d061d8507818760726061d81748187601f2061d81758187614c6061d835e818761316061d8389818760db6061d80fa8187600be061d802a8187613ba061d821081876072a061d832481876000e061d8173818760ad2061d837d818760c3a07b9835981ee6021607b983dc8232600f608c9806c812fa0f73038303dcc0e1c0f7301fb03dcc0e540f73034103dcc0e4c0f73057103dcc14bc0f73038903dcc160c0f730a6903dcc0e3c0f73004903dcc011c0f7308a104fa41876141e061d8175818761316061d83898187601f2061d8003818760ad2061d81588187600ae061d802a81876072a061d81a08187613ba061d81c98187605d2061d82108187613de061d84c4818761162061d83e7818760636061d80e28187607120a688041c283c010702eb0041c298c010706bd0041c262c010707130041c01740107005b0041c0154010706b90041c29c401070083030ec00f40c3b08ef030ec1bb41191008380fd8020e0d72008385388020e141e008385318020e0d7a008384d98020e0d660083844a8020e14e6008380eb8020e05d6008384c58020e0e26008380308020e00ba0083802c8020e00a6008384ee8020e0726008381748020e0842008384218020e072a0083804181876070e061d81c18187606fe061d81bd818760a92061d83ae818760a8e061d82e7818760c2a061d83af8187611c2061d8304818760bf6061d8261818761206061d852681876126e061d8338818760f72061d830e8295e05e60a5781f98295e0e660a57816b8295e0d5e037283dcc07ec0f7300ef03dcc03a40f73006103dcc0bf40f73002703dcc29840f730a2b03dcc0b6c07c1067180fd819c6141e06718175819c614c60671835e819c6131606718389819c601de0671802f819c600ba0671802c819c600aa067184ee819c6072606718174819c60842067181cb819c605f20671806c819c6082606718217819c60e660671852b819c6097e067181b9819c6114206718173819c605ca06718357819c6072206718254819c60e2e067181af819c6002e06718028812420c3b055f030ec0eec0c3b0625030ec1b9c0c3b03d3030ec010c0c3b02d1030ec0dac0c3b0315020c4130e070e04c381c18130e06fe04c381bd8130e0eba04c382a38130e072604c380eb8130e0b9e04c382fd8130e072e04c381a18130e102e04c383378130e0ce204c380df8130e001a04c380e68130e03a604c382a58130e030e04468041c07ec010706b90041c29c401070a0f0041c298c010706bd0041c26cc010706b30041c225401070a730041c0e540107010b0041c0bac0107098b0041c1c4c010700ef0041c0174010703e70041c24ec010703bb0041c160c010700830261c2894098702d50261c0e3c09870a790261c22840721008381f38020e0776008382c18020e0872008380fa8020e03f6008385078020e05d6008384c58020e0e26008380778020e01d2008380308020e00be0083802e8020e00a60083802a8020e13ba008381c98020e05d2008382108020e10860083853b8020e05ea0083832f8020e004e008384ef8020e14c2008381c78020e0082008384508020e081e008381c88020e006a0083806a8020e0f72008384608020e14f2008380258020e0d22008381738020e057e0083837b8020e001a008382898020e0c3a008380418130a14ef0a0f053bc0bac14ef098b053bc1c4c14ef005f053bc017414ef0059053bc0e4c14ef02e9053bc108414ef0843053bc163414ef00d9053bc29d414ef0a77053dc29f414f70a7b053fc0dfc14ff037b053fc152414ff075d02a3429f6006a0a7d80108012a14f70383053dc29ec0725) (ReplayFast.packedGroup 3 0x2f701aec1abc06bb02b301aec0dcc0e650095806a8025603ce009580fd8025600f60095821e80256012a035d825f80d7603fa035d825880d7603ee035d80f18149a05ef0a67017bc293405ef0903017bc018405ef052f017bc256405ef087f017bc0f4c05ef02d1049a402c6141e00b18175802c6072600b18174802c614c600b1835e802c6131600b18389802c614ca00b181bf802c6070600b181c3802c601f200b1836d802c600be00b1802d802c600ae00b18029802c600aa00b18210802c6108600b1830e802c60f7200b18359802c6016202f7833480bde128202f7800580bde114602f7820780bde011e02f7840a80bde14de02f7802580bde01b202f7806a80bde0a5e02f782c180bde071e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa301aec018406bb005901aec0e5c06bb039501aec0e4c06bb061501aec1d7c06bb09cb01aec0e3c06bb08a101aec0d1406bb039101aec035406bb009501aec256406bb) (ReplayFast.packedGroup 0 0x3db848d80f6e105603db839980f6e0d5e037281aec22fc06bb00ef01aec03a406bb))))
def a0 : List (Nat × Nat) := [(49,0x5540e205040c806102a013008202e014809003c0140088030014006), (65,0x5d00e203c40f206002080ec03a018), (74,0xbf05e02c00fe07e830017808003f81e40c205701f00e006e020), (88,0x1740aa81c407882640f206102080ec05c01d), (91,0x5f80e203c4058028), (100,0xc6c1c407880b8058028), (374,0xbf41c407882bc058028), (379,0x1abcba05550e2050410007f03b01980c805a02b015003a004), (430,0x1abcba05550e205e02820f106002000f206102d015007c03801800a404001d), (493,0x5d02aa871025803c01800b403a011), (609,0x357155038812e09404401e20ad01f00e006002f010007402200a), (824,0xed65d02aa87101e208003c815c08203b01780a404c01d), (988,0x155023c11c01f00ec06e02000f807402200a), (1124,0x6870e205f81e209f04d026410808003e01e80f206102d01580a803e), (1143,0x76b2aa07102fc17c0bc04d825011c08803c410007903080f807803b01c00c005202000e8044014007), (1271,0x6af2aa07102fc17c0bc04d825011c08803c410007903081680ac05401f00f007603801800b805802000e8044014007), (1342,0x13603b015c07c03801b80c805e007)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb181ca802c6072600b180da802c6033e00b184cc802c610a600b18501828ba015300a30054c014c015305830054c1f4c0153056b0054c22b4015300790054c2664015301e501b04020e141e008381758020e14c60083835e8020e1316008383898020e00c20083802e8020e00aa0083835c8020e0842008382908020e010600a9807c802a6016200a98054804260212015b817e8056e004e015b80428056e0df6015b83998056e06e6015b83578056e05b6015b838b8056e06d6015b800c8056e061204e68084c02a4021300c50084c0bac02130a630084c1af40213098b0084c283c021307130084c016c021303db0084c299c02130a4d0084c240c021306b90084c020c021300b10084c26cc021303930084c0ba4021300f90084c1b6c021301f50084c07ec021300e90084c017c021304210084c042402b7038700adc0e0c02b7037f00adc0dec02b700b700adc00bc02b709cb00adc056c030b067100c2c0e3c030b08a100c2c27d4030b02cf00c2c0f1c0911015b81c98056e005e015b85078056e05d6015b84c58056e0e26015b802c8056e13ba015b807c8056e0ebe015b81ca8056e0c2a015b80eb8056e05d2015b836d8056e0146015b80308056e00be015b802e8056e0842015b82908056e135a015b80ad8061600f60185806c8061608260185825f806160d8e018584808061605ca018584ab806160036070080adc218402b7057900adc168c02b7004300adc0b4402b7036b00adc0c5408310109853380426149a0109848180426141e010981c98042605d20109807c8042605d601098531804260d7a010984c5804260e260109836d8042601d2010984ee80426117e010980848056e071e015b83c08056e1392015b84788056e0c4a04e48084c22fc021300c50084c299c02130a4d0084c240c02130a0f0084c0e4c021302e90084c03e4021302eb0084c298c021306bd0084c262c021307130084c1b6c021300ef0084c028c021300610084c0174021309dd0084c1084021305210084c0e5c021308a10084c0d14021303910084c0354021307af0084c0254021309590084c0bdc021304e503c840316056600c5815a803160e6600c5835780dca01530a0f0054c298c015306bd0054c1ae4015300830054c02c4015309b30054c1acc015300f90054c0bac0153098b0054c1c4c015300ef0054c03a4015300610054c0164015300550054c2774015303930054c0ba4015304210054c00f40153035d0054c197c015300270054c17f4015306fb0054c27b401530a2b0054c0b8c015300070054c26e4015300b70054c0dec0153037f0054c02a4018b038f0062c2284018b03910062c02440f7500a981c1802a6070e00a981f3802a60b3e00a9802a802a613da00a982c7802a600ba00a981c9802a60df600a98003802a6081e00a9801a802a6096e00a980f9802a6001a00a980df802a60bfa00a980e1802a605ce00a98042802a601d200a9832f802a605ea00a981ca802a6021600a980fa802a601de00a9802f802a600a600a981a0802a6108600a982c1802a6083a00a981c4802a6074a00a9805480316087600c5828980316097e00c5802580316021200c581ce8031603be00c5815f803160dee00c583178031602b600c582d78031600de00c584f580ed2015300350054c014c015303410054c0124015300d70054c0354015305930054c02a4018b01df0062c01f4018b04530062c06ec018b05d30062c1424018b006f0062c11a4018b00c5025c402a6014600a98252802a60d3600a98257802a601520185825c80616003a018580628061608d205088084c0614021303890084c0e0c0213040f0084c144c021304bf0084c012c0213039d0084c077c021302bf0084c1bdc0213015b0084c16bc0213006f0084c1bc4021303a10084c0ed402130109043940d7614c6035d835e80d760d72035d804180d760162035d801e80d76141e035d84d980d760d66035d853a80d7606ba04c382618132e016e04cb81bf80dea007b0a0f001ec0bac007b098b001ec1c4c007b005d001ec00f4099706ed04934130e072a04c380858130e141e04c381c98130e05d204c3807c8130e05d604c384c58130e0e2604c3836d8130e03ce04c380fa8130e03f604c380778130e01d204c3802f8130e00ba04c380298130e00aa04c384ee8130e084204c382908130e108604c381cb8130e070604c381c38130e07ce04c382cf8130e013e04c380db8130e0a2a04c380048130e05a604c380e38130e00a204c382b48130e0db204c382ca8130e119204c380f18130e03ba04c3803d8130e01b204c3821e8130e08ae04c3825f8130e0f9e04c382f78130e03ee04c381c48130e074a04c3822d8130e073a04c380ad8130e096204c383178130e13d604c381da8130e132a04c381c781b5a0963052b0258c06ac0963044d042a4116e00ea05968226c0cbc089b07ed03774027e03f6009f84218027e072e009f81c98027e0b1e009f82078027e0822009f801a8027e009a009f80278027e116e009f820d8027e0a5e009f82c18027e071e009f84508027e0722009f84fa8027e01aa009f83838027e057e009f837b8027e013a009f804f81136091e044d8173812fa083700d9053e40d7603ae035d807c80d76141e035d817580d7614c6035d835e80d761316035d838980d7601de035d807480d7600be035d802e80d7600b2035d802980d7600aa035d84ee80d760726035d817480d760842035d81ca80d760c2a035d83af80d76005e035d83d980d76120e035d847780d760bf6035d826c80d76096e035d849280d76070e035d826180d760706035d81bf8172a01630a0f0058c0e4c016302e90058c03e4016302eb0058c298c016306bd0058c262c016307130058c1b6c016300ef0058c03a40163005b0058c2774016304210058c148401630a650058c0dfc016303830058c0e1c016300b101aec231406bb08bf01aec0e2406bb038501aec0e0406bb03db01aec032406bb09cb01aec0d740837038f020dc228408370391020dc02440f75) (ReplayFast.packedGroup 3 0x109800a8042607220109826a80ed2016303970058c0d14016301e30058c0e5401630a0f0058c298c016306bd0058c26cc016306b30058c042c016306cd0058c03e4016302eb0058c262c016307130058c0154016301c90058c015c016300530058c10840163096b0058c03bc0163005f0058c0174016303410058c2774016303930058c0ba4016305210058c210c016304290058c01ec016300d90058c10f4016304570058c12fc016303910058c17bc016301f70058c1f9c016304e90058c253c016300b10084c0504021301cf0084c109c0213051d0084c104c021301c10084c2664021306c70084c13540213085f0084c05dc021307190084c11340fbd00b181cb802c6034e00b181a2802c600ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb18085802c60d9a00b181c9802c605d200b1807c802c605d600b184c5802c60e2600b1836d802c601de00b18029802c600aa00b18210802c6072e00b18157802c60a2a00b18004802c605a600b180e3802c600a200b18026802c60ad200b1836c802c6015200b181c7802c60162010982b8804260a5e0109837a80426115a010983fe804260382) (ReplayFast.packedGroup 0 0x2c6070e00b181ca802c6141e00b18531802c60d7a00b184d9802c60d66))))
def a1 : List (Nat × Nat) := [(30,0x2aa071008203b01780b403a011), (65,0x2e807101e207902080ec03a018), (79,0x1abcaa81c40bf05f02f013609704702200f104001e40c205a02a00f807803b01c00c005e02000e8044014004), (84,0x76a3579740aa81c40a083c013e079030816807002f0100074022006), (88,0xd0e5d02aa07101e009903c81840b404101d80bc03a005), (98,0x1740aaa005), (525,0x13603c815c07c03801b80c805e007), (550,0x3f41e80da06a8334192099), (557,0x5540880184092030017808002200c), (600,0x7e83e01e80f107003701ac0cd0648300176099)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9004dc0e54013706b9004dc0d0401370a0f004dc27740137098b004dc0e4c013702e9004dc1084013701cb004dc042c01370453004dc077c013707ab004dc1b1c013709f7004dc12d4013704e1004dc026c09a102b3829780ace0ad602b3806c812fa014303930050c22b4014304950050c1bd4014300a10159c14bc056700d9025f40a8e07ce02a3807c80a8e141e02a384ee80a8e131602a381c980a8e05d202a3821080a8e0b0602a383ea80a8e0a5e02a382b580a8e00f202a3827081b1a021303e70084c167c021300f90084c283c021302eb0084c298c021306bd0084c262c021307130084c0154021301c90084c015c021300530084c10840213096b0084c07ec021300ef0084c0e54021303410084c1484021304290084c0e5c021303930084c06dc021302af0084c1f44021305150084c0024021302d30084c1acc021301c70084c0144021305690084c1b64021305950084c1b340213010b0084c078c021301090151c0e3c054703450151c0a8c056701c10159c16ac056701e50159c1c1c056703910159c069c056708910159c052c0567032f0159c100c0567035b0159c1f9c056707030159c253c056706e10159c04c4056701410159c214c05670123027540a8e0d9a02a3802d80a8e00aa02a3833480a8e001202a3815780a8e036e02a3807780a8e00a602a381cb80a8e072602a382c580a8e115a02a3824b80a8e00de02a3804e80a8e0bd202a384b680a8e000602a3838380a8e0b7a02a3831580a8e06fe02a381c180a8e076a02a3839b81352021303e70084c283c021302eb0084c262c021307130084c014c021304210084c0e5c021303950084c160c021307d50084c15ac021308ad0084c01e4021306c70084c0704021301e502d5402a601f200a98507802a605d600a98531802a60d7a00a984c5802a60e2600a9802a802a60d7200a980e4802a600ae00a98029802a6084200a984b5802a6010600a980fd802a601de00a98074802a600ba00a9802d802a600b200a981ca802a6068200a981c9802a605d200a98290802a6085200a981cb802a603ae00a984d9802a6007a00a98359802a60d9a00a98085802a601520109832f804260bfa0109837d8042613da0109817180426037e0109800680426000e010982c780426081e010984dc804260822010980dc80426006a010980e980426096e010980f9804260162010982f48042612da010981c480426070a010981c08042606fa010980da80426021202a383e980a8e070e02a381c180a8e06fe02a381bd80a8e0ec202a382a380a8e068602a3827e80a8e066202a380c280a8e0f0a02a382e980a8e08f202a3815180ace00de02b384cb815120213038f0084c0424072101b5804881eea021303450084c224c021303410084c069c0213014b0084c1aac0213011d0084c1a34021305ad0084c118c021307850084c0fa4021303590084c25e40213013d0084c10140a7100b18029802c600f200b18306802c6037607ee8054c148401530a0f0054c298c015306bd0054c26cc015306b30054c1b34015306b90054c0e54015308930054c00f4015301d70054c0e4c015302e90054c03e4015302eb0054c262c015307130054c1b6c015300830054c03bc015300e90054c017c0153005d0054c014c015304210054c210c015304290054c0e5c01530a750054c04240153037f0054c0dec015305490054c0d0c015300a90058c163c0163040f0058c1e5c016304110058c06e4016300350058c106c016301d30058c013c016304b70058c157c016308b70058c07cc0163059f0058c02c4036b052f00dac0e1c036b054b00dac1cd4036b018500dac1834036b062700dac063c036b078500dac1f2c036b0331023a4061603720185839a80616037601858000806160b36018582a3806160a7a018581988061609f2018584328111a016300350058c160c016306f50058c0e3c016307fd0058c1834016303910058c0afc016301a70058c012c0163014b0058c07e40163011d0231402a6072e00a98531802a60d7a00a9801e802a60d7200a98041802a614ea00a98084802a606fe00a981bd802a60a9200a981a1802a6072a00a98507802a6136600a98359802a6021600a98366802a6072600a98174802a601f200a98175802a6131600a98389802a60db600a98077802a600be00a9802e802a600b200a98029802a600aa00a981a0802a613ba00a98210802a60a4200a98214802a6055e00a9828a802a6001200a98058802a60f6600a980e3802a600a200a98026802a608b600a982a3802a60a7a00a98198802a6020600a980bb802a6039e00a98090802a6084e00a9828e802a6073e00a984cc802a6025600a980f2802a6029600a98383802a6069600a983f6802a608a600a98197802a610ae00a9842f802a60a8a00a981c8802a202ef00f900bbc23b402ef05b100bbc0e4c02ef02e900bbc10a402ef039500bbc050402ef089d00bbc11cc02ef01f900bbc07bc02ef01ed00bbc128c02ef045700bbc1c5402ef032100bbc01ec02ef03c700bbc0f8c02ef048902eb4056e141e015b83898056e00ba015b81c98056e05d2015b82108056e0a42015b81cb8056e072a015b80e78056e0242015b82138056e0a3a015b81cf8056e0e6a015b80e08056e0a8a015b80958056e029a046e8084c0e5402130a0f0084c298c021306bd0084c26cc021306b30084c042c021303930084c0ba4021300f90084c0bac0213098b0084c1c4c021306db0084c07ec021300ef0084c03a4021300d30084c028c0213005f0084c0174021300530084c2774021304210084c210c021303970084c0e0c021303870084c0a9c021300b10084c163c0213040f0084c1044021300350084c106c021301d30084c013c021304b70084c15c40213052f0084c22dc021301f30084c0e24021305830084c1bd402130a150084c0e740213038f0084c1ff40213060d0084c0304021307750084c0e44021301bb0084c0afc021303b50084c28a40213004b0084c271c021308550084c07e40e59) (ReplayFast.packedGroup 3 0x3210035c0e1400d703450035c29ac00d704570035c012c00d707210035c0e8c00d7041f0035c0e0400d702c90035c0b0400d708ab0035c0df400d7050b0035c126400d708070035c16b400d701e50035c01ac056b037f015ac1aac056b0383015ac16ac056b073701da402860d7200a1804180286015200a1808480286141e00a181c98028605d200a1807c8028605d600a18531802860d7a00a184c5802860e2600a1836d8028603f600a180698028600a600a1802a8028613ba00a18207802860c9200a1800380286004a00a1817380286038600a1834880286014202b582cc80ad6056602b5837a80ad6142a02b5836080ad6013602b5822081aca013701bb004dc298c013706bd004dc01e40137))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e90035c03e400d702eb0035c262c00d707130035c1b6c00d700e90035c017c00d7005b0035c014c00d703950035c0d0400d709dd0035c108400d708430035c10a400d703970035c1bd400d705e90035c1f4c00d7052f0035c23c400d7056b0035c161c00d702b30035c0e2400d7038f0035c036400d700210035c218c00d702e50035c07dc00d7) (ReplayFast.packedGroup 0 0xd701b90035c0f9c00d70a0f0035c0e4c00d7))))
def a2 : List (Nat × Nat) := [(53,0x1abc3880f004f82640f2070030816808202e00e804401c007), (77,0x5d00e2027c12807903a01c40c205a027012008203c00c002400c004), (80,0x3579740aa81c403c81840b404101d8074030006), (84,0xba05540e201e40c204101d80bc03a018), (88,0x2820b804c8258100071030816c076030010007402200e), (132,0xd5e5d02aa07101e009903c81840b404101d80b803a005), (173,0x1ab8aa81c406682b41520a704d010407803001780a8014006), (187,0x2aa07102f0136097032417c0b8054829814809604401e40c205a02a010406002f0150078030006), (194,0x34317e0aa80cd05e02dc15a0aa0088028012007), (218,0xbf02000fe079030816c076037), (337,0x3b51abc3880f003c81d00c205a02a0104078011), (345,0x1c08d5e17804001e40e806102d0150070037)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dd001bc0e4c006f02e9001bc0e5c006f07b3001bc103c006f0515001bc0b4c006f00370054c071c015300510054c0134015301c10054c26640153001500544038601ee00e184d18099a015303950054c042c015303410054c0e4c015302e90054c10a4015303970054c283c015300a90070c0e1c01c305450070c0e0c01c301790070c215c01c3037f0070c076c01c3032f0070c0dec01c305490070c151c01c303430070c0cc401c3068f0070c100c01c306a70070c07dc01c307630070c114c01c305830070c040c01c303bb0070c14f401c3055f0070c03640a2500a981ca802a6021600a98366802a6084200a98214802a6072e00a981c9802a607ce00a983b7802a614f200a981dd802a610c600a9821c802a60b0600a9837a802a611be00a98331802a6106600a9842f802a609aa00a981c7802a6065e00a981ad802a6049a00a98131802a6068a068e801bc0e5c006f0a0f001bc0bac006f098b001bc1c4c006f0055001bc1454006f004d001bc071c006f02d3001bc0024006f01d7001bc0174006f005b001bc014c006f0393001bc0ba4006f0421001bc210c006f0429001bc0e54006f049b001bc1814006f0511001bc125c006f01cf001bc00dc015301bb0054c0aec015303c30054c0c84015308a90054c01f4015303870054c0e0c0153053d0054c0dfc015307610054c173c015303430054c0cc40153089d0054c07bc0153012d0054c1934015301ad00a5401f607ce007d838e801f60776007d830081bd200d700830035c283c00d702eb0035c298c00d706bd0035c262c00d707130035c03bc00d700e90035c028c00d700590035c015c00d700550035c0e5400d706b90035c0d0400d703930035c0ba400d705210035c10a400d703970035c03e400d700a90035c01ac00fb02fb003ec197c00fb0085003ec17f400fb06fb003ec27b400fb08a3003ec06d400fb0989003ec0b8c00fb01c3003ec001c00fb06b3003ec26e400fb040f003ec1b3400fb0893003ec042c00fb0807003ec06e400fb037f003ec038400fb01c1003ec166400fb0019003ec1fbc00fb0365003ec12bc00fb0117003ec079400fb007d0084c16ac021306ab0084c050c021303270084c03fc021305af0084c0cf4021302430084c09240213023b0084c20e4049500e181c180386070e00e181f3803860b3e00e181ca80386021600e180f080386141e00e1817580386131600e1838980386068200e18210803860a4200e18058803860bd200e1831580386014200e183f780386037607288050c0e24014303830050c0e540143010b0050c0d04014303970050c01d40143006f0050c0e74014303b50050c1fb4014301790050c16bc014306ab0050c1cdc0b55006b8054801ae141e006b81c9801ae05d2006b807c801ae05d6006b8531801ae0d7a006b84c5801ae0e26006b836d801ae0106006b8074801ae00be006b802d801ae00b2006b802b801ae00a6006b835c801ae0842006b8421801ae072e006b81ca801ae00d600a181c380286070600a181bf8028606f600a1829f80286014200e1815780386056e00e180dc803860f3e00e183d0803860d6600e182a580386021600e1807080426058e0109815e80426058a010980258042603f20109806c804260ef2010982af804260a8e010982cf804261396010983ac804261372010984df804260c4e010982a480426039a01098094804260e6a07848070c0e5401c3010b0070c014c01c307a10070c152c01c301b90070c0adc01c302af0070c0e1c01c303830070c0dfc01c3053f0070c1b8c01c3037b0070c017c01c300590070c10a401c303970070c0e4c01c300df0070c06fc01c3000b0070c201c01c305490070c171c01c309b90070c1be401c303430070c04a401c304990070c073401c3053d0070c13f401c301d90070c01bc01c307850070c0fa401c308e70070c151401c303a10070c1aac01c307390070c280401c308590070c0534029d00df84218037e072600df840a8037e14de00df824b8037e009600df80008037e03f200df83bc8151a014303870050c0e0c0143037f0050c14fc014306e30050c0dec01430a0f0050c0bac01430a630050c1af40143098b0050c1c4c0143006d0050c0164014300530050c0154014303930050c0ba4014304210050c1484014303970050c0e54014301c90050c028401bf040f006fc192401bf0007006fc147c01bf0025006fc0b8c01bf01c3006fc1a4401bf0807006fc152401bf0765006fc023401bf0129006fc14f401bf054b006fc267401bf0371006fc043401bf00fd006fc195401bf0767006fc151401bf0739006fc166412e100a1850780286072600a181748028601f200a1817580286131600a18389802860db600a1802d8028600b200a1802a8028613ba00a181ca80286056200a183e880286001200a183348028605a600a182ca80286100e00a1830a8028605ba00628035c02a400d70a0f0035c0e4c00d702e90035c03e400d702eb0035c298c00d706bd0035c262c00d707130035c1b6c00d705b10035c020c00d700a30035c017c00d700570035c014c00d706b90035c108400d708430035c042400d700a10035c1e7c00d706b30035c01ac01bf0599006fc0b1c01bf02bd006fc0b1401bf004b006fc0c6c01bf00d9006fc035401bf052f006fc0f3401bf06f5006fc134401bf0079006fc1ed401bf09bf006fc0d9401bf07e3006fc00b401bd006b81ca801ae0216006b8507801ae0726006b8174801ae01f2006b8175801ae1316006b8389801ae0db6006b8051801ae00be006b8029801ae0682006b8210801ae1086006b80358038600f200e183da803860c1a00e184f1803860f3600e180dd80386000200e1815f80386009600e1806c803860a5e00e1806f80386038600e180168038608a600e180ef812ba01bf0393006fc035c01bf00d9006fc0c6c01bf0079006fc1b6c01bf00d3006fc028c01bf0061006fc210c01bf0849006fc1b9c01bf0679006fc0f0c01bf00df0070c0384056b0a45015ac00ac095d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf82108003e12d6000f80418003e03f6000f80778003e00be000f802e8003e00b2000f81ca8003e0682000f84ee8003e0726000f81748003e0a42000f84218003e0852000f81cb8003e03ae000f84d98003e007a000f853a8003e0d66000f83668003e0216000f80708003e006e000f81578003e09b2000f801a8003e001e00a9820d802a603a600a98026802a6009e00a9825b802a603e600a9805480536070e014d81c18053606fe014d81bd805360b96014d81a180536022e014d8198805360212014d80e18053605aa014d819e805360abe014d81dd805360b06014d837a805360ffa014d8060805360722014d82a2805361072014d80bc8053608f209a48084c14640213048f0084c12440213054b0084c06fc0211011780eb8045e1316011782908045e14c6011785078045e0a8e0117823a8242a021303970084c0d0c021304fd0084c10a4021303950084c0cc4021307850084c111c021301830084c2194021308670084c0504021301f90084c067c021304dd0084c1d8c0213055f0084c160c077500a981f3802a60ede00a982c6802a6077600a98431802a605aa00a98191802a60dea00a983b5802a6091e00a98053802a605fe04a4801bc298c006f06bd001bc283c006f02eb001bc262c006f0713001bc0154006f01c9001bc015c006f0053001bc1084006f096b001bc00f4006f00e1001bc26cc006f06b3001bc1b34006f00ef001bc03a4006f005d001bc0164006f0395001bc0d04006f) (ReplayFast.packedGroup 1 0xf80358003e141e000f81758003e14c6000f835e8003e1316000f83898003e00aa000f835c8003e0392000f802b8003e00a6))))
def a3 : List (Nat × Nat) := [(7,0xba05540e201e40b404101d80bc03a018), (53,0x5d02aa07100f206102080ec03a018), (62,0x35784b81e00e003301900c003e01d80c005e00e), (80,0x1ac0cba1c407f836813e09904301840a2011), (111,0xbf01c409b044015e09601f00e00600200088038018007), (112,0x1c407803801020790300104058011), (132,0xd5c1c40bc04701c00be05c02b41540a904b02000f206002d01580780380100074034014), (139,0xbf05540e204b825011007802b41540a802080bc02200a)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398010800e6007200a98025802a6074a00a98006829ba00db098b0036c283c00db05c704df401a6141e006981c9801a603f600698174801a614c60069835e801a6131600698175801a60e260069802a801a603920069802b801a600a600698210801a612d60069851e801a607ce006981dd801a60b06006981ca801a60f3e00698359801a6021600698366801a603720069815b801a6055e006982e4801a60712006981a0801a613ba00698421801a6072e00698403801a606fe006981c1801a6073a00698034801b60a32006d8247801b60922006d81d2801b6037e006d801c801b60b1a006d80ed801b6144a006d81f9801b60646006d817f801b6071e006d80e6801b612a2006d81a2801b607d2006d80d3801b610be006d81d0801b60d56006d836e816aa007305c9001cc0e2400730393001cc07ec00730a3d001cc201c0073037f001cc0e7400730383001cc1dbc00730863001cc03bc0073005f001cc014c007302ef001cc00e400db0a2704e0401a60b92006981c4801a6141e006981c9801a603f600698174801a614c60069835e801a6131600698175801a60e260069851e801a6100e006981bf801a6073a006981c1801a607ce006981dd801a60b06006983b7801a610c600698153801a6072a0069802b801a60f3e00698359801a6021600698157801a601de00698074801a600da0069802f801a600a6006981a0801a613ba00698210801a60a4200698421801a6072e006980e3801a600a200698054801a6037e00698006801a60056006981d2801a614a60069801c801a60b1a006980ed801a607e6006980e6801a607d200698098801a6076a00698038801a60e0a00698394801a612fa00698161801a60c6e006981fb801a6098a00688098c0e5c026303950098c215c0263073702d5400e607ce003981dd800e60872003983b7800e610c600398366800e60b9200398421800e60852003981cb800e6072a003981c9800e601b200398010800e609c600398025800e6039e0039801c804c60582013180a0804c60e3a0131824c804c6115e01318038804c611be013181da804c61222013184b9804c60c5a02408054c160c015303950054c1acc0153010b0054c1724015301fb0054c298c015306bd0054c262c015303930054c0ba4015304210054c210c015303970054c283c015308150054c29bc015304950054c012c015309f50054c01c4015300730054c07e4015300d90054c035c015300a90098c0ed4026303a50098c1cb4026308330098c0edc0263038f0098c14dc026301a7034f400de00d600378507800de05d600378531800de0d7a003784c5800de0e260037802a800de0d72003780e4800de00ae00378029800de0842003784b5800de01060037802d800de006e01318070804c60a3e013183348103a006f000f001bc01ac006f0a0f001bc0bac006f0a63001bc1af4006f098b001bc1c4c006f0055001bc1ae4006f01c9001bc015c006f0053001bc1084006f096b001bc020c006f0061001bc0164006f0395001bc0d04006f09dd001bc0e4c006f02e9001bc0e5c006f00370098c07040263013100a6c103c029b044100a6c1664029b051f00a6c0094029b02cb00a6c1404029b06b300a6c0dac029b010b00a6c07f4029b014d00ecc0e1c03b3054500ecc0e0c03b3037f00ecc0dec03b3053f00ecc201c03b3054900ecc1d9403b3070d00ecc14f403b3011b00ecc1fb403b3098100ecc16bc06e1014d83248053605aa014d8173805360b92014d81c480536072a014d81a0805360726014d81f3805360b1a014d81dd8053601b2014d837a8053614d2014d82518053606fe014d80568201a02630a0f0098c0bac02630a630098c1af40263098b0098c1c4c026300550098c0724026300570098c014c026304210098c25ac026300ef0098c016c026300590098c2774026303930098c0ba4026305210098c0e5c026303950098c06dc026302b10098c1f44026305150098c0024026306690098c0b4c026306b30098c071c026300510098c1b64026306cd0098c16ac026301e30098c07940263013100a6c0e1c029b038300a6c0dfc029b037b00a6c14fc029b080700a6c1524029b061500a6c1d7c029b05c700a6c2134029b012900a6c1f5c029b056d00a6c26fc029b01cf00a6c011c029b041500a6c1514029b035f0491404c603ca013181ca804c60d6601318085804c60d9a013180fd804c601de013181a0804c60852013181cb804c60726013181f3804c60ede013181dd804c610c60131821c804c60dea01318088804c611be01318448804c603b601318197804c6144e013184e0804c6068a013180d3804c60806013181ad804c60296013183f3804c60e06013184a7804c60dc201318098805360282014d8433813aa022300d50269402a6072a00a98359802a6021600a981a0802a614c600a9835e802a6131600a98507802a602f200a98448802a6076a00a98197802a602c200a98206802a603760452801bc003c006f006b001bc283c006f02eb001bc298c006f06bd001bc262c006f0713001bc0154006f06b9001bc0724006f0057001bc014c006f0421001bc25ac006f05b1001bc020c006f0395001bc0d04006f09dd001bc0e4c006f02e9001bc1484006f00370054c103c015306490054c001c015302e70054c070c015302d50054c1444015304970054c06ec015300a90088c077c022304510088c114c022301110227402a60c4200a98484802a6097e00a9806c802a60abe00a981e2802a6077600a9825a802a6015a06f4801bc1724006f00ef001bc016c006f0053001bc0154006f0843001bc0e5c006f0395001bc0e4c006f01b7001bc1f44006f0515001bc0024006f0669001bc162c006f06b3001bc071c006f0051001bc125c006f06cd001bc042c006f0003001bc0aec006f0807001bc0fcc006f037f001bc0e0c006f0387001bc0f9c006f058d001bc0eec006f00d9001bc10e4006f06f5001bc01c4006f03b5001bc1cdc006f05ab001bc1354006f01e5001bc0d7c11bd) (ReplayFast.packedGroup 4 0xe6072a0039835c800e6141e00398531800e60d7a00398175800e6131600398389800e600ae0039801b800e60f3e00398359800e602160039815b800e6055e00398007800e600d60039802a800e6039200398029800e60842003984b5800e601060039802f800e600b2003984ee800e6072600398174800e6072e0039801c801a6070e006981c1801a606fe006981bd801a60a7e0069806f801a6037e00698006801a60016006982a5801a6100e006982a4801a60c2a006983af801a60b8e006984dc801a600da006981a1801a602520069827e801a60fae0069837c801a6039a00698486801a604fe006981f4801a60f0a0069847381d8a00730037001cc003c0073006b001cc283c007302eb001cc298c007306bd001cc262c00730713001cc0154007306b9001cc072400730057001cc014c00730421001cc25ac00730083001cc017c0073005b001cc0e4c007302e9001cc210c007303e7001cc0eec007306f5001cc00e400d3000b0034c205400d30a6f0034c012c00d300d70034c292400d300b30034c00fc08a900398531800e60d7a0039815b800e600da003981ca800e6141e00398175800e6131600398389800e600ae003983cf800e60d6600398085800e600aa003980e4800e600a600398210800e612d6003982e4800e600be003981a0800e613ba003981c9800e605d200398421800e6100e00398034800e606fe0039816a800e60706003982c6800e601b2))
def a4 : List (Nat × Nat) := [(27,0xba05540e201e40b404101d8074030006), (28,0x1740aa81c404001e40b404101d807403000e), (54,0x5540e202000f207102080a402200a), (136,0xbf01fc0f4079038817807c037), (152,0x7101a80cf04f8268132084)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f8174801fe14c6007f835e801fe1316007f8175801fe0e26007f8041801fe00aa007f835c801fe0392007f802b801fe00a6007f84b5801fe00d6007f8007801fe13be007f81ca801fe05f6007f84c4801fe0d66007f8085801fe006e007f8074801fe0cbe007f8290801fe0d9a007f8449801fe0072007f8034801fe081e007f8013801fe05ea007f8178801fe00b6007f8054801fe0016007f8309801fe0cd6007f840a801fe05ce007f803f8039e007e00e7838f81c72015303970054c283c015302eb0054c298c015306bd0054c262c015307130054c01540153000f0054c03a40153065f0054c01ac015306b90054c0724015300570054c014c015304210054c25ac015303e70054c0eec015305830054c0e3c015303450054c020c015303950054c0bec015309890054c1acc0153010b0054c00dc015303930054c0ba4015309df0054c1484015306cd0054c224c015300390054c01a40153006d0054c103c015301b90054c009c015301e10054c0bd4015302f10054c1724015303890054c03bc015300d30054c0184015303410054c2774015304290054c201c0153037f0054c0e0c015300870054c06fc0153000d0054c0e94015300a90073c0b9c01cf04370073c053401cf01a70073c01fc01cf071d0073c039c031b0a4500c6c0dac031b00ab00c6c074c031b039d00c6c052c031b07ed00c6c16bc0d55007f8507801fe13ba007f81c9801fe05ce007f821b801fe0386007f8029801fe072a007f81a0801fe1316007f8174801fe014e007f83c3801fe094a007f8024801fe008e007f80ef801fe08a6007f80dd801fe0932007f8284801fe00ee007f8038801fe08d2007f803f8124a029b058300a6c10e4029b02a900a6c0bec029b086300a6c07ec029b039300a6c237c029b0a5500a6c22bc029b00d500a6c0394029b04bb00a6c0fbc07d500a981c1802a6072e00a981a2802a6087200a98366802a605f600a98431802a6004e00a982e4802a6071200a981c2802a6070200a981be802a6085200a981ca802a609ae00a98247802a606d600a980f1802a6118200a980e9802a611be00a980d3802a6029600a983a9802a6023a00a98355802a6123200a98488802a608c600a98346802a607d200a980f9802a610ba00a981ce802a60fca03b48043c1244010f05110043c125c010f01c30043c0e74010f01bb0043c1fb408a500698207801a600be0069802c801a600a6006981cb801a607260069837a801a604ea0069814a801a60776006981a2801a607ce006981c3801a60706006981bf801a606f60069806f801a6037e00698006801a60016006984b6801a604ce00698403801a6031e00698094801a61372006980e68111a00730a0f001cc0bac0073098b001cc1c4c00730055001cc03a40073065f001cc277c0073040f001cc009c00730559001cc07ec0073005d001cc016400730053001cc277400730421001cc148400730397001cc0e5400730393001cc075c0073003d001cc163c007304d9001cc00d4007301d3001cc12dc007301f3001cc00e400d300c10034c02f400d300690043c0e1c010f05450043c0e0c010f037f0043c0dec010f05cb0043c045c010f03430043c0cc4010f00870054c06fc0153000d0054c111c0153054b0054c06340153018f0054c11e40153099703414021e070e008781c18021e06fe008781bd8021e092e008781b78021e030a054a8034c1b3400d301fb0034c108400d304290034c0e5c00d303930034c0f9c00d3007d0034c0eec00d300a70034c1e1c00d303210034c160c00d30a550034c07e400d3038f0034c069c00d303450034c052c00d3011d0231400e600aa003984ef800e60b1e0039802e800e600b20039837a800e60efe00398133800e6052a003981dd800e611c2003981f3800e604a2003981c3800e606620039801c801a6037e00698006801a60f0a096c801cc0e0c0073037f001cc0dec00730397001cc0d0c00730055001cc277c0073040f001cc014c00730395001cc1a4400730497001cc021c0073018504b6400de004e003780f0800de0b92003781c4800de141e00378175800de131600378389800de00c200378029800de00aa003781ca800de0682003784ee800de0842003781cb800de0c9200378003800de0a3e003780e1800de0d2200378411800de010e00378020800de059600378288800de092e003780dd800de08a6003780ef800de0fda003781ce800de04fa0037813f800de06fe003783d5816f2001f006b0007c283c001f02eb0007c298c001f06bd0007c262c001f07130007c0154001f06b90007c0724001f00570007c014c001f04210007c25ac001f00830007c07ec001f03970007c0e54001f000f001bc00dc0073079f001cc1acc007306cd001cc00e400d302030034c252400d300f70034c264c00d300f10034c038400d302750034c0a5400d309410034c069c00d301e30034c120c00d307eb0034c0d6c00d3086d0034c217c1209003981ca800e60d7200398507800e614c60039835e800e605d6003984c5800e60e260039802b800e6006e003983cf800e60d6600398085800e60d9a0039815b800e6001e0039802a800e6039200398029800e60842003984b5800e600d6003982ac800e601060039802f800e60682003981c9800e605d200398421800e60852003981cb800e60072006980e0801a6002200698163801a6058a00698025801a603f20069806c801a601ae0069806a801a6028200698034802a6070e00a982a2802a6070600a981bf802a606f600a9829f802a60ef200a98093802a60a8e00a981d8802a600da00a98315802a6124600a9826a802a602f200a980a48118a00d303950034c042c00d305c90034c07ec00d30a0f0034c0bac00d3098b0034c1c4c00d303930034c0ba400d304210034c0e5c00d303e70034c163400d303bb0034c076c00d302d50034c10e400d306f50034c237c00d30a3d0034c01b400d3085f0034c16ac00d301c70034c046c00d306130034c215400d308070034c257406fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6cd0008c224c002300270008c0bd4002302f10008c23b4002300e90008c017c0023005b0008c2774002303930008c0ba4002308430008c0e5c0023065f0008c00e40023007f0008c070400230011005ac0b1c016b02bd005ac0b14016b004b005ac07e4016b00d7005ac0354016b00e7005ac002c016b0613005ac19ac016b07e3005ac0b8c016b02e7005ac00fc016b04a7005ac0634016b0077005ac02d4019f00cf00ecc0f5c03b30493025240636015202948073c0e5401cf010b0073c1b3401cf05c90073c0e2401cf03850073c0e0401cf037d0073c0d0401cf04290073c0e5c01cf0a0f0073c270401cf03450073c02a401cf006d0073c201c01cf037f0073c0e0c01cf03870073c0ed401cf03e70073c0eec01cf04390073c237c01cf01a70073c135401cf01790073c1aac01cf04630073c16b401cf0359042e402a604ea00a98146802a6052e00a980cb802a602f200a980d38118a00ff0a63003fc1af400ff0083003fc283c00ff02eb003fc262c00ff0713003fc015400ff06b9003fc072400ff0057003fc014c00ff0421003fc25ac00ff006b003fc003c00ff02fb003fc262400ff06b3003fc148400ff06cd003fc0e5400ff0893003fc042c00ff0037003fc00e400ff00e9003fc197c00ff09df003fc103c00ff005f003fc0e4c00ff02e9003fc01a400ff006d003fc01fc015303870054c0e0c0153037f0054c0dec0153053f0054c201c0153000b006f401fe141e007f8210801fe0726) (ReplayFast.packedGroup 2 0x230a0f0008c0bac00230a630008c1af40023098b0008c1c4c002300550008c003c002309df0008c1ae4002300830008c0724002300570008c014c002304210008c25ac0023006b0008c0e54002302fb0008c2624002306b30008c042c002300370008c103c002301b90008c14840023))))
def a5 : List (Nat × Nat) := [(7,0x5d02aa07100f205a02080ec03a018), (8,0x5d02aa071010007902080ec03a018), (52,0x1550388141078038012c07c038018007c03801800b804001d0088038014004), (67,0x344197423811006d02e013209601e00c004001d00d004401c00c), (84,0x7e83d81e00e005f02ec13e07e038018009c02e), (166,0xe061c40bf05e01fc0e004001e40e8071030016c07c03b)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb58198802d60c5a09e68049c024c0e7d00ab803c802ae105200ab830a802ae0ebe00ab83c5802ae0d4200ab8189821ba012703950049c042c012706cd0049c0e24012703850049c0e040127037d0049c0e5c012703930049c14e4012707790049c047c0127062d0049c024c0157068d01f44024e03f2009382a48024e06f6009381bf8024e07060093839c8024e1306009384908024e076a0093828181d0a00730a0f001cc0bac00730a63001cc1af40073098b001cc1c4c00730053001cc183400730797001cc01e4007300f9001cc003c007300c5001cc016c007303db001cc293400730903001cc034c0073005f001cc017400730393001cc0ba400730421001cc148400730843001cc1b0c00730601001cc1abc00730373001cc1ccc007302cd001cc2454007309c9001cc25f4007303d5001cc0f74007304cf001cc1e2c0073075b001cc02ac096900378507800de072600378174800de01f200378175800de14c60037835e800de131600378389800de0db600378526800de10c600378062800de00b6003781ed800de14ce00378481800de00ae003784ee800de0842003781d1800de1432003781c3800de0706003781bf800de06f6003782a4800de006e0039805a800e6127a0039801c8024e0ee6009383f98024e0046009382988024e0e92009383d68024e0b46009382cf8024e059e0093834e8024e0f1a009380f28024e0c560093841c8233a00730a0f001cc0e4c007302e9001cc298c007306bd001cc2774007302eb001cc262c00730713001cc240c00730a4d001cc299c007300c5001cc03e4007306db001cc218c007303a3001cc02d40073093d001cc00dc007301c1001cc0e5c0073005b001cc0f6c00730a19001cc0e1c00730383001cc0dfc0073037b001cc152400730343001cc079c007308c5001cc0e2400730385001cc0e04007301fb001cc016400730395001cc0d0400730521001cc10a4007306cd001cc042c007300cf001cc1d0400730807001cc04a400730775001cc00e4012701bf0049c0034012700170049c1afc012706f90049c1e14012704fd0049c14f40127033b0049c0734012703350049c239c0127044d0049c12a4012704770049c2154012701cf0049c2754012701a300a0400e6143200398507800e6072600398174800e601f200398175800e614c60039835e800e6131600398389800e60db600398062800e614ce00398526800e6120600398051800e600aa0039846b800e600720093843b8024e0a8a0093803d8024e012609008067c0e54019f010b0067c283c019f03930067c0ba4019f0a630067c1af4019f09dd0067c0bac019f098b0067c1c4c019f09030067c2934019f0a670067c0314019f00f90067c1b6c019f08630067c0e8c019f00b50067c24f4019f00370067c0704019f005b0067c0f6c019f0a190067c0e1c019f03830067c0dfc019f037b0067c1524019f00590067c0054019f05450067c00e4019f01bf0067c0034019f00170067c1afc019f007f0035402d6072600b583c0802d6139200b581668168a00ff01cd003fc0cc400ff070102a3401ae072e006b81a1801ae072a006b81a0801ae0852006b8201801ae0f0a006b842b801ae028a05aa801cc1b34007302eb001cc298c007306bd001cc262c00730a0f001cc1c4c0073005b001cc0f6c00730a19001cc0e1c00730383001cc0dfc0073037b001cc152400730393001cc0ba4007300f9001cc1b6c007301e7001cc031400730a67001cc293400730903001cc07ec007300a3001cc017c00730055001cc277400730521001cc235c00730569001cc1ccc00730877001cc24f400730373001cc01ec007300d9001cc1abc007304bf001cc0b64007302e7001cc07dc007309bb001cc124400730595001cc078c007301c7001cc1afc00730485001cc135408ed00378175800de14c60037835e800de131600378507800de0e260037802d800de07b60037850c800de070e003781c1800de06fe003781bd800de0a9200378526800de10c6003781d1800de072600378174800de01f20037836d800de03ce00378462800de0712003781c2800de070200378062800de14ce00378481800de01d20037802c800de00ae00378029800de00aa00378210800de0a42003783cb800de0d7e0037801b800e60e8200398403800e613960039849e800e60072006b83b9801ae0046006b8298801ae0d3205a2801cc0e5c00730129001cc1b8c00730343001cc07ec00730395001cc0d0400730429001cc042c00730775001cc00e400d701bf0035c13f400d707850035c0cec00d701cd0035c0cd400d707650035c239c00d7053d0035c11dc00d7044d0035c275400d708550035c049c00d701a300a0400e611ae00398288800e6092e0039843b800e60a7a003980dd800e603ba003983f6800e610aa003981978114a006f0a63001bc1af4006f098b001bc283c006f02eb001bc1c4c006f0053001bc1e5c006f06bf001bc016c006f03db001bc2864006f0387001bc0e0c006f037f001bc0dec006f0549001bc079c006f01fb001bc0154006f0395001bc0d04006f0393001bc0ba4006f0421001bc1484006f01d7001bc26cc006f06c3001bc1acc006f06af001bc1b34006f010b001bc0dcc006f0733001bc0b34006f08d7001bc247c006f09c9001bc06fc006f01e3001bc0814006f018f001bc0044006f05cf001bc11d4006f0427001bc074c0f95001180c7800460852001181cb80046072a00118198800460f0a001182f380046028e001180968004606b2001182228004610ce001184298004608ee001180cf80502001f00830007c07ec001f0a0f0007c0bac001f0a630007c1af4001f098b0007c1c4c001f005b0007c015c001f00530007c0154001f06b90007c1084001f03970007c0724001f096b0007c01ac001f000f0008c009c00230011001bc080c006f0949001bc03dc006f0993001bc03c4006f00e1001bc0a54006f01a7001bc2504006f000b001bc078c006f0491001bc1114006f02e3001bc07c4094d) (ReplayFast.packedGroup 3 0xa3d0073c02ac01cf038f0073c12d401cf07810073c272401cf02cd01e24033e072a00cf80858033e068200cf85078033e13ba00cf82108033e072e00cf80678039e070e00e782a58039e070600e781bf8039e06f600e7829f8039e100e00e782a48039e025200e783d58039e0f0a00e780ef8039e067204528067c03e4019f01e70067c0e24019f01fb0067c03bc019f00d30067c0164019f0a0f0067c2774019f098b0067c0e4c019f02e90067c1084019f05210067c0e54019f0a630067c28f4019f00ab0067c201c019f037f0067c0e0c019f039d0067c0e94019f03950067c042c019f03410067c0e5c019f00930067c02d4019f07450067c04a4019f07750067c1e14019f07ed0067c0ce408a5))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe780748039e01a600e7802c8039e13ba00e782108039e072a00e780738051e070e014781c18051e06fe014784038051e0c2a014783af8051e1396014783c58051e0f56014783508051e071e0147803d8051e062605788073c079c01cf00c50073c299c01cf0a4d0073c240c01cf01fb0073c034c01cf00590073c0e5401cf03930073c22fc01cf) (ReplayFast.packedGroup 1 0xe785318039e0d7a00e7803c8039e141e00e781c98039e05d200e7807c8039e05d600e784c58039e0e2600e7836d8039e00b600e781ed8039e149a))))
def a6 : List (Nat × Nat) := [(7,0x2e8155038807902080ec03a018), (8,0x7101fa0f807803801b80cd06002f81700ad054825811803b), (27,0x2e815543880f004c81e40e006102d010407601d), (28,0x1740388079038818408203b017807403000e), (53,0x7101fa0cf06682b414809f04c823811803b), (63,0x2fc04a015a0a501b80bc022008), (73,0x1ac0aaa1c40bf03f419a0c906002b013e09904802300e206101f00b8058028), (85,0xd5e1780b804a016e08003c81c80e206101c00dc060029008802800c004), (90,0xe203f419a0c905682a4118088), (103,0xd605550e205041fa09f04c823011007903901c40c205a026010405c02c008802800c004), (115,0x5d02aa87101f807903881840b40410170074030009)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b80e0801ee0fe6007b8009801ee00f6009380df8024e001a0093800b8024e0d7e0093837c8024e09fa009384a58024e10b20093820a8024e1252009380938024e02d200938432821e200f700c5003dc299c00f70a4d003dc240c00f708d7003dc25bc00f70733003dc27c400f70373003dc21dc00f706af003dc0b6407e1003983fa800e60d3200398024800e6003e003982d1800e605aa0039826e81412006f02eb001bc298c006f06bd001bc262c006f0a0f001bc1c4c006f005b001bc003c006f03db001bc2934006f0083001bc03bc006f0061001bc0174006f0059001bc0154006f0393001bc0ba4006f0421001bc1484006f0397001bc03e4006f0037001cc0bf400730027001cc0214007306fb001cc06d400730733001cc003400730373001cc1abc0073030b001cc0b64007302db001cc0c340073036b001cc0c24007304e7001cc01e40073006f001cc007400730019001cc2864007306bf001cc255c007305a7001cc0e1c007305bd001cc0e0c06fd0037807c800de001e00378526800de10c600378062800de05d600378531800de0d7a003784c5800de141e00378389800de00b6003781ed800de14ce00378481800de118a00378041800de01a600378030800de00be0037802b800de00aa003784ee800de0d72003781c9800de05d200378210800de0a4200378421800de072e003781ca800de006e0039803c800e60072007b803d8024e0136009384038024e06fe009381c18024e070e0093845f8024e01ce00938049802ee0d5e00bb8359802ee06e600bb8011802ee0a6200bb8509802ee0e6600bb84f9802ee09ca00bb850e802ee123e00bb848a802ee0d3a00bb83c6802ee12fa00bb81c7802ee10de00bb80f2802ee072200bb81a2802ee10a200bb8364802ee034e00bb830f802ee145e00bb80f9802ee12220462804dc298c013706bd004dc283c013709b3004dc026c0d65007b8507801ee0726007b8174801ee01f2007b8175801ee1316007b8389801ee0db6007b802c801ee00aa007b84ee801ee0842007b8414801ee137e007b83d5801ee002e007b803d802ee11ae03d28049c298c012706bd0049c01e4012700f90049c079c012708c50049c0e24012700c50049c0bac0127098b0049c283c012707130049c016c012703db0049c299c01270a4d0049c240c012701fb0049c03bc012700d30049c017c012700590049c0154012709dd0049c0e4c012702e90049c1084012705210049c210c012703970049c0e54012708bf0049c28f4012700ab0049c039c012708070049c1abc0127037f0049c0dcc012703830049c0e74012707330049c0b34012702d10049c235c012709150049c2724012705190049c25f4012701bf0049c21bc0127038f0049c0e94012708af0049c033c01270093005dc0e44017700fd005dc040401770103005dc069c017706ab005dc1c340e89009b801c8026e0382009b85318026e0d7a009b835c8026e0106009b80078026e006e009b803c8026e141e009b81c98026e05d2009b807c8026e05d6009b84c58026e0e26009b836d8026e03ce009b802d8026e07b6009b85268026e03f6009b80518026e00b2009b84ee8026e0842009b82908026e002a009b80a38026e070e009b82a28026e0706009b81bf8026e06f6009b82a48026e013600bb823c802ee031a00bb80df802ee001a00bb800b802ee0a9600bb84df802ee00fe00bb82a3802ee034600bb829e802ee0c8e00bb83e3802ee0f2600bb8190802ee03e600bb8022802ee017601d9805f80766017a01d980f280766142e01d982bc80766134a039080d1c0e5c0347034300d1c0e540347010300d1c13e40347086500d1c111c0347087900d1c0514034701e300d1c16ac034701e501b240636141e018d81c98063605d2018d807c8063605d6018d8531806360d7a018d84c5806360e26018d836d8063600be018d802a806360842018d846b806360ad2018d839980636071e018d81b9806360d6e018d83578063600f6018d816c80636082606c6804dc0bac01370a63004dc1af40137098b004dc283c01370713004dc016c0137000f004dc0f6c013706b9004dc020c01370037004dc051c01370387004dc0e0c0137037f004dc0dec01370549004dc00e401370015004dc1514013701c1004dc016401370393004dc026c031b01bf00c6c0034031b001700c6c152c031b007f00354051e14c60147835e8051e00f20147807c8051e018a014785338051e149a014784818051e141e014781758051e1316014783898051e01a60147802f8051e0726014781748051e0842014784218051e01ce014783578051e06e6014783998051e059a014781688051e122a014784be8051e145a086e804dc0e5c01370345004dc00e401370a63004dc1af401370015004dc075c013701c1004dc1ae401370083004dc003c01370037004dc01e4013700c5004dc240c01370a0f004dc0bac0137098b004dc1c4c0137005b004dc016401370053004dc015401370395004dc0d04013709dd004dc0e4c013702e9004dc10a4013708d7004dc1b0401370733004dc0dcc013706af004dc0b5c01370829004dc039c01370387004dc151401370383004dc0dfc0137037b004dc1d8401370547004dc0cc401370403004dc215c013705ab004dc071c01370491004dc0b9c013701c3004dc191c013500e783128039e05b200e785078039e072600e781748039e01f200e781758039e0db600e780518039e00be00e782978039e0826092e801cc298c007306bd001cc1ae400730083001cc003c00730037001cc01e400730a0f001cc0e4c007302e9001cc03e4007302eb001cc262c00730713001cc1b6c007300c5001cc016c007303db001cc299c00730a4d001cc240c007308c5001cc018400730057001cc014c00730421001cc1e5c0073060d001cc1254007301bb001cc06fc007300390073c039c028f01ff00a3c033c028f06b300a3c008c028f053100a3c1594028f069900a3c0f44028f03d300a3c0b6c028f030f00a3c13dc06d5) (ReplayFast.packedGroup 3 0x421003dc148400f70395003dc1c5c00f706af003dc0dcc00f70733003dc0b3400f702d1003dc0be400f70831003dc0eec00f707c3003dc1e1c00f70795003dc011c00f706bb003dc109c00f701d30084400e6118a003981c4800e6070a003981c0800e6149a00398431800e6018a00398175800e614c60039835e800e6131600398507800e60e260039802d800e607b600398533800e612060039802f800e600ae0039802a800e613ba003981c9800e605d200398210800e6072e003981ca800e60746003983b8800e614320039844a800e6070e003983b9800e6070600398011800e61366003981bf800e60e82003981bd800e6100e00398371800e60a92003984d1800e6068600398094800e60072))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9383128024e07ea009381f98024e07760093805f8024e0abe0093835a8024e01b2009382178024e09aa0093825f8024e038e009381738124200f7093b003dc0bac00f70a63003dc1af400f7098b003dc283c00f70713003dc016c00f703db003dc1cec00f700f7003dc293400f70863003dc017400f70055003dc277400f70393003dc0ba400f7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9384c58024e0e260093802f8024e00ba0093802a8024e13ba009381c98024e05d2009382108024e10860093846b8024e0e66009381b98024e0d5e0093816b8024e05b2) (ReplayFast.packedGroup 0 0x9383668024e01ee009385078024e05d6009385318024e0d7a))))))
def a7 : List (Nat × Nat) := [(27,0x2e807100f206102080ec03a018), (28,0x2e815543880f004c81e40e006002d010407601d), (61,0x2e815543880e005f02e012c07903881800b404101d80bc03a00e), (73,0x2e815543880e0067827c12c08e03c81c40c005a02080bc03a00c), (115,0xd5e1c40a081e40c205a028010404601d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a5001bc103c006f00c9001bc00c4006f09ab001bc26e4006f01cd001bc19dc006f039b001bc2284006f0345001bc100c006f077d001bc26a4006f064f001bc1e8c006f039d001bc071c006f03e9001bc04c4006f0265001bc01bc0b09002185078008605d6002181c98008605d200218531800860d7a002184c5800860e26002185328008606fe002181c180086070e002181f3800860b3e0021842080086131a00218290800861132002181cc800860b060021820e800860712002181c2800860702002181ca800860216002180e58008600c20021802c8008600a60021802a80086068200218210800860852002181cb800860392002182b48008607360021845080086068a002183be80086003e002180648008613560021845d8008604ba002181ce800860042003780e0800de006e003982cc800e6076a003980c8800e602aa003984c0800e60072007b815b801ee004a007b8165801ee06e2007b8348801ee06d6007b82d7801ee03c6007b8046801ee03fa007b80b0801ee074a007b83a9801ee10ae088c801cc0ed40073040f001cc26e4007307a1001cc0734007303a5001cc100c10e100378507800de05d6003784c5800de0e260037802a800de072600378174800de108600378157800de056200378169800de00260037816e800de0db2003782ca800de0af600628010c0e24004308bb0010c0e74004303830010c1e5c004304950010c125c004303a50010c01bc004305c70010c0ed4004300250010c0644004300870010c0d1c10e1001f85078007e05d6001f84c58007e0e26001f802f8007e00b6001f80298007e00aa001f81c98007e05d2001f82108007e1086001f828f8007e0cd2001f84a08007e081e001f80458007e102a001f85378007e0a5e001f806e8012a003b000f000ec1ae4003b0a63000ec1af4003b01c9000ec283c003b003d000ec29d4003b001d000fc0dfc003f037b000fc02dc003f09ab02a4400760a42001d8531800760d7a001d844c800760732001d82c180076141e001d8175800761316001d8389800760146001d802f8007600ba001d802a800760726001d8174800760842001d842180076072e001d81c180076070e001d84c680076003e001d8004800760b1e001d82078007609b2001d801a80076009a001d83d1800760a5e001d80108007614fa001d8217800760826001d8181800760966001d800e81422003f0383000fc0e1c003f03e7000fc167c003f0841000fc1484003f0899000fc0e64003f0583000fc1074003f0389000fc0e54003f010b000fc283c003f02eb000fc262c003f0713000fc0174003f0053000fc0154003f0341000fc0e5c003f0393000fc15a4003f039b000fc2284003f077d000fc28dc003f0013000fc103c003f04d9000fc074c003f004d000fc1dd4003f058f00434004e141e001381758004e1316001383898004e01de0013802a8004e0726001381748004e0842001384218004e072e0013828a8004e05a6001381708004e00a20013836c8004e0af60013821e814ba001f0a0f0007c0bac001f0a630007c1af4001f098b0007c1c4c001f00610007c016c001f00590007c015c001f00550007c0e4c001f02e90007c1084001f00830007c003c002708c50009c0f6c002700370009c004c003f02fd000fc0784003f0027000fc1ccc003f0373000fc1abc003f02db000fc208c003f082d000fc0dac003f0691000fc123c003f0309000fc038c003f01bf000fc0034003f01c3000fc007c007306b3001cc26cc00730825001cc180c00730017001cc169c00730807001cc0dfc00730383001cc0e1c007303b5001cc24ec007308bf001cc28c41441001f80fd8007e072a001f835c8007e0682001f82908007e0852001f81cb8007e0d9a001f844a8007e0216001f839d8007e0ee2001f835a8007e0e8e001f811b8007e0686001f80498007e0d76001f81988007e0d1e001f80088007e0806001f80d88007e10aa001f842f81bca002700370009c003c002700c50009c0bac00270a630009c1af40027098b0009c283c002707130009c016c002703db0009c299c00270a4d0009c240c002700830009c034c0027005f0009c015c002700550009c2774002706b90009c0e4c002702e90009c1084002708430009c0e54002700390009c03dc002700930009c01ec002706b30009c008c002709b30009c201c0027037f0009c0e0c002703870009c24ec0027001f0009c004c019f009b0067c0034019f00190067c02ec019f06af0067c0dcc019f07330067c0b34019f02f30067c0be4019f091f0067c1a74019f05890067c2454019f097d0067c26140dcd00bb802f802ee108600bb816b802ee05b200bb8312802ee07e600bb83d4814ba013708d7004dc25bc01370733004dc27c401370373004dc1abc013702d9004dc1894013707a902974007e00ae001f83fa8007e0d32001f80248007e003e009b84f98026e09c6009b81b98026e0cb6009b83578026e07e6009b8312814ba00f702eb003dc298c00f706bd003dc262c00f70a0f003dc1c4c00f7005b003dc0f6c00f70895003dc01ec0137073b004dc1aec01370803039e4024e01ee009385268024e01a6009380308024e00b2009385078024e14c60093835e8024e13ba009384c58024e0726009381748024e0842009381ca8024e1052009383748024e137e009383d58024e015a0093830a8024e0d5e009380028024e06e6009383998024e05e6009381688024e05f2009382498024e148a03d6803dc225400f7093b003dc0e1c00f70383003dc0dfc00f7037b003dc0e5c00f702eb003dc298c00f706bd003dc262c00f70a0f003dc1c4c00f7005b003dc0f6c00f7073b003dc0d0c00f70937003dc0e5400f7010b003dc1b3400f70039003dc031400f701fb003dc016400f70341003dc0dd400f70521003dc0e4c00f7007b0049c0704012708ff0049c151401270093004dc06fc0137000d004dc005c0137054b004dc01fc0137006b004dc11e401370763004dc265c013704d5004dc051409f9) (ReplayFast.packedGroup 4 0xf70383003dc283c00f70a63003dc1af400f7098b003dc0bac00f70713003dc014c00f7045b003dc079c00f70991003dc15a400f7059f003dc210400f70395003dc042c00f706cd003dc03bc00f7005d003dc015400f70393003dc0ba400f70421003dc148400f70397003dc072400f702af003dc145400f702d3003dc071c00f70051003dc013400f706d9003dc165400f70021003dc070400f70015003dc266400f7007b0041c0e6c0107038f0041c1c94010705830041c13540107041d01da401ee03ce007b8077801ee00ba007b81ca801ee0072007b820e801ee0bd2007b82c1801ee1092007b81cc801ee0bca007b83e280e4200730383001cc0e24007303a5001cc0ed40073039d001cc215c0073032f001cc0584006f035b03774008603ce002181ca800860726002180e480086115a0021824a800860936002183bb800860c4e0021804e80086008e002182f28008606be089e800ec003c003b0a0f000ec0bac003b0a63000ec1af4003b098b000ec1c4c003b00e9000ec028c003b0059000ec014c003b0055000ec0e54003b06b9000ec0d04003b0393000ec0ba4003b0521000ec10a4003b0397000ec0724003b0899000ec0e64003b0583000ec1074003b0389000ec0e14003b0381000ec007400430a650010c0dfc004303830010c0e1c004303e70010c26340043059f0010c210400430021001bc06fc006f000d001bc001c006f0009001bc002c006f))
def a8 : List (Nat × Nat) := [(7,0x174038807902080ec03a018), (9,0xe046af0e202000fe065030816808203b00e8044018005), (14,0x1740aa81c4078827c0c205a02080ec03a018), (15,0x702357955038807f030816808203b016807402200c), (16,0x39f955038817e09704401e00c004001f00f4078030817407c03001780a804001d0088038018006), (27,0x1fa0d806a8334192094), (28,0x6b032e83f41be09f04c8138098048), (61,0x3769974ba05540e203c013e09903c018408203b0178074018005), (73,0xba05550e205040f20710300104052018), (77,0x1abcba05550e204d82380e103c8168078038010007c03a00c), (93,0xd5e1c40a081e40b403c01c008c03e01d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d81c9800b6081e002d8324800b60a3e002d8012800b60386002d816a800b60d22002d80f1800b6011a002d8016804260382010981658042606d6010980fe8042600860109803c804260d82010980dd8042608a6010980ef804260966010980f2804260b560109808d8042610ea010981cc804260b0601098294804260a5e010982df8042610aa01098067804260efa01098353804260692010980e7804260fce010980a080426069e010980cf8042612420109844580972008703970021c0d14008703e70021c167c008700a30021c0e54008706f50021c25b4008707770021c14bc008704ef0021c1d4c008703530021c18ac0087082f0021c17ac008705770021c0984008705f30429400b6072e002d81a2800b607ce002d82cf800b601de002d8029800b6072a002d81a0800b60392002d8456800b6092e002d8288800b612da002d8010800b60eee002d80dd800b603fa002d81a9800b608a6002d8417800b602ca02608001c283c000702eb0001c262c000707130001c079c000703e70001c2644000705690001c167c000700ef0001c0154000704210001c1484000703970001c0724000705150001c0b4c000700510001c1b640007008b0001c000c005b002103134000e141e000381758000e1316000383898000e00aa000381698000e0db2000380458000e0562000381578000e0ad2000382d88000e01a6000380298000e0726000381748000e0842000382908000e1086000384568000e00f2000383608000e1092000383df8000e0006002d815d800b60786002d832c800b60c6a002d8319800b6019e002d8266800b609e2002d840281772002b001d000ac0e54002b06b9000ac042c002b06cd000ac003c002b0a0f000ac0bac002b0a63000ac1af4002b098b000ac1c4c002b005d000ac0164002b0053000ac0e5c002b0393000ac075c002b003d000ac29d4002b00150016c0e1c005b03830016c0dfc005b037b0016c1524005b099b0016c0d0c005b002d0021c06fc0087000d0021c00240087054b0021c103c008704d90021c074c008701170021c0614008703310021c174c008704470021c01d4008708650021c14f400870103027c400b6072e002d801e800b6070e002d81c1800b606fe002d81bd800b60a92002d81a1800b6141e002d8175800b61316002d8389800b600ba002d802c800b600a6002d81ca800b60682002d81c9800b60ad2002d822d800b6102e002d829e800b60a8e002d831f800b60206002d80168010e0b1e004382078010e0f2e0043824b8010e09b2004382a58010e03a601848016c00f4005b03870016c0e0c005b037f0016c0dec005b05490016c283c005b098b0016c0bac005b07130016c0174005b00530016c0164005b08170016c151c005b03310016c116c005b053d0016c0e5c005b03430016c03bc005b00550016c1084005b04290016c0e54005b02af0016c1454005b02d30016c071c005b00510016c0134005b05950016c152c005b015b0016c0504005b089d0016c07e4005b012d0016c052c005b01ad0016c06a4005b02a50016c0a84005b00bf01b1400560b62001580f380056141e001581758005614c60015835e800561316001583898005600be0015802e8005600a60015802a800560726001581748005608420015842180056072e001581f38005613220015800a800b60012002d82c7800b6081e002d826c800b6006a002d80e9800b6009a002d8027800b60086002d825b800b60f46002d80168042600f60109803c804260c1a0109805f80426017a0109815f8042600960109818d80426019e010981e7813d2019f00a30067c017c019f0a0f0067c104c019f042f0259401ee03ce007b81f3801ee1322007b82cf801ee0146007b802f801ee141e007b837a801ee0c4e007b8297801ee011e09ba8016c1084005b098b0016c283c005b02eb0016c1c4c005b005d0016c12dc005b01e70016c0f9c005b09910016c0e54005b010b0016c03bc005b00a30016c017c005b00530016c0e4c005b02e90016c1484005b01c90016c1dd4005b00210016c1834005b00bd0016c06ec005b007b0016c0e64005b05830016c164c005b052f0016c2124005b002d04dd401ee03ce007b81ca801ee0682007b82f2801ee10ea007b8342801ee08a6007b80e182122004301ff0010c0f9c0043059f0010c079c004303930010c1bd4004307770010c14bc004305e50010c10f4113d001581f3800560b3e001584208005603ce001584c88005614c60015835e80056007a001585078005605d6001584c5800560e260015802e8005600b20015802980056072a001581a0800560852001581cb800560726001582b480056102e0015803d8005606fe001581bd800560a92001582a3800560686001581988005601f20015800a800860b1e00218207800860f2e002180dc8008609b2002183da8008603a6002183138008612da0021839a81e12002b0a0f000ac298c002b06bd000ac262c002b02eb000ac1c4c002b0053000ac116c002b01e7000ac0f9c002b0991000ac15a4002b059f000ac03bc002b005d000ac0154002b0393000ac0ba4002b0421000ac1484002b0397000ac06dc002b02af000ac1454002b02d3000ac071c002b0051000ac0134002b06d9000ac0084002b00150067c033c133100f98197803e6080600f9819e803e606ae039a8067c0794019f01e70067c0f9c019f09910067c167c019f01d70067c262c019f03930067c0ba4019f05210067c298c019f085f0067c04c4019f00830067c0ed4019f053d0067c232c019f03990067c1ddc019f0a4303be4020e01de0083820e8020e0bb2008382f48020e0b06008384248020e0bda0390803dc283c00f702eb003dc298c00f706bd003dc262c00f70713003dc079c00f70991003dc15a400f7059f003dc0e5400f7010b003dc017400f70053003dc015400f70341003dc0e5c00f70393003dc01ec0107058f0041c103c010704d90041c1ed4010701d30041c0134010705e90041c189c010707750041c0e24010d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10983928042600f2010983da804260b06010980cc80426092a010982078042602820109828080426039e0109836980426019e052e8016c0f9c005b059f0016c283c005b02eb0016c262c005b07130016c017c005b00530016c0154005b03930016c0ba4005b04210016c210c005b03970016c00b4021307a10084c205402130a6f0084c1ed40213004b0084c1bd40213096d0084c1ddc021304ef0084c18ac021300dd0084c14bc0213008b0479400b6072e002d81a2800b60396002d8001800b603ce002d81f3800b61322002d82cf800b6072a002d8085800b60d9a002d8507800b605d6002d84c5800b60e26002d8051800b600c2002d8029800b600aa002d81a0800b60842002d8290800b60852) (ReplayFast.packedGroup 2 0x2d81f3800b60b3e002d8420800b603ce002d84c8800b6072a002d8085800b60d9a002d80e5800b6141e002d8175800b61316002d8389800b600a6002d802a800b60682002d81c9800b605d2002d8421800b60852002d82b4800b60006002d80168042607360109831380426071e))))
def a9 : List (Nat × Nat) := [(1,0x1abcaa81c407801e00c205a02080ec05c01e00e8044018005), (10,0x1740aa81c404f81840b404101d80bc03a018), (16,0x1abc38817e07e83c018009c04001e80f007003081680a803e), (22,0x1abcaa81c4078027c132078030816808203b017007402200c), (33,0xd5e1c40a083f41f40f006e026410007803801840b405402600b0040011), (61,0x35787102820fc07801c00c205a02a010404c01d), (65,0x35887102820fe07802000c205e01c00c0028011), (103,0xe2050410006102b8140082026), (124,0x76906a82f01700b205202640f8078)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f0097c14fc025f037b0097c283c025f02eb0097c262c025f07130097c0164025f03930097c0ba4025f03970097c04bc027301bf009cc003402730007009cc00240273000b009cc152c02730807009cc1524027309b9009cc04a4027301cd03c2404be070e012f81c1804be06fe012f80e5804be141e012f8175804be1316012f8389804be00aa012f81c9804be05d2012f8210804be025e01398169804e600c60139804581b62025f03870097c0e0c025f037f0097c14fc025f037b0097c0e54025f010b0097c017c025f005b0097c0164025f00530097c210c025f03930097c04bc027302b7009cc06e4027307a1009cc205402730a6f009cc037c0273054b009cc012c027301c1009cc1664027301f9009cc151402730779009cc151c02730759009cc26e402730549009cc0734027307350035404be070e012f81c1804be06fe012f829f804be06f6012f81ca804be0216012f8029804be00aa012f81a0804be072e012f8207804be0c92012f828f804be004a012f80e1804be100e012f82a4804be0d22012f845d804be0252012f8046804be0a7a012f83ba804be0a96012f82e0804be0fda012f847480dc200c70a0f0031c0bac00c7098b0031c1c4c00c7005b0031c016400c700550031c0e4c00c702e90031c0abc00c702b10031c19a400c702d30031c201c00c705950031c171c00c702dd0031c141c00c704ab0031c0c4400c500eb800a803ae003a00eb81ca803ae0d7200eb8085803ae0d9a00eb80e5803ae0b6200eb80f3803ae001e00eb8507803ae05d600eb8531803ae0d7a00eb84c5803ae0e2600eb8074803ae01a600eb8051803ae00a600eb802a803ae068200eb8290803ae085200eb81cb803ae07ce00eb82cf803ae132200eb8420803ae005a00eb8003803ae001200eb8207803ae037200eb8075804be01da012f803c804be13c6012f8067804be0236012f80ed804be0c9e012f8512804be0f46012f8368804be0736012f80e3804be03ca012f8392804be0b56012f84b0804be0332012f842a804be0282012f8502804be0272012f84e8804be11960272808dc14bc02370583008dc0e3c023705d1008dc181c0237008f008dc10cc02370567008dc1bf402370365008dc0f2c023703cd008dc1b9c023704bd008dc1e9c09a100ed80f3803b607ce00ed84c8803b60b3e00ed8214803b6072a00ed8507803b60fa600ed83bb803b60c4e00ed83b1803b6144a00ed80cc803b600f600ed80e78050201d70a630075c1af401d706b90075c003c01d7001d0075c005401d7002d0075c002401d700070075c103c01d7000b0075c079c01d703e70075c264401d705b10075c283c01d702eb0075c262c01d707130075c03bc01d700d30075c028c01d7005f0075c014c01d700550075c0e4c01d702e90075c108401d708430075c072401d701090075c01e401d709e30075c033c01d700290075c1e8c01d7052f0075c160c01d703990075c179401d703910075c046c01d7031d0075c0f2c01d7012f0075c1bdc01d7004b0075c03ac01db00ed00a3c1a9411f9012f82cd804be057e012f825e804be0096012f8076812ca02370353008dc15c402370389008dc103c02370053008dc278c02370079008dc0e5c02370345008dc16c4023700ef008dc034c02370061008dc017c02370395008dc0d0402370843008dc0e4c0237036b008dc0ff4023701d3008dc1dd402370875008dc046c025f06f70097c012c025f031b0097c07e4025f03c90097c1194025f04f30097c07b41489011b81c28046e0702011b81be8046e0372011b81ca8046e0216011b80778046e00be011b81a08046e1086011b82148046e072e011b81c98046e0376011b80008046e0b36011b815f8046e08a6011b84038046e0b5a011b80258046e0386011b81978046e06fe011b83558046e0262011b80fc8046e1092011b81c18046e073a011b843e8046e0916011b82f981a02005300090014c001c0053040f0014c262c00530a0f0014c0bac005307130014c014c005309e30014c01e4005303970014c0d14005301bf0014c0e540053010b0014c1b34005300d30014c028c0053005f0014c0d04005303930014c0ba4005304210014c1484005308430014c10a400530a630014c071c00530029008dc00ac02370849008dc0d94023704af008dc0794023701df008dc16ac023701c1008dc1834023701bb008dc0afc02370453008dc012c02370339008dc0cbc0237032d008dc07e4023703a1008dc04c402370739008dc05040237032b008dc1b7402370775008dc069c02370855008dc1aa40237047f008dc127c0237049d008dc176c023701ed008dc07c402370471008dc111c08d501098016804260016010980068042603ce010981f3804261322010985078042605d6010984c5804260e26010980778042600aa01098210804260a42010980e4804260dea010984b6804260212011b83d18046e0042011b82948046e03fa011b80218046e02ce011b80b782152021303e70084c167c021307770084c0d4c021303970084c00b40213000d0084c283c021302eb0084c262c021307130084c25b4021304ef0084c0d140213000b0084c0024021300070084c06fc021301e70084c2644021306cd0084c03bc021300a30084c0164021303950084c0d04021303930084c0ba4021304210084c1484021304290084c072402130a630084c071c021300510084c00ac021300210084c15d4021301db0084c0424023705f1008dc0e840237012b008dc052c02370785008dc1d3c023701cd008dc0cc402370809008dc26e4048d010981ca804260216010981a080426072e0109812d8042604c2010982d98042611c6010982f98042608da010981d08042602620109839c804260e9a010980978042608de010981a880da2008f03530023c0e5c008f03450023c103c008f06cd0023c0e54008f03410023c10a4008f03930023c073c008f00470084c00c4021305b50084c0d7c021305ad0084c2154021301e50084c0e84021301ab0084c1b740b55) (ReplayFast.packedGroup 4 0xc7012f0031c0e1c00c703830031c0dfc00c7053f0031c0dec00c703950031c042c00c706cd0031c283c00c702eb0031c262c00c707130031c03a400c700590031c014c00c700550031c0d0400c703930031c0ba400c704290031c0e5c00c70063009cc06fc0273000d009cc001c02730009009cc002c0273054b009cc103c02730807009cc1524027309b9009cc0d0c02730129009cc073402730677009cc13f402730447009cc219402730127009cc050402730883009cc066c02730545009cc0a840273007102c24018e025e006381c38018e0706006381bf8018e0a7e006381bd8018e072a006380858018e0396006385078018e05d6006384c58018e0e26006380298018e00aa006382908018e0ad200638031804e601be01398207804e60c920139828f804e6004a013980e1804e6100e013982a4804e60d220139845d804e6011a0139829e804e60a96013984de804e60b8201398150804e606e20139839c804e6115a013984c0804e60b320544806fc0e1c01bf0383006fc0dfc01bf037b006fc1b3401bf0a0f006fc0bac01bf098b006fc1c4c01bf005f006fc014c01bf0393006fc0ba401bf0421006fc0e5c01bf07b5006fc037c027302a1009cc070402730599009cc1c9402730545009cc065c027304d5009cc05e402730149027d4018e141e006381758018e1316006383898018e00aa006381698018e00c60139804581b62025f03870097c0e0c025f))
def a10 : List (Nat × Nat) := [(20,0xaa81c407e83c013e09904001c40c204100e806c02200d), (35,0xbf45540e205f81fa0f906a027c13409904001fc0f403e016009c014004), (49,0xd5c5540e203c013e09904001e00c204101d80b803a011), (111,0xd5c5540e203f01e00af04f82580f8078030810407601d008803000e004), (117,0x1abcba05540e2027c0c205a02080ec03a018), (118,0xd5e1c40a083f01e00be05c02580f0070030816808201d), (132,0x35795503880fd078027c13207803801840b404101d80b803a011), (141,0xd5e1c40be05c02c00fc04001e00e206102d01580a805001e00ec06002000f0074030012), (151,0x35715503880fd04f82640c204101d80b803a011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f000dc0dec003701d7000dc024400370549000dc268c00370a4d000dc218c00370a67000dc240c003701e7000dc016400370393000dc0ba400370421000dc148400370843000dc07240037077b000dc0e8c003705e5000dc0d4c0037009d000dc20c400370733000dc0dcc003706af000dc0b5c003702d9000dc1b0c0037001b0058c1b4c016300cf02d14006e0d5e001b84628006e0712001b81c28006e0702001b81be8006e0d7a001b803a8006e003600b184a5802c60b4e00b18465818f2013b0a4d004ec218c013b03a3004ec298c013b06bd004ec0bac013b098b004ec283c013b0713004ec016c013b03db004ec0dec013b0549004ec268c013b00ef004ec0174013b0059004ec0154013b0393004ec0ba4013b0843004ec0e54013b059f004ec1684013b062b004ec1abc013b066d004ec1ebc013b0373004ec107c013b0733004ec0b34013b02d1004ec235c013b091f004ec1464013b05ef004ec06fc013b01e3004ec1afc013b05e7004ec0734013b03310388402460a92009184d1802460a42009185078024611320091805b80246135e09a68031c293400c701e70031c283c00c70a630031c1af400c7098b0031c1c4c00c700d30031c018400c7005f0031c0e4c00c702e90031c108400c705210031c0f9c00c708bf0031c0e6400c708990031c264400c70a190031c01e400c700490031c1abc00c703730031c1ccc00c702cd0031c0b4400c705890031c245400c708490031c1b9c00c708510031c127400c703190031c0c5406d5004981c98012605d20049842180126141e0049816b8012605b200498312801260da600498067814ba002b000f000ac283c002b02eb000ac298c002b06bd000ac262c002b0713000ac03a4002b005d000ac0164002b0057000ac014c002b0055000ac0e54002b06b9000ac0d04002b0393000ac0ba4002b0421000ac10a4002b0397000ac0074002b06b3000ac1b34002b010b000ac0054009305fd0024c1bec009309ed0024c228c009302e30024c070c009301bf0024c0034009300070024c26e40093040f0024c012400c703870031c152c00c703830031c0dfc00c7037b0031c201c00c700b70031c152400c705470031c075c00c7058f0031c136400c7099b0031c0d0c00c703310031c1a3c00c700b10031c074c00c7065f0031c1e1400c704470031c0d3400c702a10031c060c1111004985078012605d600498531801260d7a004984c5801260e260049802a801260726004982108012600a60049802b80126003a0049835980126002a004984f6801260df60049800380126081e004980dc8012600b200498174801260bfa00498171801261372004980428012603c20049817a8012605e2004981ca801260d72004980858012603ce004980078012601d2004980518012606820049821480126072e004981f3801260b3e00498420801260092006380328018e00c6009184c8802460cbe009181c7802460c4e009181cd80246087e0091803c80246016200918392802460fde009181b2802460382009184b08024603ca0091836f802460772009180a1802460d5600918193803e200cb059f0032c283c00cb02eb0032c262c00cb07130032c015400cb05fd0032c070c00cb08a30032c021400cb03950032c042c00cb01e70032c028c00cb03410032c10a400cb03970032c07fc00cb03450032c0194012309910048c0204012300790048c02c4012305d50048c1fbc012303650048c0704012301e50048c0244013b06df004ec1aac013b00ff004ec0c9c013b070b004ec0cf4013b077d004ec08fc013b0839012740206141e00818175802061316008183898020600aa0081837d80206000e0081800680206010a008180138020603ce0081807780206014600818030802060842008181c9802060392008183bb802060bca008183158020601ca008184168020601220081821d8020608860081806d8020606ca00818286802060632008180378020608ce008180638132200cb01f50032c032400cb074b0032c0e0400cb038901c2401260b3e004985078012605d600498531801260d7a004984c5801260e260049802a801260726004982108012600a60049802b80126003a0049835980126002a004984f680126072a0049835c801260216004980f380126001e00498074801260682004982c7801260092006580318019613220065832f80196016206268031c167c00c708410031c283c00c702eb0031c262c00c707130031c03a400c700550031c148400c708990031c23ac00c7065f01cd40126141e004981758012614c60049835e801261316004983898012600aa004981c9801260842004980298012600ae0049800e801260d660049800a8012613da004982c78012600ba0049837d80126000e0049820780126006a0049825b80126072e0049826c80126009e0049803080126004e00498515801260b3e00498006801260bfa004980e180126010a004980f08012605ea004981ca801260d72004980858012603ce004980078012601de00498051801260682004980e48012600c6004984c8801260162004983bb801260bca0049843a801260c5600498229801260122004983d780126087600498061801260376004981b2801260a1a00498024801960a120065803a8019608ce00658032811a200c7059f0031c021400c702f50031c0bc400c701e70031c283c00c702eb0031c262c00c707130031c028c00c705210031c226400c708eb0031c228400c7077d0031c164400c700910031c030c00c703650031c143400c700750031c119c00c70081025e400760fa2001d8220800760f72001d830180076000e001d832580076013a0494800ac003c002b0a0f000ac0bac002b0a63000ac1af4002b098b000ac1c4c002b005b000ac0154002b06b9000ac0e54002b010b000ac0074002b00150031c03ac00c703870031c0e0c00c7037f0031c0dec00c7053f0031c04bc00c70063006fc268c01bf00f5006fc152401bf051f006fc19a401bf000b006fc037c081d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc3803c8030e016200c381cc8030e0bca00c381c88030e0cda00c383d78030e017e00c384088030e07ea00c3824e8030e07ba00c381f08030e099e00c380068235a01630a630058c1af4016300790058c293401630a0f0058c262c016307130058c0e4c016302e90058c210c016300b10061c1ccc018703730061c1abc018702d70061c0c2c018702d90061c0c340187030f0061c1b4c018700cf02bc402c600f200b18069802c600be00b184c5802c6072600b18174802c6084200b18166802c605e600b18168802c605f200b1848a802c6109200b18516815e200370a63000dc1af4003702eb000dc262c00370a0f000dc1c4c0037005b000dc0f6c003700c5000dc018c00370387000dc0e0c0037) (ReplayFast.packedGroup 2 0x1b85318006e0d7a001b81758006e1316001b85078006e0e26001b802d8006e07b6001b80318006e070e001b81c18006e06fe001b81bd8006e0a92001b84d18006e018a001b85338006e149a001b84818006e03ce001b80778006e01a6001b802e8006e00aa001b82108006e072a001b81c98006e0392001b80ff8006e0036))))
def a11 : List (Nat × Nat) := [(10,0x2e8155038806102080ec03a018), (13,0x2e815543880fd04c81e00c205a02080ec05e01d), (14,0x55408f047022006101f00ec06e030010007c03a011), (36,0xd5e1c40a082000c205a0280104078023), (49,0xd5e5d02aa87100f006102d010407803b), (50,0x1bb43880fd04f826410c078030816c08203b01700a003a011), (64,0xe7e1c407e83c010007803801840b604101d80b803a011), (72,0x17e0aaa1c407882b813207802080b0022004), (78,0xdda6342e815543880fe07e83d01e007002080ec05e01d), (88,0x1da8ba05550e202000e206102d010407802f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x309000cc038c0033006f000cc0064018702350061c269c0c4d006f8507801be01f6006f803c80d9200330027000cc1084003302eb000cc283c0033098b000cc1c4c00330061000cc0b6c0033036b000cc038c00330309000cc20b4003308bd000cc0154003306fb000cc0214003300a3000cc0e4c003302e9000cc148400330917000cc1684003303e7000cc0e1c00330383000cc0dfc0033037b000cc1524003309a3000cc269c00330365000cc02040033001903614006e05d6001b85318006e0d7a001b84c58006e141e001b83898006e00b6001b800a8006e07b6001b80078006e00ae001b81ca8006e0d72001b81a08006e0842001b82148006e072e001b80318006e070e001b81c18006e06fe001b81bd8006e0a92001b800d801be139a006f8403801be0a7e006f8371801be0252006f8063801be00de00c383928030e040200c380cc8030e018600e58072803d6028200f580e2803d6021600f58359803d60c8a00f583fa803d60a8a00f580e0803d6032e04148072c298c01cb06bd0072c01e401cb02eb0072c262c01cb0a0f0072c1c4c01cb005b0072c0f6c01cb03870072c0e0c01cb037f0072c0dec01cb05490072c0e5c01cb01290072c0d0c01cb09a30072c293401cb00d30072c017c01cb00590072c015401cb03930072c0ba401cb04210072c210c01cb03950072c073c01cb01270072c033c01cb07dd0072c039401eb02cf007ac0b3401eb02b9007ac0b4401eb08d7007ac245401eb004b007ac146401eb01bf007ac13d401eb054b007ac13f401eb03df007ac07bc10a500e5852680396014600e5802c803960e6600e581b9803960d5e00e5816b80396061a00e5818780396104200e58369803960af200e581e580396071e00e5825e8181a0187006f0061c0bac018700630061c0e1c018703830061c0dfc0187001b0061c14fc018706e30061c298c018706bd0061c262c01870a0f0061c1c4c0187005b0061c0f6c018709cd0061c0dec018705490061c268c01870a4d0061c218c018700c50061c299c018709030061c015c018700550061c0e54018703410061c1084018703930061c0e8c0187093d0061c030c01cb0a250072c023c01cb010b0072c247c01cb06b30072c168c01cb00230298401be05d6006f8031801be070e006f81c1801be06fe006f800d801be0a7e006f8063801be14c6006f835e801be1316006f8507801be0e26006f802d801be07b6006f81bd801be0a92006f81cb801be0252006f8371801be100e006f81a1801be1346006f8062801be14ce006f8526801be1206006f80f3801be00b2006f802b801be00aa006f81ca801be0682006f81c9801be05d2006f8210801be0a42006f8214801be0392006f80378039606a600e582f88039601ca00f58359803d6089e00f58011803d60a6200f58205803d601d600f58272803d607a600f584b7803d60a0a00f5846d803d60d8a00f580df803d603c600f582a5803d60a8a00f5827e803d60bd600f58442803d6024e08528075c169c01d708210075c06ec01d7053d0075c059413b100e581a98039614c600e5835e8039600f200e580ff80396072e00e5817580396131600e58507803960e2600e5802d8039607b600e581c380396070600e581bf8039606f600e582a480396068600e584d18039600b200e5802a80396072600e5817480396072a00e58085803960eea00e5843a8039601ca00eb8166803ae05a200eb846b803ae123e00eb828c803ae037e00eb80f1803ae0a9600eb83c2803ae105e00eb80e6803ae101200eb832b814f201cb0a0f0072c298c01cb06bd0072c262c01cb07130072c016401cb03950072c0d0401cb03930072c0ba401cb08430072c1ccc01cb03730072c1abc01cb02d70072c0c2c01cb02d90072c169c01cb06d30072c033c01cb01bb0072c196401cb04530072c070c078500c781c38031e070600c781bf8031e14c600c7835e8031e136e09b48037c0bac00df0a630037c1af400df098b0037c283c00df07130037c016c00df03db0037c018c00df03870037c0e0c00df037f0037c0dec00df05490037c0e5c00df001b0037c14fc00df01290037c1b8c00df08070037c074400df09cd0037c268c00df01e70037c015c00df00550037c072400df077b0037c179400df006f0063c037c018f02cf0063c081c018f00c70072c1e340d6500df85078037e14c600df835e8037e131600df83898037e072600df81748037e108600df83998037e00ea00df81b98037e0da600df816b81aba018f07750063c21d4018f03950063c042c018f03410063c10a4018f03970063c0d0c018f03530063c17c4018f02eb0063c298c018f0a0f0063c0b34018f02d10063c235c018f091f0063c1464018f01bf0063c078c018f06bf0063c13f4018f07850063c20bc018f05eb0063c0ce4018f08090063c214c018f04530063c16dc089500758062801d614ce00758526801d6120600758399801d610ee007581b9801d6019e0075816c81aba00df03530037c0e5c00df01290037c1af400df03950037c01d400df006f0063c259c018f094b0063c1514018f018f0063c0594018f05f30063c170c018f08090063c214c018f085903934006e14c6001b835e8006e05d6001b84c58006e141e001b83898006e00b6001b81ed8006e00c6001b81c38006e0706001b81bf8006e06f6001b82a48006e1346001b80628006e14ce001b85268006e1206001b80518006e00ba001b802a8006e072a001b81a08006e0842001b80eb8006e1366001b83598006e0d9a001b80858006e0122001b800d8031e018600c7803c8031e016200c781c78031e0ba200c785128031e011e00c7848f8031e09b600c781b28031e079a00c781e98031e104e04d08061c031401870a670061c2934018709030061c283c018702eb0061c298c018706bd0061c262c018707130061c028c0187005f0061c0154018704290061c0e540187077b0061c24f4018707250061c28940187008f0061c06640187091f0061c0504018708770061c073c1375) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x858148802160efe008584478021604ce0085814b8021611c2008581288021606620085807c802160036008584d1802160cda008583d78021603d2055a800dc0e5400370341000dc10a400370397000dc0d1400370353000dc17c40037010b000dc1b34003708e5000dc222400370775000dc06a400370855000dc052c003705b5000dc04840d550019813580066131e001981498006611c2001983ae8094a002b000f000ac283c002b02eb000ac298c002b06bd000ac262c002b0713000ac028c002b0061000ac016c002b06b9000ac1084002b0015000cc2934003303db000cc006c003302fd000cc009c00330085000cc1ccc00330373000cc1abc003302db000cc22f40033082d000cc0dac0033) (ReplayFast.packedGroup 2 0x8581cb80216068a008580ff80216141e008581758021614c60085835e802161316008583898021600aa008580e48021600ae00858029802160842008584b5802160ab2008580778021600ba0085802c80216072a008581a0802160a4200858214802160726008584d980216007a008583598021600320085844c802160bca))))
def a12 : List (Nat × Nat) := [(10,0x174038806102080ec03a018), (12,0xe204b82500f807001e00e006001800bc058011), (13,0x1c407e83e41c80d405682a413e099), (55,0x5800e206102f0170082011), (58,0x5d02aa87102820f004001c00c205a02a0140082012), (66,0x2e815503880fd04c81e00e006002080ec05e01d), (111,0x2e815543880f004001c00c205a0280104078012), (117,0xd0c1c409403f41f20ad050027813809901c00c0052023)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb81c9803ee05d200fb8210803ee0a4200fb828a803ee038e00fb8386803ee101200fb8122803ee00ee07be800dc0d4c00370397000dc0d1400370395000dc0d0400370429000dc0e4c00370331000dc1a3c00370403000dc045400370113000dc006c01f7017d007dc18c401f7013d0232403d6141e00f58175803d614c600f5835e803d6131600f58389803d600aa00f580e4803d600ae00f58029803d6084200f584b5803d60bca00f580fa803d60b9200f581c4803d6072a00f581a0803d6072600f58174803d60a4200f5812c803d604d200f582a4803d604de00f58371803d610c600f584c4803d606f600f58359803d606fe00f58449803d6021600f581c1803d6070e00f581f3803d6077600f5807a803ee01f600ff815b803fe056200ff8324803fe000e00ff8171803fe038600ff8308803fe073a00ff80b2803fe11c600ff847480dc201f70395007dc042c01f70949007dc283c01f702eb007dc262c01f70713007dc03bc01f70059007dc015401f70341007dc0e4c01f702e9007dc108401f70397007dc171c01f70561007dc16ec01f705ed007dc24b401f701e5007dc0e7401f708e3007dc1ce401f705ab007dc071c01f70119007dc1454074100f581a9803d6072e00f581a2803d60b9200f581c4803d6070a00f581c0803d606fa00f58507803d605d600f584c5803d60e2600f58030803d600be00f58029803d600aa00f581ca803d6068200f581c9803d605d200f58210803d60a4200f58421803d6085200f580e4803d614c600f582d6803d6047a00f583bc803d60fee00f582d9803d603f200f5812f803d60e1200f583df803d60cf600f5807a803ee056e00fb8324803ee000e00fb8012803ee059600fb81b8803ee038600fb8348803ee06d600fb834a803ee03c600fb80fe803ee08a600fb80d28117201eb059b007ac103c01eb06f7007ac0b1c009500c7804b8031e072e00c781a28031e141e00c781758031e14c600c7835e8031e131600c783898031e00aa00c780e48031e00ae00c780298031e084200c784b58031e072a00c781a08031e072600c781748031e085200c781cc8031e04f200c781358031e053200c782c18031e100600c780948031e131200c781dd8031e04a600c783598031e021600c783ba8031e075200c780358031e037a00c783248031e000e00c781718031e038600c7816a8031e0c2200c782a18031e050600c782018031e02c200c784748031e066a072e8035c268c00d70a0f0035c0bac00d7098b0035c1c4c00d700590035c014c00d700550035c0e4c00d702e90035c108400d705210035c171c00d700c70035c123400d707290035c06fc00d7000d0035c002400d701c10035c166400d7028b0035c26e400d7028f0035c073400d500c780398031e00ee00c78063803d6051600f58141803d6065e00f580b0800da01c706b90071c003c01c700150071c025c01c701f50071c0e5c01c703450071c283c01c702eb0071c298c01c706bd0071c262c01c707130071c015401c701c90071c015c01c700530071c108401c7096b0071c017401c700590071c0e5401c703410071c0e4c01c702e90071c148401c704290071c075c01c709b30071c00f401c70a750071c1acc01c700e3007ac179401eb0353007ac039401eb026f007ac237c01eb05f1007ac238401eb0257007ac232c01eb0287007ac01dc01eb07bf03b440396141e00e58531803960d7a00e584d9803960d6600e5817580396131600e583898039601de00e5802e80396072600e5817480396084200e5829080396072e00e581ca80396129200e5840780396017e00e580f280396133207cc8071c07d401c703970071c0d1401c70a0f0071c0bac01c7098b0071c1c4c01c7005d0071c016401c700530071c015401c703950071c0d0401c703930071c0ba401c708430071c10a401c703990071c09ac01c7098f0071c160c01c708e10071c0eec01c702530071c0cc401c709870071c100c01c700c70071c174c01c701bb0071c166c01c702830071c13e401c7088b0071c037401c707750071c111c01c703a90071c297401c701bf0071c150c01c701c30071c1b6401c704950071c15ec01c702bb02c740376072e00dd81a280376025a00dd83ff8037602fe08528063c0e5c018f00730063c01c4018f00770063c0a2c018f028f0063c0a0c018f05c10063c04c4018f01c70063c0464018f051501d04025e03fe009785078025e05d6009785318025e0d7a009784c58025e0e260097802a8025e03920097802b8025e00a6009782108025e12d60097802f8025e00b60097802c8025e0726009781748025e1086009781ca8025e010a0097804b8031e0a3e00c783348031e001600c784a28031e081e00c783598031e102a00c785378031e021600c780258031e0eb200c7818d8031e03f200c7848b8031e087200c781dd8031e07ce00c781c38031e070600c781bf8031e06f600c7829f8031e0ef20546804bc0214012f0397004bc0d14012f0a0f004bc0bac012f0a63004bc1af4012f098b004bc1c4c012f0055004bc0724012f0057004bc014c012f0421004bc25ac012f0059004bc0e54012f0341004bc1484012f0429004bc030c012f0899004bc1794012f0353004bc0a44012f0267004bc09d4012f0297004bc17c4012f0989004bc268c012f06e3004bc200c012f0129004bc1acc012f0251004bc1dd4012f0739004bc21d4012f00970063c076c018f02d50063c2154018f06490063c16d4018f019d0063c171c018f01cf0063c1194018f01ed022c4025e0dea009781dd8025e072e009780948025e0eea009781d48025e072a009780858025e1006009781288025e0dc6009781a28025e141e009783898025e00b2009781a08025e0726009781748025e0842009782908025e0852009782af8025e0a860097806e8025e065e009782018025e1342009782298025e039a009780dd8025e0952009780e78025e11060097820a8025e051a009780f98025e012e06928061c09e40187026b0061c226c0525) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfb81bf803ee070600fb81c3803ee07ce00fb83b7803ee077600fb8443803ee10c600fb8120803ee025200fb83ba803ee0a6e00fb843a803ee01f60113807f8044e056e011383248044e000e011380128044e06e2011380e18044e05aa011383488044e0b6e011384748044e0ff6011381d38044e03c6011384458044e089208f8807fc0e5c01ff0129007fc1dd401ff0875007fc0e5401ff0341007fc10a401ff0345007fc0d4c01ff05f1007fc1ce401ff010b007fc03bc01ff0843007fc103c01ff03a1007fc06e401ff0119007fc1e2401ff05ab007fc202401ff01e5007fc091401ff044b007fc17b401ff0077007fc114c01ff01c304be403ee141e00fb8175803ee131600fb8389803ee00aa) (ReplayFast.packedGroup 2 0xfb8290803ee0d9a00fb81ca803ee112600fb800d803ee021600fb81a0803ee085200fb81cb803ee068a00fb81a9803ee0be200fb84d1803ee039200fb82f2803ee03ea00fb80ff803ee141e00fb8175803ee131600fb8389803ee00aa00fb81c9803ee05d200fb8531803ee100e))))
def a13 : List (Nat × Nat) := [(13,0xe203f41f20ad054828413e099), (53,0x5540e203f41f00e0056827c132078038818008203b014807402200a), (75,0x2e815503880fd04c81e00e006002d010407601d), (97,0xe203e01c0078038018005c02c), (99,0xba05540e203f41f009903c01800b404101d80b805801d), (110,0xe203f41cc0c905882b41560a9), (113,0xba05540e203f40b404101d80bc03a018), (114,0x5d02aa07100fe07102080ec05e01d), (122,0xba05540e203f41f20ac04c81c40c004101d80b805801d), (125,0xaa81c407e83e41c00ad04f82640e206002d010407602e01600a003a011), (127,0x756381955038814107e83e41c00af05682a013e09904802000fe07103000f00700300140044014004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc382af8030e0d6600c381f38030e03ba00c381c38030e070600c381bf8030e01860113813c8044e100e011380948044e02260121832480486000e0121801280486117201218171804860c22012182ef8048605060121828d804860b82012180f48239a02270a0f0089c0bac02270a630089c1af40227098b0089c1c4c022700570089c0154022701c90089c014c022704210089c25ac022702990089c2624022706b30089c0164022703930089c038c022704070089c2674022708b50089c02bc050500e381cb8038e025200e381a18038e11ce00e380898038e134200e380d7821520187000f0061c283c018702eb0061c298c018706bd0061c262c018707130061c0154018706b90061c0724018700570061c014c018704210061c25ac018700150061c0014018707f10061c0a74018706650061c0a2c01870a750061c030c01c702830071c01dc01c7059b02e94030e073200c382c18030e077600c381f38030e070e00c381c18030e06fe00c381bd8030e131600c385078030e05d600c383898030e00b200c3802e8030e131e00c384708030e0a8e00c381988030e072e00c381a18030e072a00c381a08030e020600c382e08030e09f200c384328030e018600e381d08038e025600e380828111a018703990061c160c018703bb0061c0f9c018703870061c0e0c0187037f0061c0dec0187098b0061c283c018702eb0061c1c4c018700590061c01740187098f0061c2384018705470061c0cc4018700550061c0e4c018702e90061c1084018708430061c0e5c018703950061c0abc018705150061c0b4c0187042d0061c071c0187004d0061c198c0187015b0061c146c018701ef044e4025e000a009785078025e05d6009785318025e0d7a009784c58025e0e260097802a8025e0d72009780e48025e00ae009780298025e0842009784b58025e002a009780078025e00ba0097802c8025e072a009781a08025e0a42009782148025e00320097844c8025e0e4a009781488025e052a009781338025e0d92009780cc8025e133e009784c48025e0cca009783598025e0512009784498025e0216009780a08025e012e00c3813a8030e106a00c3809b8030e108a00c383fc8030e023a00c380d981c32012f0015004bc283c012f02eb004bc298c012f06bd004bc262c012f0713004bc0154012f06b9004bc0724012f0057004bc014c012f0421004bc25ac012f06f5004bc0eec012f03e7004bc0a44012f0989004bc1acc012f0397004bc0d0c012f077f004bc0174012f0059004bc0e54012f0341004bc0e4c012f0a75004bc2384012f0251004bc0cc4012f0123004bc1e0c012f0865004bc1cd4012f0447004bc074c012f0145004bc10d402b50019800c8030a000b0a0f0002c0bac000b0a630002c1af4000b098b0002c1c4c000b00550002c1ae4000b01c90002c015c000b00530002c1084000b096b0002c0054000b000f0002c017c000b005b0002c0164000b03950002c0d04000b03930002c0ba4000b05210002c210c000b04290002c0e5c000b03450002c025c000b01f50002c038c000b00050090c147c024306690090c002c024309450090c103c024308150090c1acc02430a6f0090c012c024306cd0090c042c024307590090c07e4024301410090c031c024300fb0090c0464024307790090c049c024302450090c0594024308e30090c122c024303a10090c214c024301a903c440466048201198465809c201f70077007dc166c0fc500c7813c8031e0ef202528002c025c000b03970002c0d14000b0a0f0002c0bac000b0a630002c1af4000b098b0002c1c4c000b00550002c0724000b00570002c014c000b04210002c25ac000b00ef0002c0e54000b03410002c10a4000b03930002c031c000b05e50002c0d4c000b00f50002c268c000b05f10002c001401f706b3007dc008c01f70989007dc10c401f707d1007dc09dc01f7076f007dc0a6c01f70581007dc0fb401f70371007dc1b8c01f70129007dc151401f701f3007dc049401f70731020a40016072a000581a0800160852000581cb80016068a000581a9800160be2000585078001605d6000584c5800160e260005802a800160d9a000580858001601f6000580028046602520119839c8046601720119815b8046605620119832480466000e011980128046606e2011980e1804660d2201198092804660b6e011983fd8046603c6011980a080466082a01198445804660eda0460805cc0e5c01730005005cc04a401730775005cc21d401730395005cc0d0401730429005cc0d1401730353005cc17c401730739005cc072c017309a3005cc0724017305e5005cc07fc01730a0f005cc0bac0173098b005cc1c4c017300ef005cc016401730055005cc0e4c017302e9005cc171c01730561005cc044c01730149005cc2024017305ab005cc079401730115005cc103c017308b5005cc02bc01730a0b005cc0a1c017300b902ce40456141e01158175804561316011583898045600a60115802a8045607260115817480456108601158157804560012011581698045605ba0115824b804560ada0115836c804560af6011581e1804560c6604cc8089c1e240227070d0089c0e84022701c7028a40016072a0005808580016141e00058175800161316000583898001600aa000581a0800160226000580dd800160b8e00058002804560c9201158138804560386011580b28114a0227053f0089c0dfc022703830089c0e1c022703e70089c0eec022702770089c218c02270a630089c1484022706cd0089c0e54022708930089c006c022701f50089c11d4022701c90089c17940227027b0089c268c022703530089c0e5c022703450089c283c022702eb0089c262c022707130089c03bc022700590089c014c022700550089c0e4c022702e90089c1084022705610089c16ec022705ed0089c24b4022701e50089c09c4022701650089c17cc022708090089c222c022708810089c1184022701bf0089c078c022704970089c1a44022701c10089c071c0b55) (ReplayFast.packedGroup 3 0x1218175804861316012183898048600ba0121802c8048600a601218210804860a42012185318048604d2012182a48048610c6012181bd8048606fe012181c180486070e012181f38048607760121808980486047a012184658048604be01218384804860b3605d28089c0e4c022707c10089c241c0f8500c3804b8030e000a00c385078030e05d600c385318030e0d7a00c384c58030e0e2600c3802a8030e0d7200c380e48030e00ae00c380298030e084200c384b58030e002a00c380078030e00c200c3802c8030e072600c381748030e072e00c381cc8030e04d600c3814e8030e053200c383f88030e0b0600c381a18030e0ba200c383328030e144a00c384c48030e077600c3814f8030e0516))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x141008bc075c022f05c9008bc0bac022f0713008bc0174022f0059008bc014c022f0521008bc298c022f08cb008bc258c022f0165008bc238c022f048b008bc2394022f01170097c242c025f037b0097c0954025f037f0097c1994025f03830097c0e94025f05c50097c0ce4025f033b0097c23a4025f05f302764048603ae012180fa80486141e) (ReplayFast.packedGroup 1 0x8bc0e5c022f0343008bc268c022f0429008bc283c022f098b008bc1c94022f06c9008bc0e54022f0199008bc0d04022f))))
def a14 : List (Nat × Nat) := [(2,0x5d02aa07101fa05a02080ec03a018), (12,0x71025c12807c03800f007003000c0058011), (75,0xba05540e201c00b404101d80b003a018), (92,0xaa81c407e83e41c00ad04f82640f0071030010407602e014807402200a), (97,0xba05540e203e00b404101d80b003a018), (99,0x1c407c03d81c009603c018005c028), (113,0x155038811c07f835815e0ad04f826410803c010007402200a), (125,0xaa8110038812406002d010007402200a), (137,0x756381955038812e09401c407c03b01800bc052011), (138,0x1c403e01e00c804101700a403c01d0088028010005), (139,0x2aa07101f80f907803801920ad04c82580c0041017807402200a), (140,0xe203e41e00e006002b8132090030012005c028), (144,0x15503880f907002b0132071030010407602f016007402200a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0f0042c0bac010b0a630042c1af4010b098b0042c1c4c010b00550042c0724010b00570042c014c010b04210042c25ac010b098f0042c0e54010b010b0042c1b34010b005d0042c0164010b03410042c10a4010b00e50042c163c010b08e10042c0a7c010b02530042c069c010b03310042c100c010b08550042c217c010b01a10042c118c010b01410042c07cc010b01cf025b401a6072a00698507801a605d600698531801a60d7a006984c5801a60e260069802b801a600aa0069817d801a6131200698359801a6021600698290801a60d9a00698449801a613be006980f0801a6039200698029801a60842006984b5801a601d200698030801a600ba0069802c801a6068200698214801a6072e0069800c801a611320069843a801a604ce006984d1801a606860069832f801a6052a0069800d801a6010a006982f2801a606a600698128801a6052e006982f8801a6105a006980348025e056e009783248025e000e009781658025e06e2009780e18025e0a2200978474809fa00d305210034c226400d302950034c0d4c00d30a0f0034c0bac00d3098b0034c1c4c00d3005f0034c016400d303930034c0ba400d304210034c103c00d30069004bc22d4012f0563004bc07b4012f01f9023240016141e000581758001614c60005835e800161316000583898001600aa0005835c8001603920005802b8001600a6000582108001612d60005800a80016001e000580748001600be0005802d8001600b2000581c98001605d200058290800161086000581cb80016072a000580028025e012e00c3828f8030e0cd200c380058030e128a00c3801e8030e081e00c3840a8030e14de00c383598030e0eb200c380258030e021600c380fc8030e018e00c3844c8030e014a00c3807d8030e023200c384e18030e01e600c383308030e0c3606128052c09d4014b077901284025e000a009785078025e05d6009785318025e0d7a009784c58025e0e260097802a8025e0d72009780e48025e00ae009780298025e0842009784b58025e002a009780308025e00b2009781ca8025e0682009781c98025e05d2009782148025e072e0097804b8029603ea00a58061802960e4a00a5836480296033200a580a180296028e00a584d180296068600a580528038e056200e383248038e004a00e384e28038e117200e381718038e038600e383328038e0ff600e38071805560292015580e28055602160155845881aca0293034100a4c0504029301cf00a4c1f74029304a900a4c12b4029301bb00a4c282c0293016502294038e072e00e381a18038e072a00e380cc8038e0d9200e385078038e05d600e385318038e0d7a00e384c58038e0e2600e3802a8038e039200e3802b8038e00a600e382108038e12d600e382e48038e071200e381c28038e070200e381be8038e068200e382148038e100e00e381bf8038e070600e381c38038e074a00e383b78038e131200e383598038e021600e380a08038e01c60149809480526024e014980928052611ce01498432805260e6a014983468111a01c706c90071c172401c70a0f0071c0bac01c7098b0071c1c4c01c700530071c148401c703970071c298c01c702410071c046401c708890071c16e401c7063902924029614c600a5835e80296141e00a584c58029603ea00a58392802960d9200a581ca80296033200a580a380296134600a58175802960e2600a5802a80296039200a5802b8029600a600a582108029612d600a580748029600b200a581a080296072600a5817480296085200a583dc802960d6600a584af80296021600a584e080296028200a580e780296029200a583ee802960b8e00a583378029608b200a5817280296014a00e3828b8038e13fa00e385058038e070e00e384718038e070600e380718055606fe053e80a4c283c029302eb00a4c262c0293071300a4c268c0293066500a4c10a4029306c900a4c0e540293019900a4c0d040293010b00a4c05040293039700a4c0d0c029305c900a4c0e240293038500a4c0e040293037d00a4c01540293080700a4c0dfc0293038300a4c0e1c029303a500a4c0f9c0293076f00a4c0eec0293086300a4c052402ab012900aac038c02ab012700aac041c02ab068d00aac2194088d01498214805260d92014981ca805260332014981a0805260216014980a08052603ea014982e480526141e01498175805261316014983898052601a601498029805260842014982908052614c60149812080526023201498465805260f0601498091805260b720149803b805260b360149833f8052606da01498292805260e52014980f98052602f2014980e081022028f01f500a3c283c028f02eb00a3c298c028f06bd00a3c262c028f071300a3c0154028f01c900a3c015c028f005300a3c1084028f096b00a3c03a4028f006100a3c0164028f039500a3c0d04028f039300a3c0ba4028f042900a3c0964028f026900a3c1524028f026d00a3c2624028f037b00a3c03cc028f06b300a3c0dfc028f010b00a3c0e0c028f014100a3c1de4028f038700a3c073c028f023d00a3c0f9c028f03bb00a3c0514028f064900a3c0094028f08b900a3c0b8c028f05df04fe405160fba014582e3805160cde0145822c8051605ca01458052805160a2e06e680a1c0e54028700c300a1c283c0287000500a1c298c028706bd00a1c262c0287009700a1c07d40287072500a1c0664028706c900a1c0054028702eb00a1c1c4c0287005500a1c1ae4028701c900a1c015c0287005300a1c10840287096b00a1c17240287005d00a1c01640287034100a1c10a4028709b300a1c29d4028706b300a1c042c0287014100a1c0484028709a300a1c045c0287012f00a1c0a040287053d00a1c0a140287086300a1c0e1c0287066500a1c0f9c028703a500a1c0eec0287013900a1c044c0489013981cb804e60686013981ca804e6072601398198804e60f0601398091804e60e6a01398432804e6088e013980e9804e602560139821a80e7a025f00770097c166c0ba5) (ReplayFast.packedGroup 3 0x7130042c014c010b00550042c0e54010b03410042c1524010b01210042c0dec010b00070042c021c06fd006b8034801ae072a006b8507801ae05d6006b8531801ae0d7a006b84c5801ae0e26006b802b801ae00aa006b817d801ae1312006b8359801ae0216006b84ef801ae03c2006b80e4801ae00a6006b8210801ae12d6006b8074801ae00c2006b802c801ae0682006b81c9801ae05d2006b81cc801ae04d6006b84c7801ae0b06006b84d1801ae0776006b832f801ae07ce006b814e801ae070e006b81c1801ae06fe006b8042801ae100e006b80358025e0c92009780038025e0a6a009781718025e0386009783ec8025e0c22009780dd8025e0506009783f68114a010b03970042c0d0c010b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8582108021612d6008580748021600ba0085802c8021601ca008582c780216010a00c384d18030e0cbe00c380618038e0bca00e3804b8038e11be08e08061c07d401870a0f0061c0bac0187098b0061c1c4c018700530061c2714018701170061c04bc05090097800d8025e0bca02568042c1724010b03890042c283c010b02eb0042c262c010b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8584c5802160e260085802b8021600aa0085817d8021613120085835980216021600858290802160d9a008584498021613be008580138021603c2008580e48021600a6) (ReplayFast.packedGroup 0 0x216072a008585078021605d600858531802160d7a))))))
def a15 : List (Nat × Nat) := [(2,0x2e8155038805a02080ec03a018), (52,0x2e8155038809903c01c00c005b02080ec05801d), (53,0x2e815503880f804c81e00c005b02080ec05801d), (66,0x5d02aa07101f209903881800b604101d80bc05801d), (75,0xe203f41f20e0056828413e09c04c81f80c0028), (82,0x1c407b03c01c0096038018005c028), (151,0xaa8110038812406002f010007402200a), (156,0x155038812e07b03341700ad054829c13e03e01800bc02200a), (162,0x1c0caa817c09402000fa07203880ec070030014809802200a), (163,0x1740aa81c407e03d817c0ac04c81c40c004101d80b805801d), (164,0x2500f907b038017c0b7059026412c09403881a80c003801800a4048011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa670042c2934010b09030042c03bc010b005f0042c0174010b00590042c0e54010b03410042c0e4c010b02e90042c1084010b04290042c0724010b01d70042c26cc010b06b30042c1b34010b010b0042c021401730199005cc179401730141005cc1d1c017301cf005cc1994017305e3005cc152c017300af005cc074401730651005cc11d40173053d005cc238c017305c3005cc2394017305c5005cc0ce4017301cd00a4402be085200af8366802be072a00af8085802be068200af80a0802be072e00af839d802be068600af835d802be066200af8091802be0f0600af8432802be0e6a00af8223802be025600af8096802be0e5e00af8444802be06aa05ac8042c1484010b06cd0042c0e54010b08930042c075c010b09a30042c262c010b03930042c0ba4010b04210042c1ac4010b06b50042c006c010b080f0042c19b4010b07af0042c02fc010b06bb0042c173c010b03f50042c199c010b07dd0042c104c010b03d90042c0f84010b02fd02634008e00d2002384628008e0712002381c28008e0702002381be8008e018a002381758008e14c60023835e8008e1316002385078008e0e260023802d8008e07b6002385338008e149a002384818008e01d20023802b8008e00aa002382108008e0732002384958008e12860023845f8008e10c20023844a8008e1346002381c38008e0d66002381c18008e1366002381bf8008e0a7e00238011802161272008582e880216144a008583328021600d6008582a580216012e0085832f80212012f0397004bc04a4012f06e3004bc1acc012f0343004bc0e54012f0197004bc18e4012f0089004bc0244012f09e5004bc1054012f01c103fa40246024a00918093802460e6a0091827e8214a011303970044c18e4011301290044c1b8c011303430044c0e54011303930044c04f40113019f0044c01dc011308530044c041c09f9008583f9802160a8a00858301802160d320085804c8168a00ef0197003bc1cc40829002381758008e14c60023835e8008e1316002385078008e0e260023802d8008e07b6002384628008e0712002381c28008e0702002381be8008e1286002381cb8008e112a002383598008e1366002381cc8008e117e002381c38008e0706002381bf8008e0a7e002380948008e0dc6002384038008e0046007781a1801de134600778062801de14ce00778481801de01de0077802b801de072a007781a0801de072600778174801de084200778290801de0852007780e4801de13b600778035801de0c46007782a2801de00ee008580e28021613ae0085809d802160fea008580e080216082a0085842c8021606b20085819b80cf200ef083d003bc0e5c00ef0129003bc1b8c00ef0059003bc0e5400ef0341003bc10a400ef00770042c0504010b01cf0042c0494010b01270042c04d4010b01370042c02140113053d0044c02bc0af90085844580216072e008581a180216072a008581a08021602c6008580a9802160b5e00858397802160ca6008584298021613420085819b8021610d200858223802160652014e803bc0e5c00ef0129003bc1b8c00ef0343003bc225400ef00ef003bc016400ef0395003bc0e4c00ef01f9003bc04f400ef0935003bc01dc010b032d0042c1d9c010b01bb0042c0404010b05a70042c1584010b053d0042c15fc116500778398801de110a0077820a801de06b2007780c5801de03e60077841b801de03fa04ba8035c082400d702390035c1ccc00d706af01b9401a614c60069835e801a60a4200698034801ae11f6006b844c81dc200d308c50034c0e2400d303850034c0e0400d3037d0034c031400d302eb0034c298c00d306bd0034c262c00d30a0f0034c1c4c00d3005b0034c0f6c00d3092b0034c1dec00d309430034c225400d3089b0034c024400d306b30034c26cc07810005800a80016001e000585078001605d600058531800160d7a000584c5800160e26000580778001600be0005802d8001600b20005802b8001600a60005802a80016072a0005835c800160682000581c98001605d200058210800160a4200058421800160392000584b580016000a0069817d801a603c200698013801a613be006984c4801a60d6600698085801a600d2006b828f801ae1282006b8005801ae007a006b8207801ae060e006b8182801ae0112006b840a801ae14de006b8248801ae0eb2006b8025801ae05c6006b80e1801ae03f2006b8253801ae018e006b844c801ae10ea006b8052801ae08a6006b807d801ae0376006b808c801ae0fc6006b84e1801ae0ef2006b8066801ae01a2006b82f2801ae094202568034c0e5400d30a0f0034c0bac00d30a630034c1af400d3098b0034c1c4c00d300570034c015400d302fb0034c262400d306b30034c042c00d306cd0034c277c00d300270034c078400d301c90034c014c00d304210034c25ac00d300ef0034c03a400d300610034c016400d303410034c0e4c00d302e90034c10a400d303970034c01a400d7006b003bc21d400ef0085003bc030c00ef09a3003bc0d0c00ef065f003bc270400ef05e5003bc0d4c00ef05f1003bc01dc012f00b9004bc0adc012f0649004bc001c012f0535004bc0dc4012f02e3004bc070c012f0691004bc23a4012f0611004bc0524012f0307004bc0c14012f0287004bc07e406bd007781ca801de068200778214801de072e007781a1801de134600778507801de05d6007784c5801de0e260077802a801de01d20077832f801de1382007781a9801de0be200778290801de0d9a00778449801de0036007780fa801de05f600778431801de13be007782e4801de071200778077801de00c200778029801de072600778174801de039200778531801de100e0077804b801de0482007781bf801de140e00778416801de1076007781c1801de049a007781c3801de12ca007781f3801de073a007781dd801de00ee00e3807f8038e0596067a8061c07d401870a630061c1af40187098b0061c0e5401870a0f0061c03d4018707250061c0664028d) (ReplayFast.packedGroup 3 0x6ab0061c15f40187070d0061c20240a7900b981ca802e6068200b98214802e6072e00b981a1802e60a4200b9836a802e60be200b9839c802e6025200b98358802e60eea00b9843a802e6021600b98371802e6134600b984c5802e6072600b98174802e6084200b98507802e6027a00b980ce802e6082a00b9842a802e603e600b98197802e6134200b98496802e608a600b983b6802e60a7a00b9807e802e60d56070c8042c1484010b08fb0042c24ec010b03870042c0e0c010b037f0042c0e5c010b02eb0042c298c010b06bd0042c262c010b0a0f0042c1c4c010b005b0042c0f6c010b073b0042c0d0c010b09a30042c07d4010b08c50042c0e24010b03850042c0e04010b037d0042c0314010b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc380cc8030e0bca00c380a08030e0e8e00c383328030e0a9600c3841a8030e012200c384228030e023a0846805cc0e540173010b005cc0e5c01730129005cc1b8c01730343005cc0d040173098b005cc148401730429005cc1ac4017306d5005cc1dd4017305f1005cc21d4017300b90061c0504018704650061c073c018701250061c07b40187) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb981c3802e6068600b984d1802e6141e00b98175802e6131600b98389802e600b200b981ca802e6068200b98290802e6085200b980e4802e6112600b98085802e60172) (ReplayFast.packedGroup 0 0x2e6072e00b98094802e60dc6))))))
def a16 : List (Nat × Nat) := [(2,0x1740aa81c402080ec03a018), (17,0xba05550e203e0132078030010407601d), (52,0x5d02aa8710132078038018008201d), (53,0xba055507f03e00fc078), (59,0x3fc19e0be05782a814c084), (66,0x1740aaa1c407c82640e206002080ec05e01d), (68,0x7101fe0f7067833415e0ad), (72,0x7503341780b705782b41540a7), (75,0x5d00e204781fe0cf06682bc15a09e01f00ec04001d), (87,0x2fd15543880f907b038019a09f04c8180058028), (92,0x1ab8aaa1c407c838015e0ad04f82640e206002080a403a011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x998512802660cbe052e804bc017c012f06730034402160636008580058021606ee008581bd8021606fe008581c180216070e008581f3802160b3e008581c980216114600858047802160116008583da8021600d20085820e802160a5e008581c48021601b2008581c280216122e008583bb80216070209468034c160c00d306f50034c27d400d308a101c74008e141e002381758008e1316002383898008e01de0023802a8008e13ba002381c98008e05d2002382108008e077e002381be8008e0702002381c28008e07120023820e8008e0bb2002383a88008e0b06002381cc8008e0046006982e4801a600d2008580fa802161422008583b1802160722008584578021601aa008584638021609c6008584a68021608ae008582f0802160bda00858173802160646008581fe8021606020085826b815c200d303bf0034c0df400d303810034c0e1400d303890034c172400d300690042c154c010b0a0f0042c0bac010b098b0042c1c4c010b00570042c0154010b06a30042c2624010b041d0042c160c010b07510042c03a4010b00590042c2774010b04210042c0e54010b03930042c17a4010b08130042c14ec010b06150042c1d7c010b05e10042c019c010b038f0042c2894010b065f0042c28ec010b05710042c009414d9006781c48019e141e006781758019e1316006783898019e00b2006784ee8019e0ea2006781c98019e0ebe006781ca8019e0c2a0067840d8019e0bc20067820e8019e0b06006782e48019e0bd20067852c8019e00ae0067802a8019e0d46006784c48019e01de00678033802160b6200858174802160842008580ff802160f9e0085806a802160e0a0085849a802160c16008583078021606be008582a780216004e0085801280216062e008580f28021602ae0085853680216127e008582d2802160a9a0085826e802160a46008580068130200d30a0f0034c0efc00d3037d0034c0e0400d303850034c0e2400d307510034c262c00d300690042c07d41445006981df801a606fa006981c0801a6070a006981c4801a6083a006982c1801a6141e006983a8801a60bb200698175801a6131600698389801a601d200698030801a600aa006984ee801a6072600698174801a60bd20069852c801a600d2008581c7802160ec60085818f80216144a0085832f802160cca0085840e802160ae2008582ae802160a9a008580ef8021609c2008580ae8021610f6008584ff8021602e2047c8034c283c00d303bf0034c0df400d303810034c0e1400d303890034c107400d305830034c17a400d30a590034c075c00d307510034c0bac00d3098b0034c1c4c00d300ef0034c017400d309dd0034c0e4c00d302e90034c108400d305210034c0e5c00d303950034c07fc00d309d30034c1f3c00d3053b0034c035400d3066d0034c1ebc00d305e10034c07a400d307910034c0c8400d302d30034c27dc00d305130034c163c00d301df0034c154400d307bd0034c1f3400d3015f0034c040c00d3054f0034c07cc00d304230034c273c00d3018104294008e077e002381be8008e0702002381c28008e07120023820e8008e0b06002381cc8008e141e002383a88008e05d6002384c58008e0e26002380778008e0146002384ee8008e06ee002381bd8008e06fe002381c18008e070e002381c98008e05d2002382108008e0a42002381cb8008e072a002380e48008e14c6002380f38008e0db6002384688008e071e002380078008e03ea0023803c8008e146a002385278008e11ee002382a88008e03ca002382fa8008e0722002382a78008e0d92002380d38008e0046006982a9801a6032e00698231801a6027a0069809f801a61306006984b9801a6065a0069808081d9a004703bf0011c0df4004703810011c283c004703930011c0ba40047098b0011c0bac004707130011c0e14004703890011c1074004705830011c0e64004707510011c0ddc0047037b0011c0dfc004703830011c0e1c004705210011c1084004709dd0011c028c004700ef0011c23440047000f0011c28d4004705510011c01e4004701f50011c0e3c004701e70011c0e54004703410011c014c004700550011c072400470a630011c075c00470a090011c11ac004705d30011c14ec004701bb0011c0054004701e10011c17f4004707ef0011c1fb4004701c30011c042c0047044f03aa40056072e001581c480056083a001582c1800560732001580fa80056141e001584ee800560ea2001580f38005600f20015847b800560722001580d38005605d6001584c5800560e260015805180056149e001581a280056072600158174800560db6001582ec800560d96001582b880056095e0015806c80056019e00158046800560fb600158271800560e56001580c481532001f03970007c1074001f05830007c0e3c001f03450007c079c001f03930007c17a4001f07cf0007c2284001f00d50007c0254001f01b5052d40016072600058174800160842000582908001605d6000580e48001614c600058507800160d7a0005835c800161316000583898001600aa0005802b8001600b20005802d8001601d20005807780016001e0005800a80016000a002384818008e149a002385338008e07b6002380628008e00d2002380118021611f60085839d802161276008584d180216070e008581c18021606fe008580428025e0e7a009784038025e0172009783598025e089e009780618025e0bca009783a38025e144a0097832f8025e0cca009782a58025e012e009983f9802660a8a00998301802660d320099804c8031e07a600c782af8031e0c4a03ba8061c1acc018703970061c04a4018706e30061c23ec0187093b0061c0e1c018703430061c299c01870a4d0061c240c018703950061c0d04018704290061c0e4c018701c90061c1ac4018706b50061c1b54018700eb0061c1ec4018706230061c14cc018705f10061c1514018704e50061c25bc018705050061c236c018701bf0061c078c0187054b0061c13f4018705eb0061c02441109) (ReplayFast.packedGroup 3 0x6128059c1c3c016705730059c0b7c094d003f8059800fe007e0454804cc283c013302eb004cc1c4c0133005f004cc108401330843004cc0e4c013302e9004cc012c013300d5004cc035c013300d9004cc0c6c01330863004cc07e401330377004cc0dec0133037f004cc0e0c01330387004cc0f9c0133059f004cc026401730751005cc03c4017308dd005cc0e2401730385005cc0e040173037d005cc0f04017303bd005cc204c01730a4b03f04026601d20099802a8026606ee009981bd8026606fe009981c180266070e009981f3802660b3e0099804b80266083a009981dd8026607120099844a80266070a009981c08026606fa009981e080266077a009984098026604660099841f802660c4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x998175802661316009983898026600be00998210802661086009981c98026605d2009980258026603f20099818d802660016009980748026600b6009980028026606ee009981bd8026606fe009981c180266070e009981cb8026601ae0099804c802e601ee00b9801f802e6149200b98059802e613ea00b9841f802e6071e00b98330802e60c36) (ReplayFast.packedGroup 0 0x266141e))))
def a17 : List (Nat × Nat) := [(2,0xba01c402080ec03a018), (7,0x1ac438817e0bc058018008003e01e40e006101f00ec070020), (10,0x34487101fa0f806482e01600a904401c40c205a02080bc03a011), (17,0x1744aa81c407c02b013204101d80b003a011), (31,0x4b00e206b01d80c005a00c), (51,0xd125540e203f4132079038018008203b01700a403a011), (52,0x7030e204d81f007c03800f804c016), (66,0xba25540e204d825c12c08e04401f0077030817407c03b01800b405002600e8058022007), (75,0x75638187102820f804001c00cc03e01800b404c016), (76,0xe203e0132079030010407602e01680a004c01e00e806002c011), (89,0x1da8d5e12c03901c40d406601e00c005a00c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3950068c0d0401a300a30068c015401a305210068c072401a30a630068c283c01a305fd0068c1edc01a307ef0068c070c01a301df0068c042c01a3044f02284005e00f2001785078005e0726001781748005e1346001781758005e1316001783898005e0db6001780698005e00be001780298005e000a001782108005e10860017853a8005e018e001782b88005e0836001780678005e115a0017800b80346008a00d180f881272018f0a0f0063c0bac018f098b0063c1c4c018f00530063c01e4018f05d30063c06ec018f005d0063c0ddc018f037b0063c0dfc018f03830063c0e54018f03930063c0e24018f03850063c0e74018f03810063c0df4018f03bd0063c0cc4018f04f90063c222c018f00170063c1364018f07b50063c1e84018f01d30063c06fc018f078501d24005e141e001781758005e1316001783898005e00a60017803c8005e0ba6001781cb8005e0686001784d18005e01de0017802a8005e0726001781748005e0842001784218005e115a001782078005e002e00c7828a8031e05a600c7815d8031e0db200c780288031e078600c780f18031e0ffa00c780fb8031e0fce03908061c283c018703930061c0ba4018709a30061c0bac0187098b0061c1c4c018706db0061c0e5c018703430061c0e54018703410061c0154018700050061c0ddc0187037b0061c0dfc018703830061c0e1c018704290061c1074018703890061c0e140187039d0061c0e040187037d0061c0ef4018703310061c100c018703a70061c030c018f01e10063c17f4018f01c3052e4030e083a00c385078030e072600c381748030e134600c381758030e131600c383898030e0db600c3802f8030e000a00c381bb8030e06f600c381bf8030e070600c381c38030e084200c384218030e072e00c382978030e075600c3820d8030e035600c28000c283c000303930000c0ba4000309a30000c0bac0003098b0000c1c4c000306db0000c03bc000300a30000c0184000300590000c0154000309dd0000c0014000303770000c0dec0003037f0000c0e0c000303870000c0f9c0003059f0000c1084000305210000c0004018f00c70068c034401b7000f006dc189c01b70389006dc206401b7038501c0403460db600d180778034601d200d1802f8034600b200d180298034600aa00d181c9803460cbe00d183c080346139200d182b48034611e200d1816980346000e00d1837a8034613de040e8063c0e5c018f03430063c0ddc018f037b0063c0dfc018f03830063c0e1c018f03e70063c10a4018f03950063c0e4c018f01ff0063c003c018f03890063c0e14018f03810063c0df4018f08190063c0f04018f06f50063c02e4018f06e30063c04a4018f084f0063c161c018f01a70063c052c018f06150063c1d7c018f08630063c071c018f03a30063c1454018f041f0063c027c018f09b90063c0b8c018f02e50063c17f40565009f83248027e0a6a009f817380aca000309a30000c283c000302eb0000c262c000307130000c03bc000300a30000c0174000300590000c2774000300050000c0ddc0003037b0000c0dfc000303830000c0e1c000303e70000c167c000303930000c0ba4000304210000c14840003009f0000c003c000303890000c0e14000303810000c0df4000300010063c189c018f038f0063c230c018f02ad0063c247412f500018507800060a4200018210800060726000181748000613ba0001817580006131600018389800060146000180778000613460001804f80006001e0001802e8000600b20001802980006000a000181bb8000606f6000181bf8000607060001806380006102e000183d980006000200d180df80346001a00d1826c803460e0200d181d28034603a600d180e681e12013f0a0f004fc0e4c013f02e9004fc0bac013f098b004fc1c4c013f06db004fc03bc013f00e9004fc017c013f005d004fc014c013f0055004fc2774013f0005004fc0ddc013f037b004fc0dfc013f0383004fc0e1c013f0421004fc197c013f09c9004fc23c4013f0a75004fc0b4c013f009f037a4033606ee00cd81bd8033606fe00cd81c180336070e00cd82c1803360f9200cd83e980336083a00cd84a380336071200cd81c280e02018f0a0f0063c0e4c018f02e90063c268c018f02eb0063c262c018f07130063c1b6c018f03970063c0d0c018f00ef0063c028c018f005d0063c014c018f09dd0063c0014018f03770063c0dec018f037f0063c0e0c018f03870063c1084018f05210063c07fc018f000f0063c0e24018f03850063c0e04018f037d0063c0ef4018f08c30063c0cc4018f06f50063c02e4018f01a70063c030c018f01b90063c1364018f07a10063c074c018f03a50063c1cd40f0900c385078030e05d600c384c58030e0e2600c3802a8030e018600c7837d8031e13da00c780038103a01870a0f0061c0e4c018702e90061c268c018702eb0061c262c018707130061c1b6c018703970061c0d0c018700550061c2774018700050061c0ddc0187037b0061c0dfc018703830061c0e1c01870a750061c0acc0187056b0061c103c018702e70061c07dc018700090061c17fc018706d90061c0e94018701e30417402e60dea00b981f3802e60b3e00b98315802e6012a00b980da814ba01330395004cc0d0401330a0f004cc0bac0133098b004cc1c4c0133005f004cc01740133005b004cc016401330053004cc015401330005004cc0ddc0133037b004cc0dfc01330383004cc0e1c013303e7004cc167c01330393004cc0ba401330421004cc210c01330397004cc147c01330669004cc25040133000b004cc25140133003d004cc103c01330815004cc29bc01330759004cc012c0133031b004cc07e401330085004cc026401730399005cc160c017303bb005cc22540173022b005cc08b401730813005cc047c017306e3005cc1ddc017300fb005cc00fc0173022f005cc02cc01730103005cc07ac017300db005cc25d401730853005cc1df401730193005cc06b40173045f005cc05ec08c5) (ReplayFast.packedGroup 3 0xa0f0022c0e4c008b02e90022c268c008b02eb0022c262c008b07130022c1b6c008b00e90022c034c008b00a30022c017c008b00530022c2774008b03830022c0e1c008b03e70022c167c008b04210022c210c008b03950022c1074008b08f10022c24bc008b052f0022c0e24008b01e50022c16fc008b056f0022c106c008b00cf0022c136c008b039d0022c18bc008b03b50022c22b4008b01cf0022c011401b701e3006dc023401b709a5006dc070401b7049d006dc0e9401b70195006dc24c401b701f1006dc1cd410f100c385078030e05d600c384c58030e0e2600c380298030e00f200c382e98030e134600c380dd8030e01a200c3853a8030e0b8e00c380618036e002e05828068c079c01a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45804c801160046004584d18011606ee004581bd8011606fe004581c180116070e0045800080116146a0045803c8011603ea004580f38011601d2004580298011613ba00458290801160ba6004580dd8011601a2004580618011608f2004580228023e0b06008f81c78023e063e008f845b8023e011e00db847a8036e086e07e88022c01e4008b) (ReplayFast.packedGroup 0 0x116141e004581c98011605d2004584c58011605d60045838980116000a))))
def a18 : List (Nat × Nat) := [(0,0x2aa071015a079038018408203b0160074030011), (11,0x76b2aa07101fa0ad03c81c40c205a024010407602f0140074030011), (34,0x2aa07101f009903c818408203b0178074030011), (76,0xaa81c407c026408203b0168074030011), (79,0x1c08d5e17809d047010007903581840a803e01e00ec070037010007402200b), (92,0x1abc2fc1780b003f81fa0f006002f010007903801840a803e01d80e006e020), (99,0xed66b02e895503880fd05681e40e2061024010407602f014007402200a), (102,0xed45d12aa071025c12c03800c0050011), (104,0x1c40a0826411008003c81c40c205b028010407601d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8175800ee1316003b8389800ee01d2003b802f800ee00ba003b802d800ee00aa003b84ee800ee0726003b8174800ee019a003b801d8022e071e008b83b18022e144a008b832f8022e0cca008b80228022e0dea008b84618022e06fa008b81c08022e070a008b81c48022e0a9a008b82e48022e1226008b82b88022e030e008b80f68022e07ca008b831d827fa008b031f0022c0e54008b03410022c0ddc008b037b0022c0dfc008b03830022c0e1c008b03930022c0ba4008b041d0022c14bc008b03890022c0364008b06430022c10bc008b06970022c0e14008b05130022c073c008b01ed0022c0e04008b039d0022c1734008b01030022c0cc408e5003b84c5800ee141e003b8175800ee0e26003b802d800ee00ba003b8066800ee1346003b8077800ee13ba003b81c9800ee05d2003b8210800ee072e003b81ca800ee00760045837a80116114200458461801160722004581be8011601aa00458336801160f5e004581c080116070a004581c4801160b92004582f08011614b2004583c88011606420045816980116129a00458289801160b1e004580f6801160aa2004583e68011602be004580f9813fa0077098b001dc283c007702eb001dc1c4c0077005b001dc0174007700cd001dc268c00770395001dc0d04007700ef001dc015c00770055001dc277400770377001dc0dec0077037f001dc0e0c00770387001dc0f9c00770393001dc0ba40077041d001dc0eec00770587001dc0e2400770895001dc276c00770989001dc0e1400770391001dc0e040077066d001dc1ebc0077037d001dc230c007703bd001dc1e3c00770a1b001dc0cc400770791001dc0c840077039d001dc070c0077094d001dc040c00770487001dc07b40077013b0239400c6072e00318002800c6013200318011800c60686003184d1800c6141e00318175800c6131600318389800c600ba0031802d800c600b20031802a800c606ee003181bd800c606fe003181c1800c6070e003181f3800c60b3e00318420800c6072600318174800c6008a003181cc800c60b060031820e800c60712003181c2800c6070200318071800c600f2003184b4800c6073600318072800c607820031804f800c6025200318015800c60062003b8297800ee03c2003b837d800ee13da003b84d8800ee000e09b88018c1074006300550018c0e1c006308430018c022c006306d30018c23cc006301cd0018c06fc0063000d0018c1e140749002b8371800ae00f2002b8156800ae123a002b8507800ae05d6002b84c5800ae0e26002b8069800ae0146002b8030800ae00a6002b8210800ae0726002b8067800ae09b6002b80e7800ae0062002b8019800ae115a002b80e0800ae082a002b80f9800ae0d4a002b824f800ae093a002b82b9800ae0076002b8428800ae005606c08072c011401cb00050072c0ddc01cb037b0072c0dfc01cb03830072c0e1c01cb03e70072c167c01cb08410072c283c01cb03930072c0ba401cb00990072c008c01cb09a30072c0e6401cb05830072c0bac01cb098b0072c1c4c01cb00590072c016c01cb005d0072c038c01cb00790072c25a401cb039b0072c107401cb03890072c0e1401cb03810072c0df401cb038b0072c0ab401cb091d0072c0e5c01cb03430072c0e5401cb03410072c014c01cb04210072c148401cb04290072c174c01cb097b0072c06ec01cb03bd0072c0cc401cb04030072c039401d702f10075c0bd401d707ef0075c043c077100e5802280396073200e582c180396083a00e581c480396070a00e581c08039606fa00e5800280396141e00e581bb8039606f600e581bf80396070600e581c380396055a00e5848e80396084200e5817580396131600e583898039600b200e582908039600ba00e584bd80396077a00e580298039600b600e5804c8039601c600e5803c803960ba600e583e480396004600e584d18039601a600e5802a80396072600e5817480396108600e581cb80396072a00e5853a80396025e00e581ce8039612ee00e580e7803960bc600e58067803960a5e00e5816a803960f4600e5836980396109200e5802680396057600e583318197201c703990071c160c01c7041d0071c0e2401c703850071c0e0401c703770071c0dec01c7037f0071c0e0c01c703870071c0ab401c7091d0071c262c01c703e70071c167c01c704210071c148401c70a0f0071c1ddc01c700cd0071c25ec10310045800280116013200458011801161346004585078011605d6004584c5801160e26004584ee8011606ee004581bd8011606fe004581c180116070e004581c98011605d200458210801160db60045800080116146a004580228038e011e00e382c18038e01b600e3804f8038e070200e381c28038e018600e381c48038e11a2038e806dc283c01b702eb006dc262c01b70713006dc034c01b70061006dc016401b709dd006dc108401b70395006dc0e4c01b7006d006dc185401b70a3f006dc02b401b7002505224030e0b0600c3803c8030e03ea00c380f38030e072e00c381a18030e01a600c380518030e00c200c3802a8030e072a00c381c98030e070a00c382a88030e071200c382ec8030e148e00c385278030e11ee00c381c88030e0d9200c380d38030e011a00c382fa8030e03c200c3837d8030e109600c382a78030e001a00c381fd8030e107200c382a68030e03d200c382268030e122208968046c079c011b03890046c293c011b06cb0046c15c4011b04af0046c1384011b01e30046c0234018701f70061c20bc0a99009f81bb8027e06fa009f842780f02011f00790047c283c011f03930047c0ba4011f02eb0047c262c011f07130047c1b6c011f00d30047c028c011f00610047c0164011f00550047c2774011f08ed0047c0ddc011f037b0047c0dfc011f03830047c0e1c011f04210047c0e54011f041d0047c161c011f092f0047c0e24011f05bf0047c15bc011f03850047c0e04011f037d0047c0f04011f084f0047c01b4011f06150047c1d7c011f07a50047c027c07f1) (ReplayFast.packedGroup 3 0xe5836780396057600e58342803960b1e06e48039c222c00e703870039c0f9c00e700730072c01c401cb03a50072c0ed401cb016d0072c21e401cb062d0072c170401cb01050072c0eb401cb02e101d04022e07ce008b81d38022e0a5e008b82948022e0756008b806c8022e10b6008b80d58022e09c6008b82308022e03ee008b81ac8022e086e008b81d780eb2005f01d70017c0e5c005f03430017c283c005f098b0017c1c4c005f005d0017c0164005f00530017c0e4c005f02e90017c1084005f05210017c298c005f01d10017c00bc011708170045c241c011706090045c19bc011704270045c06fc011701cd0045c074c011706890045c111c01170133023a400ee03ae003b84d1800ee141e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7381c0801ce06fa007381de801ce066200738201801ce13b6007382c3801ce134600738507801ce131600738389801ce01a60073802e801ce00a6007384ee801ce072600738174801ce084200738421801ce14ea00738097801ce073a00738081801ce09f200738445801ce0116007381f9801ce06460073821b801ce075e00738039803960ba6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7381bd801ce06fe007381c1801ce070e007383e4801ce0556007381ca801ce068200738214801ce072e007381a1801ce05d600738017801ce083a007381c4801ce070a) (ReplayFast.packedGroup 0 0x738002801ce06ee))))))
def a19 : List (Nat × Nat) := [(21,0xed46af2aa071015e0aa04001c40c205702080a403a011), (23,0x5540e202b408203c01d80bc052011), (24,0xaa81c407c02640c204101d8074030011), (29,0x1744aa81c405682640f2070030010407602f01600a003a011), (34,0xe045d10e205e026c0ae056826410007d03c81680a8041), (57,0x76a38115503880fd07082b4132079038816808203b0178074030011), (70,0x6890bc05801fa0fa07c02f015a08003c81840b405402800e004001d), (71,0xe045d12aa0710100079038818408203b01700b003a011), (79,0xc6c5d10e200b8058028), (97,0xe0665f0e205e02820fd07c02b413208003c81c40c205402400f8076038018008003a011), (109,0x1c0caa81c404001e40e204101d80a403a011), (113,0x2e8955038812e09604a01f00780380104058011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41802b8010600aa004181bb8010606f6004181bf801060706004181c38010607ce004182cf8010608420041820e801060776004182c38010607120041844a801061312004181c28010607020041840c801060782004183c780106001a0041831380106144a0041832f8010614760041829780106004a0a6c8006c0e5c001b01290006c283c001b02eb0006c262c001b07130006c015c001b00550006c161c001b09890006c0f9c001b03bb0006c268c001b09dd0006c167c001b03930006c0ba4001b04210006c210c001b01ff0006c292c001b00d50006c24d4001b00270006c0094001b0a6d0006c14bc001b02d50006c0fcc001b04dd0006c0734001b08d50006c06fc001b000d0020c1e1412d9003b804f800ee0702003b81c2800ee0712003b82f4800ee1136003b82a98230a006b09a3001ac283c006b02eb001ac262c006b0713001ac03a4006b005d001ac014c006b0055001ac2774006b05b1001ac0014006b0377001ac0dec006b037f001ac0e0c006b0387001ac0e4c006b02e9001ac0e5c006b0395001ac00bc006b003b001ac07d4006b004f001ac00d4008305830020c0e3c008307630020c0c7c00830a250020c197c008306650020c2034008305170020c10dc00830a750020c0e94008303890020c04bc008303850020c0e74008306210020c0e04008300a70020c0df40083071d0020c27ec008303bd0020c0564008300cb0020c040c0083080b0020c26540083063901da400d605d600358017800d6134600358507800d6131600358389800d601de00358074800d601a600358030800d600ba00358029800d600aa00358002800d606ee003581bd800d606fe003581c1800d6070e003581f3800d60b3e00358210800d6072e003581ca800d607260035820e800d60712003581c2800d60702003581be800d6077a00358045800d6004e003584ef800d60cbe00358519800d61456003581c7800d60c5e003583e4800d6006a0041800380106008200bd841181a42006b058f001ac0cc4006b0389001ac0e0c006b0387001ac0f9c006b038d001ac04bc006b040f001ac0e74006b0035005ec040c017b04b7005ec13e4017b00bd0072c10ac01cb00c10072c0ecc01cb00a70072c0ed401cb03ff0072c18e40749008b81758022e005e008b80028022e083a008b81c48022e070a008b81c08022e06fa008b81de8022e0662008b80eb8022e1346008b81ca8022e0682008b85078022e1316008b83898022e00be008b80298022e13ba008b81bb8022e06f6008b81bf8022e0706008b853a8022e025e008b81ce8022e0206008b827c8022e010e008b81c78022e144a00448043c1074010f0a0f0043c0bac010f098b0043c1c4c010f00d30043c017c010f005d0043c0154010f09dd0043c0e1c010f03e70043c167c010f02a70043c0e4c010f02e90043c1084010f08430043c0e5c010f03950043c1f24010f02ab0043c0134010f052f0043c14b4010f0a250043c0b54010f03230043c290c010f04370043c18bc010f03af0043c1b24010f00510043c07a4010f00a70043c1e1c010f068b0043c214c010f04df0043c07e4010f01ad0043c225c0769005181f3801460b26005181d6801460bc6005180e7825d2009b02ab0026c0364009b041b0026c138c009b040f0026c10ac009b05150026c013400a306630028c1c6c00a303af0028c073c00a3097501d64013e03ae004f84d18013e141e004f81758013e1316004f83898013e01de004f802e8013e00b2004f84ee8013e000a004f81bb8013e06f6004f81bf8013e0706004f81c38013e0726004f81748013e0842004f80ff8013e009e005182c18014600e6005181c88014613b600518487801460a82005185068014606620051804380146072a005181a0801460852005181cb801460686005180028014606ee005181bd8014606fe005181c180146070e005185078014605d6005184c5801460e260051802c801460842005180eb8014613ba0051802e801460726005184d180146009e005182c18014605d2005180778014600e6005181c88014613b60051850680146066200518201801460ede005184318014603fe00518487801460712005180d3801460d92005180698014600a6005184218014614ea0051809780146073a005180818014609f2005184458014600a2008b81778022e05aa008b81918022e086e008b80458039603d200e58053803960d1600e584888039609be00e5844b80ed20117076f0045c218c0117005d0045c0e5401170a410045c1a04011705e30045c073c12e9007381c9801ce115e007383fe801ce01aa007383d7801ce063a0073827181b9a00a305830028c0e5c00a303430028c268c00a30a0f0028c0bac00a3098b0028c1c4c00a300ef0028c017c00a3005d0028c015400a309dd0028c0e1c00a303930028c0ba400a304210028c210c00a3076f0028c163400a308630028c036400a3041b0028c138c00a3040f0028c100400a300090028c0b4c00a309950028c1b6400a30a790028c0ed400a301e30028c0e4400a3083903f34013e05d6004f80178013e1346004f85078013e1316004f83898013e01de004f802e8013e00aa004f84ee8013e11da004f82d88013e000a004f81bb8013e06f6004f81bf8013e0706004f81c38013e07ce004f81c98013e05d2004f82108013e072e004f81c58013e083a004f81dd8013e0b0e004f81c48013e13b6004f81c28013e0702004f81be8013e077a004f81988013e010e004f853a8013e00e6004f81c88013e115e004f83fe8013e01aa004f83d78013e00a2004f80278022e09c6008b828a8022e086a03e08043c0e54010f03410043c10a4010f03970043c0d0c010f04030043c0e24010f0a0f0043c0bac010f098b0043c1c4c010f005d0043c014c010f00550043c0e0c010f03870043c0e4c010f02f10043c0bd4010f01e10043c009c010f09df0043c0ee4010f058f0043c043c010f00870045c06fc0117000d0045c001c011703a50045c103c011707850045c074c09b1) (ReplayFast.packedGroup 3 0x4f82c18013e1422004f81c88013e115e004f806a8013e118e004f82718013e0946004f822b8013e0bc2004f84528013e0bda004f81918013e07fa004f846c8013e0602004f818481692008309a30020c283c008302eb0020c262c008307130020c03a4008300590020c015c008300550020c2774008304210020c0e54008303930020c00ec008306150020c1d7c008300410027c160c009f06f50027c2064009f03810027c0e14009f03890027c019c009f06a30027c1784009f038f0027c2624009f0a250027c197c009f0a3b0027c15c4009f0025053640106141e00418175801061316004183898010600b2004184ee801061346004181c9801060076004183af80106072a0041830a8010601d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b1001ac0014006b0393001ac0ba4006b0395001ac00d4008300410033c013c00cf03890033c0e1400cf03810033c027c00cf006d0033c02b400cf06490033c0b8c00cf02e7052f4013e03ea004f85078013e05d6004f84c58013e0e26004f80778013e13ba004f81c98013e05d2004f82108013e083a004f82ec8013e0d46004f82e48013e143e) (ReplayFast.packedGroup 1 0x6b09a3001ac283c006b02eb001ac262c006b0713001ac0164006b0055001ac2774006b))))
def a20 : List (Nat × Nat) := [(6,0xe046af2aa07101fa0f005782b40f2070035818008203b01700a403a011), (26,0x2aa071015a09903c818008203b0160074030011), (29,0x17443880ad03800b8058028), (38,0xe806ed2aa05e026c12e08e03981920bb05c02dc15208804001e40e205701f00f007603801b80c806002f010007402200a), (39,0xd621c404001e40e20600208074024011), (40,0x3b51c58d5e12e06482e016e0a904401c40cc06401f00ec06002f), (57,0x7030e205f82f012e04001fc0f207101f00e006002f), (67,0x76a3811a1caa81c407e03981920b80548220100079038816808203b017807402200a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2784768009e000a002781c98009e05d2002781088009e0436002781df8009e0aae0027810c8009e10c6002784c48009e06fa002783568009e0702002781c28009e07120027820e8009e0ea2002782c18009e004e0035810e800d60ec60035818f800d6144a0035832f800d612660035840e800d60ae200358180827fa004f0a0f0013c0014004f03bf0013c0df4004f03810013c0e14004f03890013c1074004f05830013c0864004f09dd0013c0bac004f098b0013c1c4c004f00230013c085c004f0a590013c0164004f02110013c204c004f053b0013c0e4c004f07510013c1d7c004f03950013c1854004f081b0013c1784004f08ed0013c105c004f00570013c0154004f021b0013c2624004f05570013c1ab4004f00ef0013c1084004f01ff0013c1f3c004f00d50013c1c14004f035f0013c24d4004f02150013c0794004f01c70013c009c006b0025001ac055c006b08a7001ac29b4006b085b001ac15c4006b047d001ac077c0f3900318003800c6082e00318507800c605d6003184c5800c60e2600318077800c601a60031802e800c600ae00318029800c600aa003184ee800c611da003182d8800c6000a003181c9800c605d200318210800c60a42003181cb800c6072a003180e4800c614c6003180eb800c6007a0031810d800c6077e003182ab800c61312003181be800c60d5a003181c0800c60d9a003181c2800c607120031820e800c60ea200318018800d603ea00358027800d600ce00358511800d6141200358039800d608d600358468800d600f20035810a800d608f600358105800d6043e0035810e800d60ba6003580bc800d60f320035819f800d6034e003580dd800d6064a00358199800d61002003584f4800d606ce0035809e800d603e604628018c00140063003d0018c0efc0063037d0018c0e04006303850018c0e240063041d0018c160c00630a0f0018c1d44006308ed0018c001c006304170018c0bac0063098b0018c1c4c006300570018c01540063021b0018c2624006305570018c1ab4006308630018c03a4006300610018c2774006303930018c0ba4006302190018c008c006302170018c296400630031001ac0874006b0763001ac0c7c006b0a25001ac197c006b0665001ac05d4006b081d001ac1574006b0213001ac077c006b087b001ac057408f900318507800c6000a0031801e800c6077e003181be800c60702003181c2800c607120031820e800c60b0600318003800c60432003184ee800c605d6003184c5800c60e2600318011800c6042e0031852c800c60ea200318476800c6082e0031802b800c600aa0031810d800c61312003182ab800c60d5a003180eb800c601de0031802e800c6072600318174800c6072a003180e4800c603fe00318375800c60f9e0031806a800c60cda003183d7800c60bc2003180f4800c60f2200318190800c6038600318169800c613ee00318289800c60b1e003180ef800c612aa003183de800c612b6003180af800c6042a00318528800c602e6003180b5800c606b6003182128120200470a0f0011c1d44004700ef0011c028c004703930011c0ba4004704210011c1484004708d100074001e141e000781758001e1316000783898001e01a6000780308001e00ba0007802d8001e00b20007802b8001e00aa000780028001e06ee000781bd8001e06fe000781c18001e070e000781f38001e0b3e000784208001e0726000781748001e0842000782908001e0852000781cb8001e072a0007804c8001e0046000784d18001e0686000780188001e006a000781cc8001e01c6000781568001e0b06000783e48001e123a0007820e8001e0776000784c48001e07120007844a8001e070a000781c08001e0116000781168001e013e000783718001e02520007805e8001e0736000782e88001e0cca000783be8001e074a000780388001e0c9200078003802fe004a00bf8171802fe117200bf8308802fe0bbe00bf8391802fe045e00bf82d4802fe0b2600bf833e802fe09be00bf82e0802fe03d200bf80e7802fe110a02308038c0e6400e303410038c03a400e300590038c0ba400e302eb0038c283c00e305c70038c158400e300330038c145c00e30071005fc07dc0be1003383e4800ce07ce00338507800ce0e46003382c9800ce006606868038c171c00e300e90038c016400e300530038c07bc00e305170038c024400e302e70038c0b9400e300770038c26e400e302310038c002400e305070038c01c40c3100bd81cb802f6141e00bd8175802f6131600bd8389802f600ae00bd802a802f6070e00bd81cc802f6055a00bd848e802f6131200bd844a802f6045a00bd8094802f60b0600bd820e802f6134600bd81ca802f6068200bd8069802f607ce00bd82cf802f6072600bd8174802f613b600bd83be802f60cea00bd81d2802f6014e00bd815b802f6056200bd8324802f6000e00bd8171802f6038600bd8308802f6045e00bd80b1802f60b8200bd81b8802f6021a08e88056c1cc4130100a780ff8029e141e00a781758029e131600a783898029e00b200a781c98029e05d200a782e38029e0ac200a7808a8029e081e00a784dc8029e037200a780e68029e0e6a07848045c00c4011700050045c0ddc0117037b0045c0dfc011703830045c0e1c011703e70045c0264011700230045c00d4011703990045c160c011703bb0045c225401170a0f0045c0bac0117098b0045c1c4c011700570045c0154011702ad0045c2474011709890045c1074011700590045c016c0117005d0045c038c011709a30045c03a4011700530045c167c011708410045c0e5c011703950045c00bc0117022b0045c01040117077d0045c276c0117039b0045c1994011703a50045c019c0117065f0045c08c401170a750045c18e4011701510045c04bc0117022f0045c040c1015006780608265200830a0f0020c0bac0083098b0020c1c4c008300ef0020c0174008304210020c0e5c008303950020c0e4c008300bf0020c290c008307cd0020c0b4c0b1d) (ReplayFast.packedGroup 4 0x6b0027001ac03dc006b01f5001ac00c4006b0007001ac105c006b0a0f001ac0bac006b098b001ac1c4c006b00a3001ac015c006b0055001ac2774006b08ed001ac16c4006b0005001ac0e4c006b02e9001ac0e5c006b0395001ac0844006b021b001ac0efc006b0557001ac1b8c006b0989001ac0df4006b06ad001ac0e04006b0385001ac0e24006b041d001ac013c006b00db001ac079c006b06db001ac2344006b0079001ac082c006b021d001ac23dc006b0a4f001ac087c006b01e5001ac17d4006b01a7001ac0854006b0197001ac2784006b013f02314009e0062002780038009e141e002781758009e1316002783898009e00be0027802e8009e00b60027802c8009e00a60027802a8009e000a002781bb8009e06f6002781bf8009e0706002781c38009e07ce002781c98009e05d2002782108009e108600278013800d60a3e00358334800d6128200358005800d6081e00358537800d6102a003583ac800d6009600358066800d60636003580fc800d6010a0035806c800d601ae003584fa800d6006a0071846e801c6107e08d2801ac218c006b005f001ac27d4006b00e9001ac0154006b08ed001ac16c4006b0097001ac0eec006b083f001ac0e3c006b0a25001ac197c006b0641001ac17e407c50027820b8009e141e002781758009e1316002783898009e01d2002780308009e00ae0027802a8009e13ba))
def a21 : List (Nat × Nat) := [(3,0x5540e203e013204101d8074030011), (17,0x6b10e205e0282079038018408203b), (19,0x15503880f805601e40e004101d8074030011), (24,0x15503880f805601e408203b0178074030011), (25,0x76a35782000e206a032010407c03c01b80c0052008), (26,0x15503880f805601e408203b0160074030011), (32,0x3b51abcaa81c404001fc0e204101d80bc03a011), (51,0x155038812e08e01c409e030017808003a011), (83,0x15503880fd06682b4154078038810405c02900f007402200a), (86,0x33c1920b7057826410e084)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x98175800261316000983898002601d2000980308002600ba0009802d8002600ae0009802a8002613ba00098002800260726000981748002608420009801780026019a00098013800260062000981c7800260ec60009818f80026144a0009832f800260cca0009853a800260f7200098004800d60bb2003582f4800d613f20035840e800d60aba003583ae800d603be00358314800d6041a003580ba800d602ba0035843d811f200130a0f0004c0bac0013098b0004c1c4c001309a30004c199400130a250004c0c7c001301d50004c105c0013005f0004c014c001309dd0004c23b4001303770004c0dec0013037f0004c0e0c001303870004c0e4c001302e90004c1084001308430004c0e5c001303950004c0e24001303a50004c0e14001303810004c0df4001303790004c230c001303bd0004c1ab4001306f50004c0cfc001303310004c14bc001300d90004c106c001306430004c1a5c0013042f0004c144c0013040f0004c07b4001301cf0004c088c00130009001ac11cc006b01bb001ac25fc006b056d0112400c6000e00318005800c603aa00318000800c605d600318017800c6004e00318002800c6131600318507800c60e260031802d800c600ba00318066800c6134600318077800c613ba00318210800c6072e003181ca800c60726003180e4800c613b6003181c8800c60cda003183d7800c60062003581be800d60702003581c2800d60712003582f4800d60bc2003583ae800d614b2003583c8800d60642003582aa800d605a6003582fb800d613ee003582c7800d603da003584aa800d60f9a003580af800d603e604fe8018c262c006309a30018c283c006302eb0018c1c4c0063005d0018c03bc006300050018c016c0063002f0018c0334006301d50018c0004006300270018c276c006303910018c1ebc006303950018c0e4c0063066d0018c0354006301ff0018c075c006303970018c0d0c006304170018c015c006300550018c2774006308ed0018c0ddc0063037b0018c0dfc006303830018c0e1c006303e70018c0ba4006304210018c10a4006303790018c230c006303bd0018c08a400630a390018c218c006309890018c0e8c006306ad0018c107c006307910018c0c84006301c30018c0b4c006309f70018c144c0063068f0018c163c006301df0018c088c0063035b0018c1f34006307bd0018c21ac006301f30018c0894006301530018c1d5c0063095304464009e041e002783ae8089a00170a0f0005c0bac0017098b0005c1c4c001700e90005c017c0017005b0005c014c001700550005c0014001703770005c0dec0017037f0005c0e0c001703870005c0e4c001702e90005c1084001708430005c0e5c001700310005c009c001700f70005c00d40017051f0005c19a40017000b0025c103c0097003f0025c1ed400970a6f0025c20540097004b0038c0c6c00e301f90038c035c00e300d50038c02cc00e30a490038c0e4400e3083f0038c0e3c00e306610038c186c0c25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6150006c03bc001b04210006c07fc001b000d0012c0e04004b03850012c0e24004b041d0012c17a4004b07cf0012c1784004b081b0012c160c004b0a590012c0354004b09350012c1c14004b06ff0012c00940063054f0018c07cc006305c70018c055c006306170018c07b409fd000d85078003605d6000d84c5800360e26000d802c8003613ba000d84d1800360726000d80028003603aa000d801d800360ebe000d81ca800360c2a000d80008003606ee000d81bd8003606fe000d81c180036070e000d81f3800361032000d81e0800360452000d837a80036001a00318431800c60746041e8013c0884004f089b0113400260016000980ea800260002000984d180026000e0009820b80026141e) (ReplayFast.packedGroup 1 0x6c009c001b0a0f0006c0bac001b098b0006c1c4c001b00590006c2774001b09a30006c0e4c001b00050006c00ec001b075f0006c0e54001b))))
def a22 : List (Nat × Nat) := [(4,0x15503880f803c81c008203b0178074030011), (5,0xaa81c407c02b00f204101d8074030011), (6,0x15503880fd05682600f2070030010407602e0160074030011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1344 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1344 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1344 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1344 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1344 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1344 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1344 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1344 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1344 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1344 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1344 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1344 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1344 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1344 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1344 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1344 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1344 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1344 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1344 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1344 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1344 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1344 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1344 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1344 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1344 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1344 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1344 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1344 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1344 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1344 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1344 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1344 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1344 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1344 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1344 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1344 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1344 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1344 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1344 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1344 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1344 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1344 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1344 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1344 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1344 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1344 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1344 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1344 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1344 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1344 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1344 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1344 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1344 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1344 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1344 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1344 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1344 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1344 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1344 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1344 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1344 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1344 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1344 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1344 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1344 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1344 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1344 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1344 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1344 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1344 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1344 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1344 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1344 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1344 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1344 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1344 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1344 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1344 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1344 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1344 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1344 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1344 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1344 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1344 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1344 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1344 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1344 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1344 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1344 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1344 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1344 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1344 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1344 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1344 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1344 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1344 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1344 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1344 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1344 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1344 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1344 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1344 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1344 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1344 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1344 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1344 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1344 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1344 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1344 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1344 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1344 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1344 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1344 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1344 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1344 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1344 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1344 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1344 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1344 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1344 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1344 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1344 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1344 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1344 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1344 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1344 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1344 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1344 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1344 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1344 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1344 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1344 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1344 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1344 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1344 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1344 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1344 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1344 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1344 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1344 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1344 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1344 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1344 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1344 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1344 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1344 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1344 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1344 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1344 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1344 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1344 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1344 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1344 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1344 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1344 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1344 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1344 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1344 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1344 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1344 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1344 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1344 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1344 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1344 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1344 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1344 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1344 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1344 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1344 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1344 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1344 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1344 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 19, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1344 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11027) : outRef i%2≠0 → outRef i/2<1344 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he129_151 : i<9664
      · by_cases he129_140 : i<8960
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
          · by_cases he134_137 : i<8768
            · by_cases he134_135 : i<8640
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
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
        · by_cases he140_145 : i<9280
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · by_cases he143_144 : i<9216
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
          · by_cases he145_148 : i<9472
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
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · by_cases he149_150 : i<9600
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
      · by_cases he151_162 : i<10368
        · by_cases he151_156 : i<9984
          · by_cases he151_153 : i<9792
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
          · by_cases he156_159 : i<10176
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
        · by_cases he162_167 : i<10688
          · by_cases he162_164 : i<10496
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
          · by_cases he167_170 : i<10880
            · by_cases he167_168 : i<10752
              · have h := routePg167 ⟨i-10688,by omega⟩
                rw [show 10688+(i-10688)=i by omega] at h
                exact h
              · by_cases he168_169 : i<10816
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
            · by_cases he170_171 : i<10944
              · have h := routePg170 ⟨i-10880,by omega⟩
                rw [show 10880+(i-10880)=i by omega] at h
                exact h
              · by_cases he171_172 : i<11008
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11027 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11027 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11027 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11027 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11027 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11027 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11027 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11027 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11027 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11027 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11027 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11027 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11027 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11027 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11027 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11027 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11027 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11027 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11027 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11027 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11027 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1344) : newAt i<11027 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_10 : i<640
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
