import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x921c2a339741cf39501cc394462b19909a91a206092d5a4a6925e486226249692143ca0c70a980c60a930c58a9092108a022481bd22382890a084bc13482f300044be12f419e06742eb0ba82e90f1c3cf04341090f083bd0ef010604142e20b7c2db0b682900a3810003fc0fd03f00fb else (if page < 2 then 0x5364a3758156251d147341ccd4d11cdc736548073153307391ce157e1cc94cf1cd551c91ec14d92e1228937a4d493224b792ae49c2a88fb12a74aa13ebe4b6926c8a939848a34948e5e488e4d2931a4b592a649a92244d713664c592d24a892664883ea03293e903273e864b3929e498 else 0x93c64eb93924da93364be92c24a1924526e497d26d49c6514938e4d992f64af928249094024d143ed10e444111256b16eb5c0904e41410534170f643d8cf743db4f6c53796cc3dc0f6f5ba24e9938a4d8932e4bc92ba49f923cd5632d959632c96282ee8bab2ec8bb85494a2f28fca2e)) else (if page < 4 then 0x778defc70a1ef57be9ef677959f477719f27761ba46a0dc1d70b59db6c0dc23707dc1e6759afc64919236e89aef6a75a956469918645d9cc67299c9947651c946a51793e24f393b64e693724cf93024b2928e493946e519945a4f293964db933a4bf928a4924d293584d7251894564f6 else (if page < 5 then 0x90aa4298aee2c7892e184860e1958f1a3c5864645f84661248e4e0007e69fa47e5e3b67ea1ec17b09d6c75be37f75c63828eaa37d555d55b6cde367684e3656611ee14da936f4d9ddc64a0528549f927f74a5d407531bb784f5b3184ea1376a8a06968420a2683a09a683209672e1c2c else 0x2fb8be02c3cb0e2c34b0c2bb8ae02b4cab2253c94c252894824608e61ee47b71ed87b51664598165c59514d8520141d7995dfd75e5d657455c6170c5c156fb5bbd66d596564f59016125799534445d0623ee0f7839b8e1735cccba2ef4aaa29108b120c875813a43de0ccc2ad0778156))) else (if page < 9 then (if page < 7 then 0x4a081f20747860b641a103f80f804100ef956654c506d41a50614165045410503d40a502540850153fc4fe93f94fe13f64fd13f34fc93ef4fb53ec4fa908642110824204fea3f98fe53f90fe23f00ed13b3cecd3b30ec93a90e8036c4daf36b8dac36a8c153050c133044c103038c0c else (if page < 8 then 0x8dba4058d6e3f18a49f7985cdea08419d9276d207b76ae07665c997181b594976a99477699da36c099df644990d583d6d05d5574b5d20fb43ed97035244e135ba96cd5b2964a2a9962420b482f20b9627580d2252884f5420c4e162098143382414138181403810d943634d8c04a8823 else 0x1dc477f0080811203080b203c81342f90103bf14475a8562255e16e65b216c7591160154656fe5bf405a05ad4c85de228f4c5e21c48757a45e5254b952a549951e544950e542950653e00d5c0629a9c072104a5820fc35e45b4d2503e490838bccf134853cb77023fa9159f0c906e409)) else (if page < 11 then (if page < 10 then 0x68f1bd86fc9b7a853c94d908c0854915333955926c06d526200e01ac0128de075d808c8841fc811fcf7284756b8953cf06318208c7041c043508050067002f8f20b646d9816a48a5e85453c71f4e296b93684a5f4f3d01a5bc591d416254d35d476d29a54e9497084234f21006595adb else 0x4f40b1d11f80053488d2d3480dc7378839309692b107bd3c64f2042910c517345d442611d448e07ac33f08b47cb089c3600d9c1f5659196085d617f6901a4169d9d856d41dd108c5c3e6d55b4e8c3e3116951b966b761307159c5369c8180098d6327c65bdc686a08669d5a3787be1ed) else (if page < 12 then 0x4300247090032e31a1f81270d5eb586a2a057d22cc20d64130db50e21234dd838b4e21388825d288c12337101194a900f40b5cdfb22148864ecc2ef861dd2d82412c004d1353697c2c716e5ed66b498c76b055cc339498a190cb7d27cc7c84af07e00c9430866f836908a109b42692b7 else 0x3c1ce653990fb25e5836a5a7c27a1c7558e0e2c72465755f75afc279416994b6f9c3f85b8c72105b8a039551b0e65a0696021c3655ad9fd67c9c086579dae07621b9c38c01131f0d74e06be55720955ec57e01f458d44612124464112026f271d5f551214c955e551a4048efe5915449)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x505059b15045132365cb2370c36b10b03360c90f3f18ec04b387c39e4cd8b9c4cdd0df0c0924a295c9d311504a605887f710bd3403d641200c04dea754126f609020104553c0119d10a3cb830d0c852488ab973a04c89e17190e335adc48a09f655037007c434647dc0874d3774c0b15 else (if page < 15 then 0x5af9103567d6bc27350ec09196310e64a720ce40b327acb5f2d74b600a2c6f718c82bc20dc24f37241110d1437c04e0de8405069e1a501e13e045e43ce03810e0037e08f4a7026f9b3607146683df0f833744dd00be030e49942054a8c5e61f51a4704cccac6478e2658a813d67f1790 else 0x37189885cf1b9987b0d245acc417325c43a900a1b902502bd6f7c0e4164083c3470e0c7fdd5f304881f21728985312cb452c58c1636297b91afd01317f4f3245bd1205d41b5f1019b9b08c8f4e106079f175cd1511159691c882000e8175604509c444256d520584790240ddd0e8d332)) else (if page < 17 then 0x1e407a12306c420f8d4c43c866912c81634aecf408395a551c9c2021b3cd6b4d3d0e3490587f8fa9ab3014d8120144d64738181b6071a80667078460798185ec1b8f2ebc7f612221313dc49d808b0e180ac485159c06d46d51056065c64c50092474909261358438c0e2062e0e6141d else (if page < 18 then 0xb1883b44b1b5c86add5c1f18236953906303209ab1008f7919ec67c7e2c6f92d847cc106cf7a48b864b347819a05b039d31a90d50e1c24138aca540df437b290ca485ffd8ac10288211bb484d1f7c60d3895b260be8a3c5629b7b6d34f0f7431a0726e0f3c49750237721fd7504d685 else 0x5d1e1c37ffa3e9910ca7f0490126047c11633291b39568a0926c0d55653cb9d2730a451f74c523add64d5aecfcd3e1019883ed2a818947180fe53a239ee0cf6c449f72110412747e46a7205ec34350e311324a0d5f745762af0a9448dc8ab0ce86d24ce1f7c4968a2435b13e65054d6a))) else (if page < 22 then (if page < 20 then 0x587dc197491b127e20ca82e1183e32942c21ad8409493417c116d6f294f046e3a8053194ec35618701b30170c95453806a03612ab05bd5fc171dd3535816c119bd2a23854d5e6001c86834e16a787de54557618f6325fc71509b6c74e9cbc5549f2355ac02b83fe1c96fc589382663d9 else (if page < 21 then 0x274813731f4c6c13a8f5d44948d32e44cf50ab944606dd92e0f8dc5b814569d1540fc82930a8056792af3d60ba802b487b3da01f15ad13cc173c7a71ea16ed7da512137686c21e44df30ea110627a63c702788a44aa868c4ad84c432c46b739c512b286c62d0e4039c1998dbe3dcce55 else 0x61d924b0570359335ce793a84335735c2e8388dcd968f561949c121f49010f55d34a6140949b643190c740992a021b88b63288a4f331c30b7631a780150860014813968b1a0a6b259a135bcd6781c92bf3588d633598d718768fce2e685660020b900c106566a8036213e8f5707382b4)) else (if page < 24 then (if page < 23 then 0x1669e27190132610459c13d7d32b6da5b6834d93cd1a4c1211ad0cde19e86081b6cdf033d062a52b586b78a8f41658c40b1c0470085b06e848806977da80a284715668244afa69ec5f13350982782c1c77a18bb17a0cb6c40b4e7a334c3ac0eac85f337609b0ade0c35d8d496767c225 else 0x284803062091761a346bc62741d5075c66e02909c94508c7218104683cc0b5b18c49d543950ff406c48126c42fc1778320375922f7965950679cac93dad4a94f382fd1944b8f5980c8e41147083235a53278c9bf3209db67519d086805cbe72343037b7cd93357125976006da7449970) else (if page < 25 then 0x6290c651a6c6271c25e3e7b8c67723d5f75762c3b94310cc0608c0ca409c2be314c6282d790e743a128d017828f12706343c6cddb4f10b870934f890161256185c11c45b83720d506002e0110c12649ae2da55691a40a0a011da240b0c9f8383524c5aad03f1c1867d49109af08b8b4d else 0x95757c20d384011a442af44b86520ad50c8028c1e74879fd47550f357f942171b005fe651544b7cecc6b5571f5e7af8cd5620c6d7657d89e7e01f7f186440e45b0c6765ac6876e1c69c1c786f30fd471b373911e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xd6468a1a2c43a227c77f984c56e1bc0d713f666133594bde984c6f4417ca2d19ecbe01d84c72984c5980e14551652870f1994d6048a86510a4a6132908a950d8cdd50eb439d17dc366305867a1c84bca05c4a07984c67d1c7261305bd1b10ca000048a5ab2323475f48a12311e386b9 else (if page < 2 then 0x4706dd1da0ae4984cff6984e613984d0d9984e613984e6131b9e613984e613984c7843748bc41b5e61344326135a29d862fcd0bd1b6a613984d0eb0d1884e2fd47750aee61319f07331a48777191a6132828a411b0068c1a46613984ca161571f9441dcbf2984e613984da062f0ca37 else 0x5ba86d0984e613984e6134302613984e613984c6b0984e61348946ec984d725984c7ac3750bfb984e613984e613984cd5f984e613984e613984e6130f266130b1cc1b154a61333a0a091a4c6dc984e613984e613374e613984cb40984c7121d805e55aa8bcc14dc87f7a66613984c6d6)) else (if page < 4 then 0x984cd13736a613984e613984e613984e6135f00f0d28bc37a984c7ae984e613155dda474144da984e613984c6c1984e613984e613984e613984e613984e613984e613984e613984e613984e613984d7f5984e613984c68f984e613984c6e517e6613984d891984c64d42fe613984c6fd else (if page < 5 then 0x984e613984e6131ac43c6984e613984e6133578bdc984e613148e613984e6130c356e9984c36c21f46ea30ba6131d18d57984e613984cbf905dc5190d82613984e613984e613984c6b23fdcbc9984e613984cbf4984c76e984c0570e6a26d984d1b0984e613984c56d984ca0b0609f14 else 0x464065b984c174984e613984e2892fd8697984e613984e613984e613984e6131a5a613984e613984c4f0984c6bc984cdd1984c39f984e613984e613984e613984e613984e613984e613984e613984e613984cbc7984e613984e613984e61328ca613984e6130c12613984e613984e613))) else (if page < 9 then (if page < 7 then 0x984e613984e61330c41dd984c15d984e613984e613984e613984e613984e613984e613984e613199e613984e613984e613984e613984e613984e613984e613984e613984e613984e6133d606781b6e613984e613984c39e984c6e6984e6133f6a6131b86613984e613984e6133408d5b else (if page < 8 then 0xa6e6132f183b9984e613984e613984e613984e613984c2ca984e613984dd69984e61375ae6130888690984cbf0984e613984cbc2984cbc5984e6133f0e613984e613984e613984e613984e613984e613984e613984e613984e613984d318984e613984e613984e613984c04d984e613 else 0x984e613984e613984e61306f2613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984cbf1984ca0c2b96613984c39b984e613984e613984e613984e613984e613984c3a91bb6613)) else (if page < 11 then (if page < 10 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984cbd6984e6132fde613984e613984e613984e61330c261333a661362ae613984e613984e613984e6132976613984e613984e613984e613984e613984e613984c3c4984e6130f62613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613) else (if page < 12 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e61300de613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else (if page < 15 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613)) else (if page < 17 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else (if page < 18 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613))) else (if page < 22 then (if page < 20 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else (if page < 21 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613)) else (if page < 24 then (if page < 23 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613) else (if page < 25 then 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613 else 0x984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613984e613)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4a4223a4052027004e701b80bc04fb80bc04e007ce037014809f7014809c00fb80bc052027c202100c80470808403a011c202100e80670808403e0118403e019008e1010807c03b1f08ec7c2331f088df00f806c02f1d08cc742237403a015006db01d806c0176c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806e32111ae03700f805eb80dc032017dc032017003ee01f00c805e8804401e0098803c01a0098403e011007cf017807c01f3c05e00f005cf017804401f3c03e011007de01f008803ef008803c00ff008803c00f3c02200f005de011007802fe011007802e8813402200d9a02d00e8036680b401a005b403a00d002cd016804401b3403a011006da01d0088036d008803400bd008803400b3405a00d005da01d006802ed0088034017d008803401724032011004d2019008802648064012005a4032009002c9008802400b48044012005c8044012005,0xab70aa10a730a450a1809ea09bd099009620934090608d808ab087d08670851083b080d07f707e107b307850757072a06fc06cf06a2068c065e0630060305d605a8057c054f052104f304c50497046a043d041103e303b6038a035c032e030002d302a50277024a021d01f101c301960169013d010f00e200b400870059002c0000) else (if page < 2 then (0xf206102c8127081640aa019f206102c8157c81840b2057e2061028804788144092011c20510248047881840a2049e205102680470814409a011e2061028813688134092011c205102681278814409e011c20510278047881840a204fa204f02480470814409e049a204f02680470814409e04da584266812408a005a0847ff80fc0760379d84be7612d9d84a67611f9d847676119bb03d80ec0377607b01d80aeec07602b00ddd80fc07601bbb01f80ec0573708fcdc2336e07701b805edc0ee037013db80dc04e017b703b80fc06f6e03901b809edc07e03901bcbc25b2f094cbc23f2f08ecbc2332f088ef017809c01fbc05e02b007cb42532d08fcb423b2d08ccb4223ac07602f015f602f015802f580ec05a02bec05a02b005f602f01680ae5211f94847652119,0x948091a08ec08be089008620834080607d807aa077c074e072006f206c406960668063a060c05de05b0059a056c05560528051204fc04e604d004ba04a404750446041703e803b903a3038d035e032f030002d102a20273025d02470231021b020501ef01c10193017d01670151013b012500f700ca009c006f0042002c00160000) else (0xbc84eef2137bc84bef212dbc84a6f211fbc8476f2119bc8447f81dc0ce037f207702b80dfc81dc0ce037fe07903b80dee2161b884bee212db8847ee211db88466e2111b7851ede12bfe06f02780bff81bc0ce02ffe06f03580bff81c40de02ffe071037813ff81c40de067fe07103781af6819409a02de206d02680b7881b40ca02de206d03580b7c81a4092029e206902480a7c81c40d2029f206903280a7881a40ca029e20690328127c81c40d2065f206903380a7881a40ce029f2071034819ec2137b084bec212db084a6c211fb08476c2119b08447081640a2021fe06102f807ff81840be04fc205f02b807ff81840be057fa06102e80770817409a01dc205d02a8077081740b601dc205d02d8137c8164092019f206102c806708164092019,0x91008fa08e408ce08b808a2088c08760860084a081c07ee07c00792077c07660750073a0724070e06f806e206cc069e06700642061405e605b8058a055c052e050004d204a404760448041a03ec03be039003620334030602f002da02c402ae02980282026c0256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x37c14209f04bef828413e09ba104f826c11f4209f04e826f6c17609d04ddd827c13a09bd705b827c12f6e09f04b821f5c16e09904bdb826412e087b704f826412fa20a104882368412208d044d0827c12208fcf057827c11f9e09f047821f3c15e08f045e782bc12208fcf04f824411f5e09f048823e7c12208f043d7824411e08bcd04e823410b5a09d04682173413a091046e6827411a08bc90548264113920a9048822724152089042e48264112085a904c822410b920a9044821f24132089043d48264112087bf85f6fe179bf85c6fe161bf8506fe13bbf84defe12fbf84b6fe129bf847efe11dbf8466fe111be85e6fa171be8586fa13bbe84befa12dbe84a6fa11fbe8466fa111fe07b02d80eff81ec0d603bfe07d03d80eef2171bc8586f2141,0x91a08eb08bc088d085e082f080007d107a207730744071506e606b706880659062a05fb05cc059d056e053f051004e104b204830454042503f603c703980369033a030b02dc02c602b0029a0284026e02580242022c0216020001ea01d401be01a80192017c01660150013a0124010e00f800e200cc009e00700042002c00160000) else (if page < 5 then (0x10107e83d41bbfa0fb07a8377f41f60db05dfe83ec1d60bbf7073835c16ffa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bfa0ed0758337c41da0eb056fe83c41da0ebf10748324153e20e907382a7c41d20e7064ef836c19e09ffd06e833413bfa0dd06a8277741aa0cd04efe83741aa0cdfd06e836c13bb20d50648267641ae0c904cf88344192091f10688334123e20d10668327c41a20cf048f8834419e0c9f1068833c19ba20cf0668327b81a00cf065031811c04eee06f034019e0c6047013b3c19a0cb045f3835c1920c7cf064831c10fce0cf064831f341920c5042fd02f81780bb05902a8135f60bb04d80efec1760ab01ddd82ac13603bf605f02e016e0b2053025bdc16e09701bfb82dc14e037b7053825c06f720b704b80dfc41620a9048f882c415a091f105882bc123620ad0558237ac1760af055dd82bc15608beb05d82b4157760af05682aec41520a5044d882a414e0a5e705b829c10fce0b7057829edc15e0a7043f382dc1520a7b7054829c10f6e0af054829e8413e09d048ef828413e08f,0xc5d0c2d0bfe0bcf0ba00b710b420b130ae40ab50a860a570a2809f909ca099b096c093d090e08df08b008810852082307f407c5079607670738070906da0684062e05ff05d005a10572054304ed04be048f0460040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xc0057027808002e00f6002b013c040016007b8018009c03001000399c0c004e013808001ccc060027009804000e64030013804802000730015c09c02000b8039800ac04e010005801cc0054027008002800e60027813804000f0073f818009803f0100031f00c004c01e0080018f006002600e004000c70030013006002000630015809802000b00318009e04c010003c018fe06001f8080013f806001e0080013f006001c0080013e00600180080013fe06002400fc0400087e030012007c0200043e018009003c0100021e00c004801c0080010c004f024008001e00860027012004000e0043001300900200060021fa07dfb03dfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033ef817f740bbb605bd902cea8157440a39a04daf017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a005,0xa880a3f09f609ad0964091b08d20889084007f707ae0765071c06d3068a064105f805bc05800544050804bf0476042d03e4039b0352030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x1d00a8016a806402bd00c8056e013f006802ee00f003d4012005d0048016c00bc00bd00e5bb08d5ffc0fc06001f80f8040fe07c03000fc0780207f03000fc0730207c03000f00730207f03c018007e0380103f01e00c003e01c0081f00f006001e00e0040fe07003000fc0600207e038018007c0300103e01c00c003c0180081e00e006001c00c0040fe06703000fc04e0207c03381800780270103c019c0c00380138081c00ce060018009c040fe06603000fc04c0207c03301800780260103c01980c00380130081c00cc0600180098040fe06403000fc0480207c03201800780240103c01900c00380120081c00c80600180090040fe06002b80fc0400177c030015c07802000bbc01800ae038010005dc00c0057018008002efe06002b00fc04001678030015807002000b3801800ac03001000599c0c0056013808002cc806002b00900400166002b815804001700b3f81800a803f0100051f00c005401e0080028f006002a00e004001470030015006002000a3201800a80240100051800ae054010005c028c005602a008002c0147f03000fc040011fc03000f0040011f803000e0040011f003000c0040011e60300098040011ff030013c07e020007bf018009e03e010003df00c004f01e008001ef006002780e004000f70030013c060020007b3018009e026010003d900c004f012008001e,0xfb50f960f750f560f440f260f070ee80eca0eb90ea90e910e790e300de70dab0d6f0d260cdd0c940c4b0c020bb90b700b270ade0a950a4c0a0309ba0971092808df0896084d080407bb0772072906e00697064e060505bc0573052a04e10498044f040603bd0374032b02ef02b30277023b01ff01b6016d012400db009200490000) else (if page < 8 then (0x37c1ae0c7f706c835f741aa0c5dd06c8357f417a0bbbd05d8276f41760adb905b8266e416e0a9f405e02e01640a404a7a8257d414b4a095b9052d6829410b520a5042d682a414baa095042ea827412b3a095042ea826412b3a09904ad5823c1178e08f043c6822410b0e085f207502af903a8197e81e40ebec0e7d40e7ac09602bde06b015fb03781af4819c08fa40ca025d6067d6065ce065f605f02ddd02d806ef81640af5408a015ba05500ad902a8056d815eb8157c80e406fc80dc033c80dc053d402bd404b280572809400b9405a025b404a005ca029012d2025002da029012d60239c0472808ea805400b5403a015,0x78e076c074a0728070606e406c206a0067e065c061305fe05e905d405bf059d057b05590537051504f304d104af048d046b04490434041303f203d103bd03a90388036703460325030402f002dc02c802a70286026502440223020201ee01da01b90199017901650151013e011d00fc00dc00bb009b007b00680055004200210000) else (0x1c80d406603201680ac054011004aba07202d01580a8012b7808802400a0030012f207401e00e006402400a4bc0e803c01c00c80480149681d007803801900900296103a00f00700320120052fe07401e00e006402400a6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0c002070237683800c1b68d620d602b6b0343833809dcb0e2e0e603372c38183900c9c58dda0e403270236c83680b5b60d5e0d402a6b03438330099d58e5a0ea03574038b83a80d55501140840050012aa022810c00a00368832e8320091dac1f0078e202eb8803ae202db88036ed60fe03f76b07e01f3581a27571a1f44197f4319771b17ef1a17e6fd174efc1746d315feaa02181080060027702ec1600af053023a7407a01f00f007602a00d7702f81600af053023a3c04f01f008003e01a00b4780b205701f008003e01ab082000f207602c0080032016bc03e01d808003e01d00b00500197003c81c40dc06803081400616004001840bc05c0280082e011007802400b720b702000a00312e03700f806002f015009a000fe07a03b01840bc05802800f80416003c81c40c205e02c01400417e04001fc0f407602f00fb7817c0a004f826812dfa0f506af5839f6c19609bdf06e836fdc1be0d7,0xe410dd20d880d3e0ce70c900c390be20b8b0b590b270af50ac30a910a5f0a2d09fb09c9099709650933090108cf089d085e081f07ed07c807b2079c07860770074b0726070e06f606de06c606ae0696067e0666064e060f05c6056f052604cf0478041403a5034102ea02b10275021e01a1013d00e6009d007b0066004400220000))) else (if page < 11 then (if page < 10 then (0x3601700a004c82501117c0a004f826812c08ede05f028013e09a0477602f015a0aa0520233c01da0ea0720330159720b703c01000310007e83e81d80dcaa801f008803c0097e04001fc0f406102b80f806f7e04001fc0ec06102d80f8077d00e077804001e40e807103380de5c03e01b80c005e02a008801ef008003c81c40ce05801bca00e406a03200dc06002d014804801400800247807c037010007c034011003f2035019006e029013804801400496013407803001680a8049b00b8050026412c094aa802f00f803c009c4059f8833c17c0af055029813f2e01f00dc06002f01500a401dd58e060e403c81a80d20298003c41dc0ec06802a7a01bb40d4066032702358cb80dc03e01b80c005e02a014d8010006102c013c09202000ff703a01ce0d706782dc14ddc0be05802bc15408eee05f02bc1540a60477003781800be04f827013409804b0083901680a8037011006402e00a0024b807c03701800bc05400e003d540050018009fc0e006f83681ac0ce8e01840aa03b00f8077701780a004e826811955010a00a0037f03e81e409e04d01d80dff41aa0bc05c02c8148099b802000e206e03401340617004001c40d006502680c00237c04001f40e806c02e00f3ab1c0c0d40660324b80dc03e01800bc047e80d803e01d80c005a02a012006afc08003f81cc0dc03e9601c40ca03b01780b7ab1c0c1c807903881a80d39a0c90520264118085eac70307201c40da066016eec357f803901a80d20660320120050022fe07903901c40dc06803201780a805001f00ec0600220094001fc0f407603700f807803b015006a9406a02d013809804bbc02000fa07902f815c06f0007f03d01d80bc03e010007c034016e0068030016009e04e024411c08c0107883b01ce0d006782c0153b80cd05e0274134085ea06d033019608a,0x14e6149d1454140b13c21379133d130012c1125d11f911e1118a112610cf10370fd30f640f0d0ec40e850e6f0e190db50d5c0d120cd30cbb0c570bf30b9d0b540b0b0a8e0a1f09bb0989094008f608ad087b082607d00779071506be067f063505c6057c053204d904900437041f03b002f30276022c01d5015800db0085003c0000) else (0x2fc08003f81e80ec06e01f5700f805d02d015009801c9701b807c030017809801d0802400a00300090030012c008003081780b005001058010006102f01700b0020b002000c205c02c01400412803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900117804001e40e806802c00e220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e0160075c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e8800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c01e008003a01a00a00323805c01e008003a0140064400a00300100044018008dc06282f013a09a042e282f014009d04d0216000fd07a03ac1760ad8003f41e80dc06682b6dc14009d04c8258111700a004e826412c088e806c03341920c60446e02f014009d04d02537017809d04d0250119ec0de06c035c18c0968c016004001900b0023801800a104e0260121b80bc050027412808cbc05002741340940464041fc0f807803801810107f03f01f00e00607402e01520a60520223b01b80d00668310119940aa04d023811808bfa07703b01d60ca0557803001620ac0540243001620ae05602a0121d00d00648318188088a3019809c048023801a5006801800a404c008bc02000f20760340163801ba0da06a0330139bc0be04f826812c08ed0058024411c08c0447702f81600af055029ba01b00d00648310111b00b804c82581280888003c41dc0ec06802c2000f107703a01a00b0,0x13ee1397134012e91292123b11e4118d113610df108810310fda0f830f2c0ed50e7e0e270dd00d790d220ccb0c740c1d0bc60b6f0b180ac10a6a0a1309bc0973092a08e00896084d080407bb0772072906e00696064d060405bb0571052704de0495044c040303ba0371032802de0294024a020101b8016f012600dd0094004a0000)) else (if page < 12 then (0x63405700bb811abc23006102d00dc04001900471025011802c00c005202000c80227406b02d80f807803b005f102fc11e04001fc0ae02000fc001fa0f406d82ec13b1802c015406e02000f8067811abc0b405602a70236183540b4056fd07d03e01e80f107003701800bbe046af06b81680a9fc0fd07d03e01e80e006e03001791802c00dc04001d00c805bf81f00f707303663803c01000740340190065f810007f03b017809e037017cb80fe06b01f00c005e02a0074a00e206701b80c005202497013c07c03001780a804d280340194070030014809a5007103280e00600290134a006e03001680a404c008bc01fc0f207102480dc0332c01e00c005a02a00880165004901c00c005202601247007802000e8068022005bc02000f207603a01240712d022009002800c0040016f204a015006801c00c005de40e806c0340194088024bc81d80bc05802b811802d7f03b01780b0057023005afc07f03b01c40c204f01f47004a02000e803c0170007883b81d00d0056c001e20ee06482a4123ec0f1073833c1920a6bc02000f207303400e23802d0100074034005be01fc0fa07103280ef9c1920b705482901112a03500b805802b0055d007002400c0010fd06a828013a09aea05702b015608ae405602a014a084da04f027013608ae2033c09f0007903b01d00c205e02c01400700208f017807c037010007c0340198f01fc09e03e010007c034011b002000e206102f013404001db002000c205e02781240400198c012407002000c80580297804001e40ec07103280e23006102b80dc04001900a4b80dc03e01800bc04c00b8e017007802000e80500179e0c9053025811c088043c700fa061010007402800c8c016007001900b00500116e03f01bc0d406602700badc07003781a80cc04e0175e010007903b01d00b0038,0x14d714b2143f13ce1377131312c91272123311f41184114510d5107e10420feb0f870f230ecc0e750e1e0dc70d700d190cc20c6b0c140bbd0b660b0f0ab80a610a0a09b30969091f08d5088c084207f807ae0765071b06dc06a00664062805ec05c9054c04e80484042003bc0365030e02b70260020901b3015c010500ae00570000) else (0x9701c40dc03e01b80bc054029c680ae05400dc04f8d8ba20ae05400dc04f8d015c0ac01d80afab1c0c3880f807801fc0fbd007803801900c005a02a0120050019ac41c0060aa802900880280137004001c40dc06702480c0023abc1c007f02f815009f0006102a814009203c01000740197004001fc0e206c02780c00239a0c9056826410bc08d5e07f030817c0a9d58e0607f03881bc0c95500320110050027a01bb40fa06d03300b7601920b804c825810bbc0bb05b827c134099047554088014009a030010006402200eed46af03e81c40da066b802000fe0710358134060011aa804d008803400d6004001fc0c20570280080033cf8ddb760ad050027412808bbb056828013e09d042d54088014009a02f014808002355009e01100780123806102680f004001d00a0033b51abc0d40660327101dc0cf05802bc15409fd506682ec14009f04ed54017804401e004d5e0e003001680ac054bb050027412808c045e682ec14009f04e8253c41d60dc06783341192e02780f807603001780b404d1002800c00400110070017811abc027c08d5e07388014009e0300148080022007ed4703b002000c205e02a808002bac40b405602a6b103f81840be05488013c0600200088030011c08d5e07903081680b31e030816c07c03b010007c01d1e02f00f807602000f807402dc408882000fe07602f008003e00e8f01fc0c203e010007c03400e9401c40ca03801800a4011c408f01fc0b602000f806758835c0b4054c6e0c002065f064012344833809da2419804cbf00ac0165f805400a36d83680b5970180040,0x123811d411951149110a10b1103510100fd10f6d0f210eb10e4d0e110dc50d790d3a0cee0ca50c4f0bdc0b900b2c0aed0a890a710a2809df0979093a08d60897084007f707b8076c072306da0691062d05d605b1058c0528051004b90487044803f103a5034102dd026c020801b1015a0128010300de00b90094006f004a00250000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xe820f006001c00819781800900200042e9027812001e0085d204c0240030010ba409c04c0070031fa0d504e8268123c0c047b00bc03e01d80c005a02000f807402c00ce201d8070030017809804001f00b003a800f006002000e806802801100700327412c03d00f807603001680900177809402dc10007903280dc06002996047006002d015008003a01a008f2035019006e02f01380480140048003881940a004d01c00c0052026d003c01c00c005a02a01480980197e04001fc0ec06d03580f80770007d03a016c07c03b0150076fc08003f81d80dc06b01f00eefc08003f81f40ce03b01b80be5c03e01d80c005e026008802efc07f03c81c40dc05e01f00de000fe07a02b80dc04001f00d5fc10007903b018406e01f00cc780bc03e01d808003e01d0074b80e206b01f00ec06002f00772035019805a025009002800d1c030816c07602000e80523c05e01d808003e0160075f010007f03e81d009a03bbc02000fa07903380dc0532801c00c005202600880165803b01800b4048011005cb00e206b01d80c005a024f107703b01d00c90578246f008003f81e40e806801bee03301780ac05002741280900426e02800f806002f013008002200e00446007002000c8058022005e046af0e205f810007f03701780a803ee202000fe06e02f00c005e02a00f803ba01bb40fe06f03200bfa01bb438808003f81c40c805e01680a63803b016808003a019005cb0076030016809003a00bbf02000fe071033817807c037fd07a03ac1b80cd05deb107801c25011c01e00e0060029013008003a01a002f10250118030812406002901000677017809d04d02501232e03881ac07c03b01800bc04dac40d40660324b80e206e01f00dc05e0290075540148064014009eae6b1d62023d62013b002000e206102e016c09e0208003081780ae05001b8080032014aa811002800c005e02000e8044011c403f81f4041e20cd05d82b4154091cbc1c4060027008001c,0x1668162915ea15ab156c152d14f114d9145013d2135612e5127412031194112410b510510fee0f8a0f260ec20e5e0dfb0d970d330ccf0c6d0c160bbf0b680b110aba0a630a0c09b6095f08ef0873081c079c071e06d2065205fb05a4054004f704d2044703d6038d032902f702930254023c0224020c01a8013800c50095004c0000) else (if page < 15 then (0x76a35781fc0e206f0326af07f01c40de064017eaf07f01c40de064027f5638183981c8066032702357955038806101800bc05201f00cf5638185f810007f03b01900bc03b017de02300b704001e40b00370100064011d58e0617807201fc0f207103501900b10007103701b00a003c01800b404800cb704001fc0d603c01d80dc06002f00d4901e00c005a02a012008002200e0067203501980c805401100700300150025e02300b704001e40d005801b8080033c08d5e5540e204a40c202f00f807758955038817f03f818405a01f00ef02357955038812f03080bc03e01daa805002780ec06001d00c8044013da8d5e17004001fc0e204d0148047811abc23006102d00dc052019008d5409400e0060029013009002200ae046af08c01840b403700e806402dc40bc046010007903080800320088003c81d80e806801800a404c024e0060029013008003a0110070017700f807603001780b404800e0064b023803001680a804001d00d00338812c08e00c005a02000e80178808003f81c40d602f01680938808003f81e80ce03001780b6aa044009e04901800b4040011aa8110028013c05a0290100046aa04600b003701000640140089701c40ce03e01b80c005e02ae201d805e029010007c02c011bb03f81e40e203b01b80bc0537f01800b405402000e80680197901800b405402000e80680192f01800b405402000e80680192f02c00c005202601000640113a03f81ac07c03b016806b5887102fe06102a0074033fa0ee075833c1760ad045ca006e03001480900320079601b006002d01200740230007d03d019406002d0154b80fe06701b80c005e02a9401a006e03001780a40492802480dc06002f01480923803b0100074028011005c7009a03b010007403200bbc02000fe07903a016006f1002800b40400110070022f007903a01c40c204901c4780c204f01f007c02c0118c016006e02000f8064029d00d805482981320960446002d015008003a01a002eaf07001fc0be05400fdd828013e09d04602165007903280c0052026bc01fc0f2068030815e5803001680a803a005b7054828013a099043f3f07f03f00fc07c,0x1893184717fb17af176316e3166315e5156514e8146b13ef137312f51282120f119c112910b610430fd00f5d0eec0e7c0e0e0d9f0d2e0cca0c660c020b9c0b360ad00a6c0a0809a5094108dd0879081507be0765070f06b80661060b05b4055d050604af0458040103aa035302fc02a5024f01fb01af0166011c00d20088003f0000) else (0x8003881b80d005001c00c005202601247009a03b0100074034019e060f00387e83b01aa0d00668324119fa0f107703a01a00b0d6216007c02000c205e02d0140041c0c0e406a03301922005002680c005a020008803b8803f00fc780bc037017808003e0190077f03e01ee0e906b71017e0afba055408f02ec13a09b01f008002c01100255408880f807803701780b40540110057101bc09f04d025811dda8d5e55409701c80c804f01f00ec06002f0025d208e027813809003081540760108c01600aa038010006402d6004001840bc0550280082e008003881940a0030012f1017e09fd620f803081680b20549600f005e02d015004400b10038818406001d0088030011740120010ba009800c5d004f007ae8027003955418009c0200072aa830013c04000f5d02d3808aec13e09b0430212e80270130021008c001f40f406501d80c005e02daa81c409780c005a01d00c80465c07f03580ec06e03001780a6e008003881b80ca0500184001e40ec07103701940a00380186b1039ee02f013e09d04c82322004f02680c004001d008803bf41d80db068033c19a08c8c01e40c202000c80580117004001e40e206e02800c005310030813406002d010004401d1e02f00f804001f009c001840bc04901c0064028011b002000c205c02c013c0411e030813c07c02000f806801d9a0bb050027c13a085eac7030b8039010007903881b809a030008c400a003000e804401c008dc03e01e00dc05e02d01500a4019dac2000fa07602ec0f2075f007003001680a804001900b004400b1803c815406e02000f80675881fc0de064017cf824411e065b704001e40ca03c01b80c806002900a4b807c03b01800bc05a02600755402780bc01e0049401bc0ce03801800a40492c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03b,0x150c148f1438141313bd1374130112c2125e123b11d7119b117810eb106b10210f870f140ebd0e660e0f0dec0da00d490ce50cc00c9b0c760c510c120bd30bae0b720b330ad00a6a0a0609af093f092708de087a082407cd0769070506bb06580601059d055404c70470040103a8032d02d60297026801eb0187014800f1009a0000))) else (if page < 17 then (0xeac7032aa04b80dc06401f00ec06002f0070013ab1c0caa812e038819007c03b01800bc01c0049701fc09e03e01800bc05400e9401e409203001480900230007903b01840bc050010006402ddac3880fe07e00838803f017e3409602b815803b018009003a011c681c409703c415c06e01f00c001d74005a025009002800d7804001e40ec06d03280e2f012804001e40ce03701800a7880f105682a7c41700a905302901117004001c40d806803080c00234007c03701780a8052020008803801155038812c09400b4052026008dd004f0260120021ed617c07e03e00fe05c01ddf810007f03c817809e037017df80fe079038817809e03e01bee02ec16e0a90500274132084fb06f83581a9b00b8050026412808d0455d004c00dc0440170050013880ee05802bc11c084afc03700c805c014004ba009c04c0184043e20cd054828013e091af04f823c1099e09f04782132415208a044e682b411a086afc5550096782bc11e084af048823c109140860427e83e81d80dc05802b41196004001840bc0580280076000c205e02d814007602000e80525c06702780f806002f014803be81dc0ec075833c19a0aae806ed03881a80d2029e204780c205b00f80678808003c81a00b00290100064028008bf45d105602a004b5502f207402c00f0070032010006402800d0054001f40e806102d80f807602000f805b5783800d406603201825c06e01f00bc054026008ed82f014009d04a0233b51abc0e4071036819805b4006e02d014804401c00c003f02357955023c11c03080f807601f00e80478019c0c004f01fc0be040bf01fc0f4079030817807c037bf02000fe07a03c813c07c037bc01f40f2076030816006f74813c09c04c01840430006102c01540a003c01000740191c030816c07602000e80338808003c81a00c203001480900320118003881b00d005001e00c005a02400655507e03000f8040,0x15c4152a1490142c13d51365132613031290121d11d1117a111610e6109d10390fbd0f570f180ebf0e5b0df70d940d650d0f0cb60c6c0c200be10b980b690b3a0b0b0adc0ab70a880a590a3709e1098a091a08b60860081407ca074c070d067305f605aa0553050a04b1044f03c2036c030802a4024d02010191013a00bc003f0000) else (if page < 18 then (0x17e0aa80dc06682f013a09a04a00940150006102f01540a0038010006402d0007f03d01c40dc06c02f014007c030fd06682f013a09a04c8233b81d00e706b831816e0af8003c41dc0e706482c0123780b003e01c008003e01a00c805802974023009c04c00e004001600476a3a09abfa01bb4c6817005d82000e206e028013406002ee046af2aa04780c205401b80bc04001f002702357955038811803080c005a02900e80677014007c03b01780b404001d008803a000f2076038819407803801800b405555038816102800c005e02000f80478812e08f01dc06002f010007c023fc0fd07d03e01e80e0066830013b0007903a01c40dc05802800a4023c08d5e5540e205fc0c202f00f8076000f207603a016004001900b00536013407c03b01780b404c0110074001e40e206502800f006002d0155f810007f03c81780b603b01bd540b0817807c03b00f80740236003c81c40c205b02c014004110038818406001d008803000f55025806c01d80c005a00c0037f035813c09a03b0168090019c40bf047810007f02d808003fc40bf04b810007f03380c005f0006102d814007801f00e80338811d03400c005202000c8022fe08003c81d80e2030014809b8808003f813c05e02000f806a3e03001680a804001d00d0033a80c005a02a010007403400cbc02000f207603a01840331c030815407802000e806b781760b7050027c11c084de06782ec16e0a004f82122006102680c003a0110074b006002d01500740360159701fc09e03701780a40231e03f818407601f00e805a3005f02b80dc04001900a7100ec02f014807c0320118003c81d80ca030014809b880fa05e02bc13e08be2047803e019008802f5783800f205a02c80675783f80c205f02a013ff419a0ad0550290119fa0f105682a812208c94012406e02f01680a7f41e20ad0550290123c407b02e015209f043c700c205b01d8074033c409701c40d602f014de00fa079030815c06fc409701c40ce02f016f101ec0af054825b880fd06d82a813f5541e00c003801035783800e6060,0x178917091699161c15c615701519149d14371412137812eb125e11e2116510f2108110110fa10f2e0ebe0e4f0ddf0d7b0d150cb10c4d0be70b850b210abd0a5a09f60992092e08ca0868081107ba0764070e06b70660060905b2055b050404ae0464041a03ce0382033902f002a6025d021301c9017f013500eb00ae007100320000) else (0x75703977839019e0afdf06a033c13fb40d606a7503981c9c409d01b40d603e00d55409601b0076030016804400bc408e81e40ca014002ca006e0300148098022005a003c018008003a01a00b804400bc40b8058027408003881ac0c205b02800f8060020e200cfb41cff8811f04001e40d00610100067811abcaa81c40b0818405201d00ce7030013c09c0308138043780b7052828013a099042f1027407f02d80a803bc403c81840aa02400f80663c06102b80f806e01f00e806a000fe06102b814006e02000c80538808003f816c05402000fe5e0e205001800a801800a35887100f607002deb10e201ec0e00660326362e887101e202e0165fa2e884b01580a802680f006002a8800c0040017008803000fc407882bc1537804001e40ec05802a80e35884600b404901b8080032011b802000fe071032814005e011aa8110038813406002000c804401dc401ee340e200b8058028e202bc15a0a9dc05e02ec15a09d04a022f811abc2c008003f81840a004d0100066000fe07a03b018407c02000f806802d55023e05002680f806e03001780a804001100771015a0a9048eb10e203f81f80f807871013a099048ed0364192099e806ed0e204b80f2077037019006002fe204b80dc03001780b404d740aa81c408c016007002f010006402c00fba01c40308084033bc0cf05f02dc13e09a0450213880c005701e008002e0085d006a033c17c0a0042007803974017c0a004b023807601d00df6b07e03e00fe07a027813407c03c01bdd004f026006e017a003e01800bc054026010004401c00c9401c40ca03801480980237e04001fc0ec07103580f80770007e83b01cc0cd05d82775785e01c008003c81c40d406403001680ac037bc02000fe07902a80dc0339783880c004f0270120021e203f818009e01ff6a07803000e0040cbc0c004f0260120021,0x152f151714e814b914971475142b13c5137b132412b5121011fa11e2117e110b10b5105f10150fbe0f5a0eea0e930e3a0dfb0daf0d630cf00c990c690c120bac0b480ad50abf0a800a5009fa097a08fd0863083307e707b70788070806b1062405e50582052b04c5045f03df03a0032402cd026902120178012100c8008b004c0000)))) else (if page < 22 then (if page < 20 then (0x70235781f40c205d02b7101dc0de068033c18c08ee202bc152091dc06682f017609d04a022e000fd07d035417809db002000c205c02c014003fa1c2c00f806602000c205e028008003bbc0cc05f02ec1600ac050027c13809104270236183800be04f00fd54094046006e03001480980400190056b10b003e010006102f013404001180030817809a03000e804401dac42fc17807f03c01c008003c819007c037ba003b016809403a01b00371025c11e03d80c005e02000f803b5881e40e206a034eb12e815578812e01800bc04600ebf45d10e203c4058028d621c40bc81c40c202f0168078021da8d5e5d02aac400c204901800a40400110067102f205801800a4040019008ca00d003701800a4022007aa811e01f00ec04001f00b0044016004bf02000fe07303080f803f7004001c40d006503081340615f838811e01780ac04001f0070012aa05e40dc06801f00c005e0290130012f008003c81d80c205501c5540e204400e2061010007402200e0036b10e205f02f007d03c81840a9ac4ba45550480043c41ce0e405f02dc15e0aa048dd00e202400c2021d620fe03881bc0c91c030816c07602d00e8047a01bb42f008003c81d80d406102480e2fc07101e2065012dd204f0270120061010ef035017c0bb050027c11c084e2030013e099048f101d80e405802b4153c407882bc15bc404f8274133800be05b828013e099ee07203781a80d0067832411c04efd076839815bc80cf05f02bc1540a604272033c17c0af055029813f74038809d00f00435819a0bb0500274119c405782b4123c404f8274123dc0d4067833419209f047013b880cd057828013e09dee06a033c19a0c9057827c09dabc0e406a033019004400a0030012000f107703901a00cd05802a7c41de0e4057ea033c17c0a004f826811da80cf05f028013e09d04275039016e0a9053f883bc1c80cf,0x156b151f14c81498144213f813a113211297124b11cb115810f51068100f0f9e0f5f0f3a0ef00ea40e310dff0d9b0d370ce00c600c090ba50b320ab20a5b09db0975093608d30894085507fe077e073f06f306900653060905d905a9056004f004c1046b041503d6038d035d032d02ca0280021d01aa0146011700c1006b002f0000) else (if page < 21 then (0x1c08d5e118030817c06e01f00cf603001680a804001f00e8016fc08003f81e40e206101b80bc03fc4030808403f5543880c002000700300120086b10e205f82f007f03c81c00c205e01f00a6000fa07403881b00d005c02800f006174038809100e006357871027407f02b015004601de203f81f80f806001e0080020bf00a804c0240013da8aaa0c00207100ec05801c00bc04001900a001f3815c0900478216800c0052026010006402a0110074001e20ee07603401800ae0560243c41d40e405b82c01520a4d5e5d02aa83800c19783880c005601000560280086340e2024405c02cbf81e80c205e02d812803a01ae205f827408003f81d80d603e00d7102fc07f03c81b80c204fd621c40bc02000f207003401600717804001fc0f206501b80a6000fe07603701840bc05802800f803bda8d5e5d009701bc0cc06401f00dc05e0290088012fc046015009c04c0240070016bc01e40ec071030816005374013809802780e006002000b0044018008d5e5d02bf15540d40660327102fc07f03e81e40bc03ee200b40260118f819407803801800b4054013d5e1c404001fc0c803801800bc054013e205e01fa0e406e0334100079038819ff41e80e606683241760a904ec001e40ec07403881b80d005001c00c25007903380dc0600290127023769740388021008eaf2e8071023007901c008003c01c009c640ba05501e00e00492c03600ec06002f01680335783f81f807c037819005f7e015008003c812406002000cff03801be0d50675d00e204b823c030017809804001f00880138817809402000f2071014805ef008003c81a00c205501c71010007f038817805e02d00f8046f008003c81cc0b0038aa81c409704a005e029008803f811abc1c005f02a007ec008003081780b004f01000471a071015809101580a2000fe07603881b80d805e02800f80617e0388178094024010007903880a40332801b80bc05202400c8047811abc38811c03081700ac02000e80338807f03c81ac0c205e01800b404800ce204b005e02d0120074023550047d00dda07f03881bc0d2029e061c40bc02000f207203881a8052027,0x185d17f71796172516f5168f16021585154614e0147c143d140b139a135e12ef127e122811e91183114410e0106f10180fa50f4e0ed10e2a0dc40d6d0ce00c870c300c000b9c0b1c0a9e0a3b09be0967091b089b085107fa07a1073b06ff0672060e05b7054604fc0496044a03e6039a031d029d024601c6014800f100d900800000) else (0x1c406a033c13e09a04c8212fc07f03d01e40e205e01f00dee8155400b55022006102480c005e0200088032fc1780b003f81fa0c005e02000fe079030815c07c03801b80831b07101e202e01600a2fc07101e202c0145d02aa802f880f106782bc13a0918f813c09a02a00e806801c00bd1065d0e204a01e20cd0568244070030014809bf41d80d0066831013a091da06a032416e09904a02235887102f00e003c81d80b4056ed617807f03e010007403400dfb599742f010007f03e01e20ec072034019008003a0138070037d5e17e07002000fe07903201800bc04f01f00df5783f80de06402780bee815540e7c409d04b00d603e01800b404801ad6217809603e010007903881900c205a02a00ec07003701800b75884701c005602a00ec03a019bf45d10e204b82580f0064830012207103580f806002fbf01c409704b019209103881ac07c030017eb10bc04b010007903b01c40c805801d80e006e030016de01000790388154092038ed46af0b804d810007203881a00a004d01f00e006e032018005ae9071013c09100f0070031b0c1fc0e002f813c03f1e02f013c07c02f010007c035abcba011e070035013c09802a013c07c0370178083b01800b404802000e8064017b80cd056828013a094e806a83401920c60445d00e2030012202200b8028009dac38813607f03e007c02600b57e01b807c02e00a0024700c205b01d808003a005c005c02b81580a90530290120088e2039c1ae0be05c029810fc4066832415a0a904e822bb01760b0056824410dc083880e00600278122021e2038018009e04881e00430007e83981760ad052f100fe07d03c81b00d0038cbc0c004e02600c2021d625d22aa8270130061010dd004f02700c2021ba009e04e0260043fa0f1077039c19a0c90586340e203c405c02ce205f00fa07903080a403b9783880c002000b80580109c02200f004802000f00500180099783880c0030808403b7e02580a905280ec05e011005d540e204b823806e02780c005e02000e80473c19a0c905d82b415209f044f1023802000f807402800ccbc1c406001000380180086b10bc02000f207103401840b4037014e340e200b004e007ba055408c0270130038010005802200a,0x19591902189e18791806173a16ee16af168a164015dc154214ec1496143013ca12fc1262121611f1118010b2104c0f980f0b0e570e000d320cd90c8d0c290b820b210ad80a8f0a2909c30977092008b00859080207b90760070906bf0668061c05c30584054504ef04b0045904000391034502df025201ef0198013f00bf00800000))) else (if page < 24 then (if page < 23 then (0x15541800900200043341920a004e8266380610268074034011ed46af0bf02000fe06402a013c07c03baa81100280134060029010004401db00b704c8250110087bc02000f20760308124053c0cd0e17e06702000fe066032017809e03e01df101fa0fa07c03c41c00cd060027413408cd506682f013a09a04676b0e203c40f0020d121c40bf033810007f03c81c00cc06401f55409604a02200f105f02bc07803b01c00dc06002d01480800232806783241800be05d82dc15e0ac04c8240070030014804400b6004001e40c20550268080023dace046af0e205f82f81780b003c41c00c005e02000f205401f00e0041da8d5e5d00880380092030016808003e011ed46af2e8071023c118070008003e019008d5409604a019e0c906002f81760b705782b013209001d80e006e03001680a40232c077035419a0be05d82dc15e09f04e80f006002d01276b0e205f81f00f1070035419e0c0057827c13a08001f00839f87102f011807883b81c00d506783341920c0057827c13a0800308080032011cba0f1068833c098048d406782f817609f04e8258109c407a029013a099d6217809402dc10007903500dc060029fc07c03901780b805902b413a09a042f0235787102f012e08f02000f206101c00c005e02000f804401dda8d5e5d00e204b825803001780b4023ac0d0e17809703f81f00ce05b82000da03e01d80e006e03001780b4023fa0f807883981c80e006e03001760b0056eaf2e807102f012e09403f81f008003400c005e029008eaf0bc03f81f008003c81d00d406402c00e006fabc38817e0be05e02500fe07e03e01c00c004000f80600290100047880fe07e83e01e20e807203801a80cf06683141800a904ed5408f0178076037010007c022004e203f41f60ee07403901a80cf054fe83b81d80e807203501a00cf066831016e0a904e824009dc407e83ec1dc0e8072035019e0a6c681c409604041fc0f807883801aa0c005e02b815203000e74039c1aa0d00678324111da8d5e16008e04601e00e004000ec06e02000e8064023dace046af0bf05e02c00fe07e83801800bc04001e40a803e01d80e006e020d625d22aa8260031c406f033c15e09f04d02663c07f03080ec06e01f00e801fa81920b705682a414c099d5e5540e205f02f00fc03c81a80cc064030815003bd40c905b82a414c0a404cf0235785e023808003c81c40ce06101d80dc04001d96033c17c0af05482380e206501e00c005b8d8ba21c401700b0051abc2fc1780b003f81fa0f006002f010007903801840a803e01d80e006e020ed46af09601c80e206a03300f006002d0064b00e206b01d80c005a00ce061c409b03e00f807001f009802dac438817e0bc058018008003e01e40e006101f00ec070020ea06682f016e0af05682a814f55022007102480c005e02000e8044015c407e83981920b105682ac153da41aa0bc05c02c814809903e01e35819741fa0df04f826409c04c0247e83601aa0cd0648252fc04a015a0a501b80bc022008,0x222121e221a6215c20dc206920201fc91f2f1ea41e5b1e1c1d8f1cc11bf51b911aa91a1c198f188d17db171a161815cc1569152c14ac142f136112e111f9116f10bb10210f460e870e140da30ce50c740bb30b5d0aa909b40975091e08ba086407bd076706c0063505e904f404670410039d02dc027901f90195012200af00660000) else (0x17809401e40e206101800a404c019afc1c408f008003e0190070018009dac3880fd05e02bc15a09d04c8213ab1c0c2e007f03c81c40d80500185540880184092030016807c023cfc3880fe07e03000f0020008f101dc0d4068033c13e09d0424d80ec05701f00dc064029003cd80f205701f00dc06402f003dd02aa8710258030016807402355038811e03f818403e0110027102f007f03c818404001f00cc001e40ec07103701840920308003f81d809e030017809803fc404001fc0c205700e8064023c08d5e1c408f01840a801f007756381955038817903880b4053c408e82000fe061015807c03bc40bc81e40c20300148064023c404001fc0c2057028007c0337e04001fc0f407903880dc05fac438817904001fc0e2050017ff03e81e40ec06b01d80bc05b9407603701800bc05a0290077f030816c07c03b0150074033b80a003e01780b4040011005c700c204d01e00740280119600c005e02d01200740172803c81c406e02f0148092fc07f03c81840b603b01bf101fa0b005682a413e099e202e01520a004e826410be20be05b82bc154091043f101c00c004f027004201cbc01e40ec0740388184053ac0cba0a004e8264098048e205f80fe07903881ac07d1002800bc05a020008802ee8155038809800f80740237401800be05b818404201de061c408f81fc0f207102f5f80fe07a03c818406e01fbf81fc0d604f02680ec05b2c03581340760300168046fc07f03c81b80c203700ff5032416e0a905302901110007902480c005202000cf100fe05b015008003e019e2038010007103000bc03fb00c90548274132096e204001e20cd0568247c41920b805482901239e0c905b82bc132087f106782a414009d048f8833415e0a004c82465803b01680a402200be2035c19e0af04f826a5007903880c0052023c004e0260120061010de00fe079030815406fae0c905b8280132094aa81c401780b4052011f106482a414c091db06682ec13a085,0x16711600158d151a14a7144113db1377131312af124911e3117f111c10b910550fef0f890f250ec10e5d0df90d930d310ccf0c6d0c0b0bb40b5d0b060aaf0a580a0109ab095408fd08a4084d07f6079d074406eb0694063d05e6058f053904e3048c043503ec03a20359031002c7027e023401ea01a00157010d00c40078003c0000)) else (if page < 25 then (0xe406782f81760b705782b413a084e046af0e205f82c011e04001fc0c2050010007eaa04b022007102801340760300168080023c08d1065d0b0046019008003080dc040019008d54096039019e0c905f02ec16e0af054827c0780300168047880ee06783341920af04e8267f41d60be05d82c815409aaa812808801c40a004901c00c005202000f8046e8071013a01e00c7101fa0cd0568277880fd06f033c19a0be04f827412955022007102680c005e02000c804401b7e8ba212c07e83541780b705902a413a09a01e00ec06002fe20580274080030816c0a003e0150083f41b60cc05e02b014009d04a024010955023c05e02780ec06e02000f80131b174425c12c09403c41920b705702b014009101f00f007603701800b6aa071025c0f606682e015a0a9053827c06002f008802b5887102f00fe078038010007f03c81840a0030010007eaa046019e0be05b827c13a09a04a80dc040019008f02357955038808003c81840b805001e00bc03e01de061c40bf05e025c08003f81e40e203e01c00bf8187102fc17809703f810007903880f807002f8003c41a00b005681fc0fa07903b00f8076038afc5540e2014007003000e80640280110070013b515f82200f0060013c0800300168064022009bf04b81760b704001fc0dc03b01b80c005e00eaa81c40bc04b023008003c818406002d00c8047b51abc258128037819007803801800b40537809402dc10007903a01a006e03001480935887102fc07f03c81c00d2064030817807dac4388178078038010007f03c814004001de046af0e201fc0f206102c01580400190045f827408003f81e40b603c01d80dc055740aa811804e026006e0290100028009c08d5e17804001e40e806102d015006fc08d5e5540e2047823006100f806402374038809e04c00b4052022010004400bc0c2e007f03c81c80e206a032014006100079030814009a03c010007403200caa81c409704a022002f014808002200caa808003081540a003c01b8074032011d621c403f81e40e206102c014004001dd621c40bf04b816e08003f81c40c802feac70309701c40c803b01b80c005e00ee046af2aa071023811803080a403a019d625540e201fc0e2064030815003e01dee06f03701a00cf06682ec13e09d027702357871023c06102a013c03e011d5e5d02bf15542300e003c808003355025003701800a40480110050013880fd07203341920ad054823011155038812808c00c005202000c802b58858010007f030814009a02000ceb10b801fc0f20710350140060025d6217103f81e40e206e03080f806fd00e046af0e205f02f007d03c81875885c010007903881b80a0030016f40376955038812e09600bc05a011afc1c40bc81c40a002f010007c023ac42fc07f03d01e40c205401f00df811abcaa81c4097818405201d00cf902b80f806e03201300640280088003c81840aa05001d808003e01d,0x211020a020061f791edf1e1e1dba1d641cca1c8b1c4e1bdd1b5d1a9c1a1e19a1192e1846179216de1637159014f6145c13c4132a129011f8115e10d110460fb90f2c0e9f0e210da10d210ca10c210ba10b240aa40a2409a4092408a4082407a4072706b4064105ce055d04ea047704040391031e02ab023801c5015200df00700000) else (0x1fc0f8070030010005e027810007c03701800bc0540260100044019c406f035019209f04c8238110084d5e5d00e2038009e03e01800bc05202000e806c02200cd606872fc07101fa0f1076035419209f04800f806002f014808003a0110076af07f013c09203e01c00c005e02901300800237e01aa0c905b82a013e090004eb00e203f81fa0f807883901c00cf060027010003e0185d00e2047c1e20af01800b405202000e8046e8071025211e01f00c005a02000f807402200acbc1c407f03e01e20e0060027813809004000f806002fd5e5d00e2047c1fc0f804000f806002f014807c022004e200f806002f014809804001d0088038018008bc03f81f00e006002000e806002480e006fc407e83e01e20e407003501a00cf064831015209fe203c41c80cf05782478817809703f81f00e006002000cc06001800bc053c407e83ec1e20e406782bc13fc409483f81e20e006002a010005e01000740320110045d006002f816e09f04e00840237e03880f406a82f017008501800bc03a019008f101e80bc054825010b07880de06a833c19a0be04f82774485801c00cc04001e40e202000ff101dc0e406f034019e0cd064823809dfa0d505e02e01640a404efe835419a0c904ceb10bf05e02c00fe07e830017808003c818407c03b01c00dc041c407d03d817c0b80578274132084aa81c409704a007c03001780a8052011da06a032416e099042f101fa0d4067827c13a084fd07a03b01b60bb04ec001fa0f4076035417609d94046016e07701b80c005202000c80468013407803001680a8048020008803b5785c01c007f03c81c40d40640300140061ac438817e08f02000fe054010007f341920a904e8217811abc38816008f02000c2050027808003e011fd07703b01c80dc06783341920b70548232aa04b022007102680ec06002d0100046e008003c81c40d80490180046fd1744aa81c409604a01dc0cf06002bc15803801800a402355022007103080c005a02000c804401dda8d5e17004001fc0e206c0308124060011eac7032aa04b025007103300f007603801800b4052024e061c40bf05e02e008003f81e40e407102800f8070030,0x18ad17d5176416b015bb152114bb1407137a12e0122c117810e010550fb00f660ec10e5d0dab0d450cab0c610c5a0bf60b830b050aaf0a7309a5093408b4086b081407cb077406f6067a05ed057a053e04a4041a039a0336027501f5016800b40000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1648 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9565 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x4100000100000001000000000000000100000000400080014081844100021000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9566 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9566 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9566 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9566 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9566 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9566 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9566 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9566 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9566 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9566 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9566 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9566 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9566 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9566 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9566 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9566 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9566 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9566 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9566 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9566 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9566 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9566 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9566 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9566 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9566 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 48, refAt (1600+i.val)<9566 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1648) : refAt i<9566 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9566, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1648) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9566, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1648
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d800d801f6088e007d8222801f60886007d81c3801f600fa03d783e180f5e085a03d7841e80f5e0ce203d7832380f5e009e03d785c880f5e011203d7845c80f5e0e6e03d7804880f5e013203d7862280f5e0aa203d7807180d5207a7001b01e9c111c07a7044301e9c188407a7005b01e9c01fc07a7009101e9c175407a70bed01e9c1d2c07a70b9101e9c01d409710255849e80956088e0255822180956006e02558043809560f2e025585e882b7204a70cb50129c10e404a706810129c1bf404a7001b0129c0a9404a704450129c11a404a704330129c10bc04a707d70129c32ec04a704490129c111c04a704430129c180404a704370129c10ec04a709470129c17fc04a706790129c00dc04a703d10129c113404a702550129c02b404a706330129c244c04a703ff0129c06b404a700e30129c030c04a703550129c203c06b100ad865a802b604ce00ad8222802b607de00ad84a3802b6054a00ad8234802b6086600ad8217802b60fae00ad865d802b609ae00ad814f802b6015a025380f58094e03960253812980f4e045a03d3838880f4e03f603d382f280f4e07a603d782038169a015b0cb50056c28fc015b04690056c10cc015b042f0056c0e1c015b07c30056c10b4015b083d0056c1114015b04430056c02b407af00b101ebc17fc07af003701ebc0a9407af044701ebc19e407af068101ebc006c07af07cd01ebc291407af075f01ebc1eec07af00e301ebc21ec06b1025381338094e088a025381f78094e0892025380f58094e0396025384328094e0e22025381f48094e07c20253812980f5e125203d7825b80f5e10a603d78201817b204ab0449012ac0fdc04ab0a25012ac102404a903d1801b80f46003603d1849e80f46088e03d1806f80f460ed603d1847380f4613660adc812ac32d404ab02a5012ac111c04ab0469012ac251c04ab0679012ac17fc04ab0445012ac0fbc04ab0433012ac10bc04ab07d7012ac1bf404ab0cbb012ac1a0404ab0449012ac099c04ab0201012ac1f3404ab052d012ac32e404ab08b3012ac095407a3063301e8c02a407a30bed03dd409560f9a025581bd80956006e0255851f8095600360255849e80956088a0255822180956070e0255803c80956016202558056809560f860255821680956107a02558522809560f260255862780956050a02558215809560556025581e882af2040303ef0100c0f5c040301eb0100c072c040302550282407f6196a01fd8222807f6087a01fd821c807f608d201fd8219807f6085e01fd83eb807f60dfa01fd865d807f60c0201fd821b807f619a601fd8231807f6089201fd81fb807f60d0201fd8221807f6087601fd8579807f6153201fd8303807f6054201fd81ce807f600e601fd8153807f6006e01fd8138807f60ea201fd866b807f6089a01fd866c807f603fa02018532808060a6e0201814480806003a020180078080608ae020183768080611320201814e8080603f6020183e68080614d602018506808060cb602018040808060712020184278292203f707d700fdc111403f709a500fdc07ec04030201029841bb6088606ed815181bb607a606ed82ed81bb608a206ed80d681bb613ae06ed852e81bb616d606ed822081bb6022a08588298c11140a6301eb0298c1f5c0a6304d70298c11240a6308850298c31cc0a6309790298c24a40a6309770298c08f40a63027702984196e006e065b80398196e085e065b82ed8196e10c2065b80538196e01c6065b85808196e14ba065b827c8196e07a60450829bc32d40a6f0037029bc110c0a6f0073029bc0a840a6f042f029bc24f40a6f0447029bc11140a6f0601029bc10dc0a6f043b029bc33240a6f0cdb029bc0a140a6f0a6b029bc0ffc0a6f02a3029bc02340a6f0885029bc19c40a6f0ae7029bc29740a6f028f029bc038c0dd903ff865a80ffe006e03ff849e80ffe088603ff830080ffe086e03ff821d80ffe0bb603ff848980ffe19be03ff805180ffe01c603ff82a480ffe06b203ff81c0819b203fb0cb500fec180403fb043700fec10f403fb043900fec1a0403fb046900fec10cc03fb06fd00fec111403fb042f00fec1f5c03fb0cbb00fec2bcc03fb0a9900fec334c03fb046300fec00dc03fb060700fec09c403fb043b00fec110c03fb039d00fec01cc03fb0cd700fec113403fb0cd900fec0a8403fb03ff00fec0a2403fb001d00fec003c03fb045700fec07f40a6f0a6b029bc19c40a6f0667029bc275c0a6f04b7029bc2dac0a6f0441029bc0ad40a6f08ab029bc06b410b101fd865a807f604e201fd8150807f6088a01fd8234807f6086601fd8217807f60fae01fd837e807f6197601fd8224807f607ee01fd8340807f6088601fd80fe814de0f9a05378296814de0cb60537815a814de0a6e07af865e81ebe054607af8580822620cb707d7032dc11240cb70447032dc26bc0cb704fb032dc0f8c0cb7022f027c407f6006e01fd83eb807f609ae01fd8224807f6088a01fd8221807f6134a01fd8333807f6096e01fd815a807f603fa065b829b8196e0546065b86398196e1132065b84bb8196e1602065b815b8196e00fe065b80538196e02ee065b83cc8196e01c60cc0829bc32d40a6f0037029bc01cc0a6f05db029bc21840a6f01ad029bc038c0a6f0355029bc216406b104b78224812de088a04b7832d812de19ba04b780df81f0207ff0cb501ffc180407ff043701ffc10f407ff043901ffc11a407ff043301ffc1bf407ff0af301ffc2a6407ff046301ffc00dc07ff060701ffc09c407ff043b01ffc110c07ff039d01ffc01cc07ff0cd701ffc113407ff0cd901ffc0a8407ff042f01ffc332407ff028501ffc29ac07ff0cdb01ffc0ffc096f0457025bc1ebc096f005b025bc027c096f016f025bc2dec096f082f066040ffe0fae03ff822280ffe134a03ff826b80ffe089203ff822180ffe0cce03ff866e80ffe056a03ff80fe80ffe19be03ff815180ffe110a03ff863980ffe096e03ff849480ffe12ee03ff81ff814de04c60536866fc32d419bd) (ReplayFast.packedGroup 4 0x79e196a01e782228079e089201e7821e8079e087201e782348079e086601e783038079e04e201e781108079e155a01e780f88079e03ae01e781e68079e14b201e785798079e085e01e784d68079e0f9a01e782238079e088601e783008079e086e01e785128079e081201e783f18079e116601e7814a8079e045e01e781198079e0d0601e7844b8079e112601e782f68079e08ae01e780f48079e03ce0253814e8094e07f2025381fd8094e0ffa025380418094e0e42025383918094e089a0253815c8141a03fb0cb500fec1f5c03fb060100fec10dc03fb0cd300fec118c03fb044900fec0fdc03fb043d00fec10e403fb046900fec10cc03fb042f00fec1a0403fb044500fec110c03fb043b00fec1bf403fb0cbb00fec07f404a7001b0129c28fc04a7025301ebc181407af039d01ebc0f4c07af000301ebc01f407af03ff01ebc06ac07af012501ebc033407af017901ebc0f5c0a6306470298c275c0a630a5d0298c20f40a630b6b0298c11040a63042d0298c2bdc0a630b890298c29bc0f8503ff822380ffe17da03ff85c8819c207af0cb501ebc111c07af044301ebc180407af043701ebc10ec07af049501ebc06ac07af009101ebc026407af017901ebc154407af00e301ebc0d5407af046701ebc220407af035901ebc1c2407af086901ebc203c07af018903f9401f6196a007d81e9801f60006007d81c5801f6147e))
def a0 : List (Nat × Nat) := [(62,0xba01c407c038018008002780c005a029013808003a011), (86,0x32f07101fc0fd07c03c41c80e006a03241800a904f827009e03e01800b404e011), (243,0x35807101fc0fd07c03c41c00d5067030013e09101800b004001d), (253,0x3880fd07203501920c0055027c13208f), (254,0x1ac03880fe07e83e01e20e4070030013e09c048020007c030), (256,0x1aa0c905b82a413e099), (298,0x1abc3880fe02780f806002f01680a402200c), (488,0x1abcbf01c407f03c409e04901f00c005e02d015008003a011), (489,0xba01c402780c005a0290100074022008), (511,0x5d00e204b006002d0148074022009), (603,0xe203781a80c904f826411c084), (813,0x6af2fc03b01c00bc056823c11808402780f806e03001780a80520200088028010004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x269841c809a60546026982b0809a615da04b080fec111c03fb008700fec00ec03fb0153035740756196a01d5830080756086e01d5821d8075606d201d5821e80756087201d5823480756086601d58217807560f9601d58563807560d0201d5849e8075609ae01d5822480756088e01d5822280756088601d580fe807560bfe01d584c4807560fd201d584a380756043e01d5830280756073a01d581e28075607f601d581fc80756054601d584de80756098601d584bb8075603aa0269813c809a604d2040386398100e0a3a040382028168a07f70cb501fdc0e2c07f7043d01fdc10e407f7046901fdc10cc07f7042f01fdc1f2c07f7060101fdc10dc07f7028901fdc009407f7045701fdc093c07f707f701fdc121c07f702b901fdc0a2c07f7057101fdc02140d9d03f981c580fe60dc203f982b680fe6057203f9804c80fe60fee03f982e780fe604a2044c81e2c0e2c078b044301e2c0e74078b07e901e2c111c078b004d01e2c24f4078b044901e2c1114078b029f01e2c0e1c078b00b101e2c01d4078b007701e2c10a4078b050901e2c1f0c078b042301e2c20e4078b02a301e2c10b4078b009701e2c0324078b028101e2c1a9c078b042701e2c2b64078b04b101e2c0f1407f3098d01fcc28f4107901fd8223807f6009a01fd8221807f6010e01fd801d807f6158a01fd845e807f614fa01fd845d807f6014a01fd8220807f6002601fd825d807f613ae04b880f3c32d403cf060100f3c10dc03cf043b00f3c0da403cf043300f3c10bc03cf07cb00f3c2b1c03cf044300f3c2bcc03cf0a5900f3c01cc03cf00d500f3c019c03cf0aa900f3c0d6403cf016705f240356196a00d5801d80356088600d5803980356073a00d5822380356009a00d5849e803560c0200d5821b80356087600d5836780356117a00d5803280356010a00d580528035606ca00d581b180356088200d5834f803560e1200d584eb81f82006b0cb5001ac1804006b0437001ac10ec006b0369001ac11a4006b0433001ac10bc006b07cb001ac2b1c006b0681001ac111c006b06fd001ac241c006b0ccd001ac00d401ab06cf006ac2a6401ab05ff006ac251c01ab0cd1030240026196a0009830080026086e000986698002608c60009821e8002608720009823480026086600098217800260d020009822380026088a00098221800260876000983eb8002603fa000984d6800260f9a000980f38002603b2000982ff8002603ca0009814d800261762000981aa8002606b20009801c800260c660009833e80026001200d584238115a007301ad001cc05ec00730859001cc24240cd90009865a80026004a0009821c8002608d2000982ff8002606b2000980a9800260c020009821b8002608760009821980026085e0009852e8002605b20009815280026088e0009833c800260886000981cf80026053e0009803c8002617060009822680026001200398437800e60e9e003980bd800e607320cc68004c00940013037b0004c00e4001307870004c21b4001307050004c03540013000902e440f760fae03dd822480f7607ee03dd851280f76081203dd84f880f7607ba0cb680f2c32d403cb043d00f2c10e403cb068100f2c11a403cb043300f2c10bc03cb09ad00f2c1f3403cb037b00f2c111c03cb044300f2c079407f3038b01fcc01cc07f30ac101f2407660fae01d9822480766088a01d980ec80fe6131203f9810f80fe6084a03f9826180fe6041a03f9810d825da07cb0cb501f2c111c07cb044301f2c180407cb043701f2c10ec07cb025301f2c18cc07cb00a101f2c06b407cb00a701f2c27b407cb09d701f2c297407cb0b6b01f2c294c088101e98224807a6088601e9814f807a60cfa01e980ec807a6131201e9810f810a203cb0cb500f2c0a9403cb044300f2c10f403cb043900f2c11a403cb043300f2c10bc03cb09ad00f2c1f3403cb039f00f2c1a0403cb037b00f2c24f403cb044700f2c180403cb043700f2c181403cb0a1300f2c088c03cb094700f2c17fc03cb01e900f2c18cc03cb00a300f2c028403cb00a900f2c1aa403cb074b00f2c0e1403cb056d00f2c137403cb028900f2c115c03cb024f00f2c211c03cb01e501f2c142c07cb028501f2c072407cb08f101f2c153c07cb044d01f2c2aec07cb0101018840e16196a0385822280e1607de0385822180e16073e0385821c80e1608d20385821980e16085e0385830080e16053a038581c280f96173203e5855d80f960b2a044c80f4c110c03d3039f00f4c0dec03d3044700f4c111403d3043700f4c10ec03d3029f00f4c01e403d300b100f4c2e0c03d3044d00f4c165403d3005d00f4c024c03d3011d00f4c1aa403d3074b00f4c12e403d309d700f4c297403d3044100f4c04540b2d01e7865a8079e0fae01e7821e8079e087201e782348079e086601e782248079e088e01e782228079e0c0e01e781108079e04e201e785568079e079a01e780eb8079e03e201e780f3807a6053601e98459807a609fa01e98512807a6045e03d680f3c32d403cf044500f3c112403cf043d00f3c10e403cf046900f3c10cc03cf060700f3c09c403cf022100f3c2ab403cf01f100f3c075c03cf044300f3c2bcc03cf0a5900f3c01cc03cf042f00f3c26b403cf07cd00f3c0e7c03cf07d700f3c180403cf043700f3c118c03cf068100f3c111c03cf01e700f4c0f5c03d302a300f4c08bc03d3023100f4c176c03d3050d00f4c029c03d301e901f2c2bac07cb028901f2c20d407cb0403028740f5e089203d7813880f5e044203d7855680f5e0fae03d7822280f5e110a03d7834180f5e112603d784bc80f5e0a1e03d781f280f5e168603d7810782ac203d3044300f4c0e7c03d3043d00f4c10dc03d3043b00f4c029c03d301e901ebc2bac08ad0253865a8094e12d20253849e8094e088a025382218094e0c020253821b8094e08760253856e8094e02a6025383c580d9203d3037b00f4c24f403d3044700f4c110c03d300a300f4c028403d300a700f4c191403d3071d00f4c297413d9) (ReplayFast.packedGroup 3 0x35804a800d60b02003584db8187a00130cb50004c10f4001304390004c11a4001304330004c10bc001306810004c111c001304430004c1804001304370004c10ec001303690004c334c001304630004c0024006b07cb001ac2b1c006b003500eac079c03ab01d501fdc0a6c07f7006701fdc2a7407f70aa901fdc2aac07f7088101fdc0d6407f70a5d01fdc0e8407f7097f01fdc059c07f701fd01fdc17fc07f7098901fdc251c07f7021f01fdc2e4c07f7060501fdc115c07f7038b01fdc009407f708c901fdc134407f7026901fdc228c07f7057101fdc06a415bd026983f4809a6088e02698026809a6089202698222809a608860269814f809a601620269803a809a6085202698284809a60516))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x358219800d6127a00358224800d6088e00358222800d6088600358300800d6086e0035821d800d610e600358482800d601a200358055800d6015e0035805e800d601760035854c800d60bfe003581ac800d606ca00358220800d6128e003580ec800d6152200358314800d60c0a0035837e800d607160035800d800d61172003582b6800d60e6e) (ReplayFast.packedGroup 0 0x35865a800d608d2))))
def a1 : List (Nat × Nat) := [(4,0x6b00e203f81fa0f807883901c00c004e020007c030), (26,0x32f07101fc0f807883901c00c004000fc06001d), (28,0xd5e12f07002000fe07902780dc05e019), (106,0x17403880fe07c030010005e02780f806002f014808003e01d), (236,0x3880f107202bc13e091), (242,0x6b00e203f81f00f1070030013e09c048820009e03e01800bc05a020), (243,0x18d03880fe07c03c41c00c004f024410004f01f00c005801d), (244,0x31a07101e20e4054027c122027), (254,0x1c404001fc0bc04f01800bc05a01f), (297,0x7101fc0f806002000de04f01800bc052014), (308,0xaa81c407702c015e09102f013c09a03e014809c03e01d), (450,0x6880e204601e20c0054824404a02000c8050014004), (482,0x35797403880ee05802bc12204f01f00c005a029013808003e01d), (491,0x1c407e83e01e20e407003501800ad055027c138091), (494,0x3880fe07e83801aa0ce06602c01580a9050027c138091), (498,0x17403880fe07c03c41c00c0040013c07c03001780b4052026010006402800a), (508,0x1a20cba0fd07883b816009101e00e006002d01500a404c00c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26b83f4809ae128e026b8302809ae0806026b8668809ae1722026b8667809ae102a026b802d82d9a03cf0cb500f3c10f403cf043900f3c11a403cf043300f3c10bc03cf01e500f3c1f2c03cf068100f3c00d403cf000900f3c149403cf044300f3c180403cf043700f3c2bcc03cf0a9900f3c181c03cf039d00f3c333403cf022100f3c2e6c03cf01e70135c115c04d704630135c260404d7024b0135c16ec04d705030135c0ae404d702bd0135c09ac07f7097701fdc098c07f7044d01fdc043407f7006701fdc2aa407f7035901fdc2a9406ad010d865a80436127a010d830080436086e010d821d80436092a010d85368043610ea010d83148043613ae010d823380436021a03fb80738315a03cb0cb500f2c10f403cb043900f2c1a0403cb003500f2c002403cb046900f2c10cc03cb042f00f2c111c03cb044500f2c110c03cb060100f2c10dc03cb043b00f2c125403cb07d700f2c0fec03cb09ad00f2c076403cb07cd00f2c17fc03cb040500f2c021c03cb01e50211c2ec4084703550211c119c084708810211c0d64084703570211c25fc084701670211c061c08470bd30211c1c9c08470747025240796196a01e5821e80796087201e5834080796006a01e58004807960fae01e581fd8079608d201e5821980796085e01e584d6807960f9a01e5820280796088601e581cf8079606f601e580ec807960bfe01e582928079612d201e5849e80796088a01e5830080796086e01e5821d80796092a01e585368079610ea01e580f28108e0c52042384eb8108e08c6042382338108e1302042381258108e020604238211810a6084a04298302810a60f1604298602810a611d204298492810a60102042980498311a084b043d0212c10dc084b02230212c16e4084b098b0212c1134084b04570212c0094084b00e706184108e0bfe042382238108e010e042382218108e073e0423849e8108e088a0423833e8108e0162042380598108e099e042382a68108e11b20423815e8108e0126042381cc815ba080b0cb50202c110c080b039f0202c1494080b043d0202c10e4080b00350202c11a4080b04330202c10bc080b04470202c1114080b06010202c10dc080b06070202c0884080b0b9b0202c115c080b04050211c2ec4084703550211c0d64084703570211c059c084704af0211c31440847024b023141016196a0405830081016086e0405829281016087a0405821c8101608d204058219810160c0e040585cd8101608ae040581108101615e6040582178101608760405824a8101614da0405843a810161746040583148101613ae040582268101608ce040584b18101604a204058086810160206040583d08101608c6040584c08101611ea040582818101604d6097681fdc32d407f707d701fdc10f407f7043901fdc1a0407f7003501fdc002407f7052501fdc11a407f7043301fdc10bc07f7093d01fdc112407f7044701fdc111407f7044301fdc180407f7043701fdc10ec07f7049501fdc193c07f706fd01fdc32ec07f70bf501fdc21d407f703a101fdc18a407f709d701fdc119c07f700ab01fdc006c07f703fb0202c17fc080b09470202c1814080b038b0202c100c080b0b910202c0ffc080b056d0202c0f4c080b02a30202c02fc080b04630202c1354080b029f0202c1d64080b00830202c05dc080b09b70202c1524080b08b50202c0e6c18710403865a8100e0c020403821b8100e0876040380d58100e0132040380bc8100e032a0b3c81fdc32d407f7043d01fdc10e407f706fd01fdc006c07f7060101fdc10dc07f7043b01fdc125407f7064f01fdc2fd407f7046901fdc111c07f7008701fdc027407f701d501fdc244c07f700bb01fdc038c07f70981023140756088e01d5804380756003601d5843a807560c5201d5831780756086601d582178075613ae01d5822180756074201d584b480756127a01d5801580756006201d5831e8075610da01d5811f807560e0a01d581bf80756103a01d5804a807560b1201d5833a8075607920a28805dc021c017702a7005dc0a9401770913005dc1e24017702ab005dc02a401770a61005dc0af41455009d822380276010e009d843a8027611de009d8314802760886009d81d0802760866009d821780276088a009d824a802760c9e009d80598027600f2009d803d802760176009d838080276047e009d85a38027603aa009d80d58027602f2009d804e80fee138a03fb833281592047f0087011fc0a9c047f001b011fc0a94047f0433011fc10bc047f00a9011fc1cd4047f09e50438407560c5201d5847780756088e01d5804380756088601d5822280756016601d5803d80756017601d581d0807560aaa01d585a380756145201d5804a8075602f201d581e480756136e01d584e2830e201770443005dc0e840177093d005dc111c01770495005dc0f1c0177010f005dc1b740177065f005dc187c017704a7005dc067c0b0100ab865a802ae0c0200ab821b802ae087600ab824a802ae10ea00ab8314802ae08ce00ab821e802ae087200ab8234802ae086600ab8217802ae13ae00ab8327802ae17ea00ab8224802ae088e00ab8221802ae15e600ab854c802ae0c0e00ab81f9802ae017600ab8151802ae011a00ab8338802ae015601d5814480756003a01d5800b8075608ae01d5831e80756097201d5813980756050601d5827c8075607c601d585808075608a201d583e08075600fe01d580c6807560f3201d580718118a031b084300c6c08fc0a3d00ab8223802ae011a00ab8338802ae089200ab8060802ae088600ab8039802ae074200ab8055806361992018d854b806360136018d831e806360e02018d83608063602ce018d80d4815fa017700bb00c6c064c031b01970652402ee196a00bb8221802ee00e600bb8300802ee086e00bb821d802ee092a00bb843a802ee0c5200bb8233802ee0c9e00bb85fa802ee152e00bb8380802ee02ce00bb8451802ee145200bb840e802ee035a00bb8053802ee02f60b3c8055c0634015701930055c065c185d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9890202c251c080b0cc30202c087c080b06050202c118c080b03c50202c2b1c080b04050211c1e7c08470c610211c0a2c0847028104264101607160405822381016009a040582218101600ca0405804281016012e040580648101602ea040580c881016096a04058519810160e120405856c82c8207f7044701fdc013407f7044501fdc110c07f7008701fdc1d8407f70a7d01fdc136407f7078901fdc12ec07f700b101fdc12e407f7055901fdc004c1175026b865a809ae0c02026b821b809ae0876026b824a809ae10ea026b8314809ae08ce026b8234809ae0866026b8217809ae13ae026b8221809ae14da026b81d0809ae0f96026b8340809ae127a026b8223809ae0dfa026b8666809ae0bfe) (ReplayFast.packedGroup 2 0x80b0cb50202c079c080b04470202c10f4080b04390202c1a04080b04690202c10cc080b042f0202c0794080b07cb0202c0134080b00350202c0024080b04430202c1804080b04370202c10ec080b04950202c0da4080b0a6d0202c21d4080b06290202c275c080b04670202c09ac080b03fb0202c17fc080b))))
def a2 : List (Nat × Nat) := [(78,0x35798d03880fe07e02000f206101f00c005e02d013808003a011), (85,0x35807101fc0fc07c03c41c00c004f820007c030016008003a011), (93,0x4001e20ee060024007c03b01800bc05a026010004401c00c), (134,0xba01c407f03f01f00e0060020009a049017808003e01d), (198,0x67833415409f04d0230116084), (234,0x35798d03880fe07e01e40c203e01800bc05a026010007402200f), (242,0x35807101fc0f807883901c00c004f8270100030), (243,0x35807101fc0f807883901c00c004e020006002c), (287,0xc6812f01d80c005e02d0100074022006), (309,0x32f07101fc0fc07c03c41c00c004f027012008001f00c005a020), (509,0x3811abcaa81c403080f806002f016808003e01d), (513,0x1c409683f81f80f8070030010003e01800a4040011), (514,0x35807101fc0f807883901c00c004e0200060020), (530,0x6b032e84001e20ee072034015209104001e40c203c016808003a019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24980dc809260a92024981cd80e52048304470120c013c048304430120c059c048308a30120c0344048303a10120c1a44048304cb0120c08ac048301730120c05fc048305bd0120c2954048304d102b8408ae088e022b8221808ae01a2022b8434808ae1712022b84a78301a03cf0cb500f3c154c03cf08af00f3c002c03cf060900f3c1f3403cf0cab00f3c264c03cf098f00f3c210c03cf066701934055e0892015781fb8055e088e015782218055e0996015783148055e0882015780688055e0742015780d48055e0246015780bb832a200ef0439003bc1f3c00ef09df003bc111c00ef0443003bc034400ef04cb003bc18a400ef044b003bc19cc00ef093d003bc112400ef0445003bc0a7c00ef00b1003bc01d400ef007700abc005c02af040500abc275402af060d00abc00b402af060b00abc055c03cf00c100f3c02fc03cf042900f3c2e2403cf039500f3c301c03cf039b00f3c06940a91002d8071800b60c42002d82a8800b6005a067080abc1f3c02af067300abc277c02af001700abc275402af04cb00abc18a402af044b00abc101402af044300abc059c02af044700abc034402af02c100abc25a402af093d00abc111402af05a100abc079c02af03b500abc293c02af078b00abc06e402af038100abc188c02af062500abc1f5402af056500abc170c02af058300abc055c0a2901e781248079e130201e782d08079e13be01e783eb8079e088e01e782218079e01a201e783398079e0d2201e782658079e058201e7849e8079e088a01e783bc8079e129e01e7811c8079e0b6e01e781158079e03ce0241821380906018e024180d880906116a0c0680f3c1f3c03cf001700f3c013c03cf067100f3c12c403cf054500f3c210c03cf00ed00f3c090403cf091900f3c182403cf097b00f3c32ac0a5900d782248035e07ee00d782238035e088600d782658035e0c5200d782208035e01a200d781d08035e034200d7808d8035e02de0ca8804dc277c013702c9004dc132c01370629004dc112c01370443004dc059c01370447004dc0344013702c1004dc24f401370449004dc026c01af0073006bc228c01af01e7006bc1e3c01af00c1006bc02fc0639009b865a8026e0872009b84ef8026e0592009b82658026e0c52009b82258026e0886009b80b38026e088e009b80688026e0742009b81608026e127a009b82248026e088a009b806b8026e0dae009b80f38026e0546009b80608026e017e009b818e8026e0f1e009b804d80ca6079203298194810560972041581418105608520415845b810560b96041585c481056072a041582c0810560f9a0415820a811ce0c1a04738311811ce080a04738157811ce03d6047384f4811ce05120473832e811ce0c1204738228811ce0f82047380c6811ce02a6060a8214c1124085304470214c02fc085300c10214c110c085300d10214c24f4085301730214c06e4085308b5060340c760af6031d82bf80c760c7a031d80d28173203cf044700f3c110c03cf00d100f3c207403cf055700f3c1e3c03cf0329031e4035e13be00d782238035e088600d780688035e099600d783148035e089600d7803d8035e01ae01e783058079e006e087a803dc110c00f7007b00f3c01e403cf093d00f3c112403cf044700f3c023403cf008f00f3c02fc03cf04b900f3c1a5c03cf05cd00f3c0dfc12e100d782d08035e099600d783148035e089600d784ef8035e088600d7803c8035e002e00d782028035e059200d780b38035e088e00d780688035e074200d781608035e127a00d780f38035e063a00d781da8035e079200d781948035e072a00d7831e8035e097200d780b98035e009e00d782f18035a063b0cb5018ec277c063b0443018ec01e4063b0017018ec01ec063b0445018ec02c4063b0447018ec0344063b093d018ec1e3c063b0697018ec1554063b06db018ec1db4063b002b018ec18f4063b01a5018ec068c063b01a1018ec0a54063b04b1018ec0dfc063b0645018ec2a04063b0af9018ec2bfc063b0609018ec32ac063901e784ef8079e088601e7803c8079e002e01e781608079e10ce01e6800bc003c002f0017025c4079e0b4201e782218079e00f201e784ef8079e099601e783148079e089601e780b38079e088e01e780688079e074201e7849e8079e03ce042981da810a6079204298194810a6097204298027810a6080a042981ca810a602e6042982f1810a60c7a00d68202c111c080b04430202c201c080b01a505e24035e097200d781ca8035e02e600d780b78035e0b8e00d7857c8035e0aa600d782bc8035e01ae040585bd81232072b04cb01cac18a4072b044b01cac059c072b03a101cac2e24072b07d502c040ca607920329822180ca60742032984b480ca6127a0329822380ca606fe032981ca80ca608e60329823880ca608f20b0e80f3c32d403cf044300f3c01ec03cf007900f3c111403cf00b100f3c277c03cf044700f3c034403cf093d00f3c1e3c03cf069700f3c155403cf06db00f3c1db403cf002b00f3c068c03cf01a100f3c0a5403cf04b100f3c2a0403cf0af900f3c2bfc03cf0201019440796088601e580b380796088e01e58068807960d2201e5826580796086601e5854c8079615e601e583dc8079600e601e5826880796114601e5836b807960d2e01e5833880796118a01e580d48144a006b0449001ac0fdc006b0447001ac110c006b04cb001ac18a4006b0441001ac0344006b03a1001ac06b4006b0127001ac05ec19510009865a80026127a000982238002608860009830080026086e0009821d80026087a0009821c8002608d2000983408002608660009821780026006a000980048079603ca01e783e58079e009a01e780f381016080a0429814d810a600ce04298483810a6153a04298555810a61102042981ac810a606ae04298314810a612fe042980c3810a60846042982ff810a61986042985c9810a608c60429848b8115a084704470211c061c0847093d0211c1114084704430211c1db4084707bd0211c1d1c0949) (ReplayFast.packedGroup 3 0x1d822380076088a001d82d0800761302001d80f3800760512001d800e80906001e0241800b809060c120241860d8090613a20241813780906048e024183d680906053a0241809e809060c1a024183fc8090612f6024184c980906131e024184bc809061086024181938090603e60241824c80906113202418117812fa03cf05a100f3c132c03cf062900f3c112c03cf015700f3c110c03cf096f00f3c10e403cf09df00f3c035c03cf044700f3c110403cf00d100f3c101403cf09d500f3c183403cf01e70120c0904049304b90124c306c049303750124c0e6404930ab90124c05f4072902418265809060c520241822580906080a0241849e80906088e0241822180906009e0241812080926034a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d8307800760882001d801a8007613be001d80f28007608d2001d804d8007615ea001d82218007601ae001d803b8007612de001d821c800760fae001d8160800760892) (ReplayFast.packedGroup 0 0x1d865a800760f9e001d8004800760ce6001d8265800760c52001d82258007602ae))))
def a3 : List (Nat × Nat) := [(4,0x1ac03880fe07c03c41c80e00600270100030), (11,0x55400e804401a006), (14,0xba01c407f03f41f00f1072038019e0c004f827012008001800b004001d), (22,0x554088018409e030014808002200c), (26,0xd621c409783f81fa0c004001e40c2020), (61,0xd625540e201e405e02b013808003a011), (77,0x358997cba01c409703f41f00f1060027c13808003f818406002f016008003a011), (107,0xd621c408883f81fa0c004001e40c2020), (171,0xd621c409483f81fa0c004001e40c2020), (242,0x6b131a155038812e078839010007f03c80c0058011), (277,0x6b10e205f82f012804001fc0f20700320184060029), (458,0x6b10bc03e010007f03a01840b4037), (514,0xe201fc0f206102d808003a00c), (529,0xeac7030e202000fe07d01800bc05a01a), (532,0x6b10e205e40fe07903080ac04001d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x770120c02c404810375822180dd600f20375825d80dd606ea0b108194c32d4065304430194c132c065306290194c11040653044b0194c21d4065300350194c111c065300870194c1c94065306850194c059c065300d10194c1ecc0653068f0194c183c065304350194c10c406530b890194c0c74065303290239c004c08e700210239c2ca408e700770239c2f3c09790415865a81056085e04158339810560996041583148105608960415843a8105602ae04158152810560886041582208105602ce041582238105601a2041581d0810560d220415816081056127a0415830781056086a041581108105608de041584a38105608d604158412810561466041581e68105602e6041580dc8105602f204158214810560776041583a5810560d4e041582b78105600360415836f8105616fe041582688105609720415803a815c2079b0cb501e6c132c079b062901e6c112c079b044301e6c059c079b044701e6c0344079b067301e6c25a4079b044501e6c0c74079b0a4f01e6c2d34079b001301e6c006c079b002101e6c08ac079b008b01e6c2dfc079b01af01e6c06c4079b04b901e6c2574079b0bf1057240886196a02218339808860996022183148088608960221843a80886006a02218220808860d0a022182238088608860221806880886010e0221811080f3616fe03cd819480f3602e603cd80bc80f3602fa03cd83a580f36077603cd800980f36097203cd803c80f36097603cd81ba82c420777017901ddc06e40777044701ddc110c077700d101ddc19cc0777044901ddc1cdc077700c301ddc22b4077704ef00f240ca608860329826580ca60c520329822080ca608960329843a80ca6006a0329822380ca6010e0329839280ca60892032981fb80ca601a2032981d080ca6063a0329800980ca600420329825c80ca600f20329825d80ca606ea0329855c80ca6035e03298094832a2063b04cb018ec18a4063b044b018ec101403ad0221822180886088e02218043808860e4a02218265808860c52022182258088602ce02218068808860f66022183468088600360221827380886080a022180eb808860372022180bc808860e6e0221850380886145602218027808860dbe06ca8022c1a14008b04cb0022c18a4008b044b0022c110c008b01670022c111c008b00d10022c19cc008b07c90022c277c008b02210022c1f3c008b09ad0022c1f34008b037b0022c01dc008b0045018ec011c063b01e5018ec004c063b0021025c40886088e022182218088601a202218265808860c5202218225808860ce6022182248088600360221811080c7602e6031d80dc80c7602f2031d821480c760dce031d806180c76115a031d827780792044306730110c132c044306290110c112c0443001b0110c1014044304430110c059c044304470110c034404430b890110c2b94044303950110c075c044306230110c1f54044307070110c0e6c044303c90110c0eec04430c430110c0694044301ab0110c17040443074b0110c1c7c04430949025c4075e099601d783148075e089601d782218075e171201d781ca8075e0c4601d781cc8075e079201d7850481a5a003b0cb5000ec1f5c003b0009000ec132c003b0629000ec112c003b0443000ec1104003b0167000ec111c003b00d1000ec0e84003b0673000ec1114003b060f000ec10d4003b001d00ebc149403af087500ebc10fc03af029b00ebc269403af084900ebc2e2c03af0aa300ebc11b403af022100ebc2e6c03af043900ebc314403af060900ebc092c03af04af030540076196a001d83eb800760012001d8265800760c52001d8225800760886001d82208007602ce001d8339800760d22001d849e800760892001d822380076088a001d830780076086a001d800e8075e05e201d783e48075e10ce01d784d48075e04e201d784ed8075e129a01d7833d8075e114601d781248075e053601d784d28075e171601d781108075e155a01d781e68075e03ae031d80f880c761166031d827e80c76056a031d814a80c760eea031d83b680c760352031d80dc82d32049304cb0124c18a4049304410124c111c049304450124c110c049300350124c055c049307b90124c2d34049306970124c06e41189001d865a800760fae001d8004800760996001d8314800760896001d8221800760882001d80b3800760ce6001d834880076127a001d822480076088e001d8222800760c1e001d821a80076003a0249814d809261762024980378092600da024984d28092613b6024984a68092608da024981658092600e6024984518092604e20249811080926155a024981e68092603ae024980f88092611660249827e80926056a0249814a809260eea024983b6809260352024980dc82d32003b0cb5000ec0024003b04cb000ec18a4003b044b000ec110c003b0441000ec059c003b0447000ec0344003b0673000ec1114003b060f000ec10d4003b0035000ec055c003b001d0124c276c0493094d0124c01cc049307b90124c228c04930b4d0124c1e3c049304290264400760592001d8004800760996001d8314800760896001d8221800760882001d80b380076088e001d8068800760742001d8339800760582001d84b480076127a001d84ef80076003a024984d6809260f9a024981bd8092602060249803b80926008e024980f28092603ce024980b98092615aa024981e5809260216024982c68208a04830a670120c176c048305570120c0ddc152501e782218079e02ce01e783398079e088e01e785c48079e15ca01e7839782f1203cb044300f2c059c03cb067300f2c24f403cb040500f2c189403cb0ae500f2c042c03cb017302a3401de020600778221801de074200778223801de0bce0077820f801de02e2007780d182c3a003b0cb5000ec0024003b09df000ec19cc003b04cb000ec18a4003b044b000ec035c003b0035000ec1104003b060f000ec1f3c003b01e5000ec11a4003b0439000ec026c003b0af5000ec007400ef060b003bc038c00ef002d003bc18ac002d) (ReplayFast.packedGroup 3 0x9470194c11ac065308250194c28241699005782238015e0886005780688015e0996005783148015e08960057849e8015e010e005783928015e09ce005780eb8015e12a2005785e28015e0356005780d88015e0ba2005782138015e00ae04b88120c32d40483042f0120c19cc048304cb0120c18a40483044b0120c21d4048300350120c1104048306850120c0a64048304430120c059c048304470120c0344048303a10120c1a3c0483068d0120c0b04048304450120c183c048304350120c10c4048304150120c0a34048309ad0120c07640483046f0120c021c048303290120c05cc048301790120c05f4048303bb0120c1d2c048300130120c0dd4048304b90120c2ca40483037b0120c040c0483))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c70243c0a94090f04430243c183c090f04350243c0064090f00110243c12e4090f04730243c0bcc090f09470243c11ac090f0825060d411ce088e04738221811ce010e04e68194c32d4065304430194c132c065306290194c112c06530b890194c188c065307c70194c0a94065302c10194c11140653060f0194c10d4065300570194c0bcc0653) (ReplayFast.packedGroup 0 0x243c32d4090f))))
def a4 : List (Nat × Nat) := [(14,0xe203f81f00f1072038018009f04e020006002c), (34,0x1ac4ba01c408803e01c00c004f827010007f03800c005a020), (43,0x1ac4aa81c40bc04b81f008003f81c00c203001780b402200c), (59,0xd621c406002000f807903b01c00c203e0100074032016), (235,0x35887102f00f804001fc0cc06102d00c005a00c), (242,0xd621c407001fc0f2056010007402800c), (243,0x6b10e205e01c007f03c815803a019), (272,0xd621c407f03e01c00c004802000e003001780b404001d), (288,0x1ac4ba21c407f03e01e20e4070030013e08001800b404001d), (292,0x6b10e203f81fa0c004001e40c806101800bc052020), (398,0x6b10e205e01f008003f81980c2030016808003a00c), (404,0xd625d10e205e025c12807c03c418009c04001fc0c2030016807002200c), (442,0x381871026c12e07c01f00e003e01800bc054007), (477,0x6b10e205e41c008003f81e406002d015008003a00c), (486,0x6b10e205e02500f8070030012008003f81c00cc03001680a404001d), (522,0x1ac4ba21c407f03e01e20e4070030012008001800b404001d), (569,0xe204b807c03001780b4022007), (579,0x5d10e204b82500f1060027007c030016807002200d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46f0273c251c09cf0cc30273c11ac09cf08250273c204c09cf060b0273c01d409cf0a330273c228c16e104d5822381356096a0c948180c32d40603042f0180c10cc060304690180c10e4060304cb0180c18a40603044b0180c110c060301670180c111c060300d10180c19cc060306910180c0b04060304450180c183c060304350180c2e24060306230180c13540603046f0180c2624060309470180c330c0603021f0180c11ac0603060b0180c0f0406030a750180c2d3406030b730180c293c060308690180c2eac060303010273c1de409cf0a9b018141356196a04d5834281356127a04d5822381356088a04d5822181356010e04d581bb813560f8a04d58026813560eda04ba8267c132c099f06290267c1104099f04470267c277c099f07cb0267c1d8c099f04c90267c05cc099f01750267c12d4192904c9822481326099604c983148132610ea04c981fb81326088e04c9822181326088204c9806881326074204c985c481326195204c9809083252097f0cb5025fc132c097f0629025fc112c097f0443025fc1104097f0167025fc111c097f00d1025fc19cc097f060f025fc10d4097f008d025fc2a7c097f09db025fc2534097f0073025fc228c097f078f025fc12f4097f01b9025fc05ec097f08c5025fc1b6c0d2d04bd8221812f602ce04bd8039812f6114604bd8348812f6099604bd8223812f6088a04bd85c4812f60c4604bd83ba812f6035204bd80d6812f60f720b4c8046c32d4011b04cb0046c18a4011b04410046c112c011b06730046c0b04011b04470046c183c011b08750046c055c011b008d025ec2534097b0af5025ec1f2c097b03c1025ec05cc097b0175025ec06e4097b04b5064a40f060ce603c1808b80f06088e03c1802680f06088603c180b380f0601a203c1849e80f06088a03c185a680f0614ea03c180c480f06036203c1836980f06084e03c1857280f0607820a568046c32d4011b06730046c132c011b06290046c112c011b08750046c00d4011b04410046c1a3c011b04470046c183c011b04350046c0924011b09db0046c1f0c011b07cb0046c10b4011b008d025ec05cc097b0175025ec06e4097b04b5064a402360886008d849e80236088e008d822280236009a008d83b6802360996008d8314802360896008d80b38023601a2008d8339802360892008d825d80236011a04bd8060812f617ba04bd8499812f60da604bd855b812f6156a0ae4825dc132c09770629025dc112c09770443025dc255409770725025dc0e54097703c9034b410760ce6041d808b810760996041d8314810760896041d82218107602ce041d82238107601a2041d82028107615ca041d81ca810760092041d81cd81072049304cb0124c18a4049308750124c110c049304410124c059c049300730124c228c04910241834280906088e024182218090601a2024181d08090613be024183e5809060f9e0241802680906022e02418019809060c2e024184688090602ea024180d382c3a003b0cb5000ec0024003b04cb000ec18a4003b044b000ec110c003b0441000ec059c003b0447000ec0344003b0673000ec0b04003b093d000ec1114003b060f000ec10d4003b0431000ec1f5c003b001d0120c0a9404830241025dc0a6c097709a5025dc212409770b8b025dc2a8c09770aa1025dc10bc097701d9025dc10e40977046f025dc021c09770187025dc0ddc097704bb025ec06e4097b0177025ec05e4097b017b025ec05f4097b048d025ec317c097b0375025ec1834097b0895025ec0bbc097b0847025ec1824097b0023025ec0054097104bb865a812ee0c1e04bb821a812ee086204bb83eb812ee088a04bb84d2812ee0dee04bb8223812ee085e04bb8237812ee010e04bb8221812ee02ce04bb8348812ee099604bb849e812ee171204bb845b812ee0c4604bb81cc812ee079204bb83c7812ee0eea04bb80d5812ee035a04bb826e812ee124a04bb817b812ee108e067a80c3c110c030f016700c3c111c030f0187025dc2f4c097707bd025dc1d1c0d2d0377822380dde010e0377826580dde0c520377822580dde0886037780b380dde01a2037781bb812ee037204bb80bc812ee02f604bb80be812ee0e0a04bb8246812ee06ea04bb8009812e206ef04cb01bbc18a406ef044b01bbc111c06ef008701bbc093c06ef044301bbc059c06ef00d101bbc1a4406ef0b8901bbc0e5406ef062301bbc0e6406ef03c901bbc1dd406ef01ab01bbc06b406ef01af01bbc1c1406ef0bc901bbc0dd40971024f82238093e0886024f85e28093e0362095c8120c32d40483001d0120c1f5c048304470120c110c048300090120c132c048306290120c1104048300d10120c112c048306730120c0b04048304450120c183c048304350120c10c4048308750120c1a14048300350120c035c048301570120c0114048302410127c1f1c049f03290127c0b34049f09ad0127c0764049f06f70127c0bcc049f01030127c021c049f04990127c0a24049f04a70127c05c4049f017d0127c0dd4049f03710127c0ddc049f00150127c1e24049f05550127c0bdc049f067b0127c02c4049f078f0127c093c09770223025dc1eac0977078d025dc0a140a150371825c80dc606e207408253c040c094f04430253c059c094f04470253c0344094f03a10253c1114094f0b890253c22dc094f0a510253c188c094f039b0253c0f24094f0c430253c1e3c094f01a30253c2494094f00b102a64126608860499822381266010e049983928126602ce0499824c8129e037204a780bc8123209330443024cc059c09330b89024cc22dc09330623024cc0e64093303c9024cc28240d2d0329865a80ca60f8e0329826580ca60c520329822580ca60886032980b380ca6088e0329806880ca607420329849e80ca60c1e0329821a80ca6090e03298194812660372049980bc81266091a0499817981266128e049985b3811aa091b04470246c110c091b00d10246c24f4091b00870246c2314091b0a2b0246c15b4091b06df0246c0e4c0d2d) (ReplayFast.packedGroup 3 0x2584128009612c20025818180096004a041581dd810561026041580dc8105602f204158408810560182056c81ddc111c0777044301ddc03440777044501ddc2e240777062301ddc29d407770bab01ddc06a416990377826580dde0c520377822580dde030e03768180c32d4060302a50180c132c060306290180c112c060304430180c1104060301670180c111c060300d10180c19cc060302c10180c183c060304350180c1804060304370180c21d4060306850180c00d4060301570180c133c0603042f0180c1054060304330180c11a4060304390180c0c040777017301ddc05d4077701b901ddc05e40777042901ddc0eec09cf07050273c004c09cf04d50273c1f1409cf03770273c12e409cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25800e80096088e0025822180096001200258265800960c52002582208009601a200258225800960ce60025816080096127a00258224800960c1e0025821a8009608620025825f80096054a0025818080096053600258033800961016002584d880096153e002583e280096085e002581bb8009608de002584a3800961986002585c98009608d6) (ReplayFast.packedGroup 0 0x96196a))))
def a5 : List (Nat × Nat) := [(14,0x7101fc0f807883901c00c004f8270100030), (18,0x7101fc0f807883901c00c004e020006001d), (70,0x6b10e203f81f00f1070030013c08001800b004001d), (195,0x6b10e202000fe07d03c80c005e02d), (288,0xd625d00e2030013c09004001fc0f207003080bc04001d), (292,0x1ac43880fe06002000f206101800bc052020), (295,0x7100fe079030816c05401d), (404,0x1ac4ba21c409704a02200f8078830017c09c04001fc0c20300168080038011), (440,0x55408c016006e02000c8034014006), (443,0x35895503880f804001fc0e006101800bc05a01d), (477,0x6b10e205e010007f03c81c00c204f02680c005a029), (480,0xd621c40bc04a01c008003f81e40e0030014808003e01d), (526,0x1ac438817807c038010007f010007c03a00c), (582,0x35887102fc12e09602000fe07601800bc05a00c), (588,0x358871025c08003f81e40c203001780b403200c), (595,0xd621c40bc04b810007f03c81c00c203001780b4040019), (605,0xd621c40bc04b81f008003f81a80c203001780a804001f), (606,0xd621c40bc02000fe07903080c005e029), (607,0x6b10e203f81f00f1070030013c09c04000c005801d), (612,0x1ac438817e0bc03f818008003c818404001f), (615,0x35897403880fe060027810007903080b404001d), (618,0x1ac438817e08f047010007f030808003e01d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d84978007605ae001d807b80076165a001d8343800760f9a001d81428007603d6001d800e800960792002583ec8009608f2002581478009606fe00258282800960c7a00258157800960aa20025802c815ca003b0cb5000ec05ec003b0185000ec1804003b0437000ec10ec003b0441000ec23bc003b036b000ec1114003b0495000ec1174003b077d000ec249c003b0be7000ec1574003b0341000ec04ac003b05af02304003e196a000f83008003e086e000f821d8003e087a000f821c8003e08d2000f82198003e085e000f82208003e13ae000f83148003e0012000f81af8003e0c0e000f83408003e1522000f82938003e127a000f82218003e003a000f849d8003e0bfe000f854a8003e0272000f807b8003e001e002580128032e06ce00cb81e38032e021e00cb83618032e0cae0a728007c110c001f03a10007c04e4001f0a1f0007c03dc001f04470007c1114001f03b30007c0ed4001f05930007c0e3c001f03c90007c1ba4001f00af0007c02cc001f0c390007c020c001f00cb0007c048c001f07ff0007c0424001f08070007c3194001f068b0007c003c02ab05ad00aac05540b090025807b8009608920025810a800960fae0025821d8009611de002581b580096088a0025824a8009608ba0025801280566076e0159823080566041a015984ce8056608c6015983bd805660f52015980ac805a6005a016983158005a003b0cb5000ec0024003b035f000ec11a4003b0433000ec1a04003b0a91000ec1114003b0443000ec0a9c003b001d00b4c26b402d3092f00b4c0bac02d3060500b4c19f402d3010300b4c2ffc02d3013900b4c02040ecd001d865a800760c02001d821b800760876001d82208007611de001d8314800760012001d81af800760d02001d849e800760886001d816b8007601ee001d800e805a606ce016981e3805a6021e01698607805a609d2016980ce805a60cae016982ad805a614e60169809881df2003b0cb5000ec0024003b035f000ec0b5c003b00f7000ec1804003b0437000ec10ec003b0469000ec10cc003b042f000ec1104003b09d7000ec18a4003b0681000ec2a44003b0527000ec111c003b0445000ec110c003b001d00b4c028c02d300a100b4c027c02d3016300b4c029c02d3012700b4c2c7402d30b2d00b4c1a1c02d307cd00b4c0a1402d3016900ebc181403af07a900ebc1ba40ef901698222805a603d6016981f8805a60fae01698221805a6074201698224805a607e60169826b805a607be01698256805a602d201d781628075e112201d781168075e041201d784c18075e134201d7813c8075e042e01d7827c8075e09e601d784428075e107e050e80b4c32d402d3060100b4c10dc02d3043b00b4c110402d308ef00b4c0dac02d3049500b4c164c02d3045d00b4c1df402d3046100b4c2f9c02d305af01a040076196a001d80048007606be001d816b8007601ee001d843980076054e001d830080076086e001d821d8007608d2001d821980076085e001d82208007613ae001d8340800761522001d829380076088e001d822180076003a01698302805a60cfa0169809c805a60dae016985a0805a60ce20169803f81a1a003b0cb5000ec21cc003b07d7000ec1104003b0629000ec110c003b03a1000ec1124003b03f3000ec11a4003b0433000ec10bc003b0681000ec2a44003b04d7000ec111c003b0445000ec1804003b0437000ec10ec003b03ef000ec0f7c003b001d00b4c0b1402d3016900ebc02cc03af089100ebc1a6403af064300ebc0f2403af013100ebc1c5c03af056900ebc0d0403af010300ebc187c03af07cd00ebc0ac403af01eb00ebc2f0c03af04ad00ebc072c03af0ca300ebc08b403af05af00ebc1f0403af098300ebc2c2418e5001d865a8007607be001d816b8007610e6001d8220800760886001d81d0800760892001d822380076088a001d830080076086e001d821d80076092a001d82c98007608ba001d83be8007617ce001d81a080076004a001d815d80076011e001d8366800761306001d85d280076163e001d800e8075e051601d780e38075e0a5a01d7815a822ca004b08ef0012c1124004b04430012c114c004b06430012c14fc004b02c3027440076196a001d85f3800760682001d807b8007610e6001d830080076086e001d821d800760882001d84778007606d6001d8222800760886001d839f80076103a001d823080076053e001d805880076080e001d85918007610ee02ea8004c32d4001309690004c24f4001304470004c1114001304430004c183c001304350004c0b0400130009000ec132c003b0673000ec18a4003b044b000ec1104003b00d1000ec0074004b002500ebc1a0403af02ed00ebc1f2403af0bbd00ebc10e403af011700ebc21d403af003500ebc035c03af015700ebc0c0403af02a500ebc075c05df02f30177c262405df07e90177c251c05df03290177c11ac05df08250177c0b3405df0a330177c330c05df021f0177c182c05df02ef017bc05d405ef01b9017bc060c05ef0c95017bc2da405ef062703c540bbe196a02ef822180bbe02ce02ef834880bbe099602ef816080bbe077602ef85b980bbe149e02ef817b80bbe05ea02ef854d81de203af04cb00ebc18a403af044b00ebc1f2403af030100ebc110403af011700ebc110c03af016700ebc0e8403af069100ebc25a403af093d00ebc111c03af01d70177c05d405df01b90177c060c05df0c950177c1dd405df03cb0177c189c05df0393023c4075e196a01d782658075e0c5201d782208075e022e01d782258075e0f9201d781808075e03fa01d7817c8075e049201d781778075e088e01d780438075e12aa01d782218075e10ea01d7801a8075e0e4a01d780ab8075e01a201d783488075e127a01d782648075e097601d780eb80c0e072a030380d580c0e036a030381da80c0e090e030381cc80c0e0ade030383fa80c0e0ef20303816680c0e057a0303815580c0e044604848180c32d40603060f0180c10d4060309db0180c09241299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25852c800961276002582ff80096152a002581508009602720025854b80096042a0025807b8009613a20025838080096110a0025800b80096100e002582a28009613aa0025830f8009608b6002581a08009610120025866a81162003b0cb5000ec05dc003b0601000ec10dc003b043b000ec10cc003b042f000ec1104003b09d7000ec0d7c003b0443000ec0e84003b02a7000ec21cc003b001d0012c1814004b067d0012c04e4004b0bc70012c175c004b038d0012c1df4138d001d865a800760306001d80c28007602de001d80b88007602e6001d830080076086e001d821d800760882001d84eb8007606be001d8221800760742001d84b480076127a001d822380076088a001d81f78007607be) (ReplayFast.packedGroup 2 0xf865a8003e0c02000f821b8003e0876000f821e8003e0872000f82348003e0866000f82178003e0882000f84eb8003e0c52000f80048003e06be000f83038003e0d02000f85488003e127a000f82248003e088e000f82228003e0886000f824a8003e0c9e000f80078007602e6001d80b78007602ee001d80cf80076003a))))
def a6 : List (Nat × Nat) := [(4,0x3880fe07c03c41c80e00600270100030), (7,0x1ac03880fe07c03901c00c004f827010007e03c818406002c), (384,0x35897443880fe078830010007903080c0058020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d7821c8075e08d201d782198075e0c0e01d782178075e152201d7849e8075e089201d782228075e0c0201d7821b8075e087601d784628075e03ae02a180a680a860e7602a1848780a8617ae02a1824f80a86189602a1825180a860c0a02a1806080a86018602a1849780a86082602a183e780a86150602a1807b80a86128202a1801580a860b9a098c80ebc32d403af08c500ebc111c03af044300ebc034403af043d00ebc10e403af046900ebc180403af043700ebc10ec03af088300ebc1fec03af02a100ebc24bc03af01d70162c0b44058b0815018340a86196a02a1837f80a86054e02a1822380a86088602a1830080a86086e02a1821d80a86092a02a1819080a860cfa02a1838480a860f7204cc80ebc32d403af060100ebc10dc03af043b00ebc110c03af044700ebc2f1403af07fb00ebc187c03af043d00ebc10e403af0a9100ebc1a1403af035d00ebc075c054301150150c1994054304630150c042c054300cb02b94075e196a01d783008075e086e01d7821d8075e088601d782238075e178a01d783fd8075e0c3e01d7821e8075e087201d785488075e0d0a01d781ae8075e10b201d784198075e019604628087c32d4021f043d0087c10e4021f0a910087c1a14021f04470087c110c021f00d10087c0e84021f04490087c11a4021f04330087c181c021f03f30087c1804021f04370087c10ec021f0b890087c043c03af093b00ebc17fc03af0a9500ebc067403af088300ebc1fec03af035d00ebc05a403af066500ebc0c1c03af08d100ebc2c5c03af01a500ebc069c1029019d822180676149e019d85c48067602ce019d82238067601a2019d81d0806760272019d8523806761776019d807b806760b6a019d81cd806760732019d84bf80676033a01d783318075e0f5201d783ff8075e036e01d7848782802033b066500cec20c40c3d0169865a805a60c020169821e805a60886016980b3805a616e601698226805a6086e0169821d805a6092a01698527805a608ba01698224805a6042a016983f4805a617120169821c805a6152201698342805a6088e01698068805a6088a0169837f805a60ff601698481805a606ba016981b5805a60cca016980ac805a602d2019d82038067608a6019d80c480676081a019d820880676036a019d830f806760212041880b4c112402d3044300b4c25dc02d309a100b4c118402d3027900b4c04bc02d30795035c40566196a0159830080566086e015981558056601c6015980768056608c6015981a28056603c6015984be80566133a0159813a8056613260159810580566107e07f88087c32d4021f04430087c2e24021f043d0087c10e4021f04690087c10cc021f0a910087c111c021f06010087c10dc021f043b0087c1254021f01590087c220c021f06ff0087c1fec021f010f00b4c0c1c02d308db00b4c2f1402d30ba700b4c30e402d303c90356405660886015985c48056602ce015982238056601a2015981d080566085e0159822480566029a015982c9805660e76015983028056607be01598497805660f9e0159807b8056602aa01598379805660f86015982168056602c6015986298056602b2016980db805a615b60169841e805a6186601698047828ea02c7044700b1c110c02c700d100b1c0e8402c701ad00b1c058c02d3049f0640405660c520159807b80566088a015981f7805660886015981d08056618a6015980d080566035e015980db805660d0e0159820d80566050a0159815c805660a460159814f805660af60159855c80566082e063c80aac059c02ab066500aac1b5402ab0a4d00aac06d402ab061f00aac04240831010f865a8043e0886010f85c48043e088e010f80688043e0c02010f821b8043e0876010f824a8043e0dfe010f83fd8043e0cca010f808780556064201558527805560d5a015583c0805560352015580d68055610d2015583dc81332021f0cb50087c10f4021f04390087c2a44021f06850087c0d74021f07fb0087c1bfc021f04430087c2e24021f01670087c0e84021f04490087c0fcc021f04690087c10cc021f042f0087c25a4021f093d0087c135c021f04470087c1114021f06010087c10dc021f043b0087c1254021f03ef0087c0f7c021f010f00aac0ed402ab03c900aac26d402ab06b900aac22dc02ab0c3900aac113402ab03b900aac1f3402ab02b100aac2f1402ab04ad00aac072c02ab0ae700aac0a3c08e1010f865a8043e125e010f81688043e0c02010f821b8043e0876010f83fd8043e0cca010f821e8043e0872010f85488043e0d0a010f81ae8043e0dfe010f84418043e088e010f82218043e01a2010f824a8043e0d5a010f83c08043e034a010f80d68043e036a010f85468043e08c6010f80658043e0832010f82bb8043e0212061e8065c32d40197092f0065c0b44019704490065c1114019706010065c03cc019700ed0065c1134019703450065c2a2c01970c190065c20fc019701e10065c07c40197020702c54003e196a000f821e8003e0872000f82348003e0866000f82178003e0d02000f85488003e0012000f82238003e0886000f83008003e086e000f821d8003e06be000f82208003e0c52000f84eb8003e001e00cb84828032e061a00cb80268032e00b200cb80b98032e02ea00cb825a8032e102a00cb84ac8032e17c200cb854a8032e0be200cb855a8136200b30cb5002cc180400b30437002cc10ec00b30469002cc10cc00b3042f002cc275c00b30629002cc110c00b303a1002cc181c00b30a91002cc111c00b30025002cc24ec00b30a95002cc04e400b300f7002cc287c00b30a17002cc234400b30419002cc15dc00b30109030f40096085e002584eb800960c5200258222800960886002583b0800960eca0025800e800960f9e00258497800960c0a00258434800960dd2002584468190a003b0761000ec110c003b03a1000ec25a4003b093d000ec111c003b0033000ec03dc003b0b49000ec315c003b0c01000ec0184003b00b9000ec0424003b05f1000ec2fbc1385) (ReplayFast.packedGroup 3 0x2a1810a80a86054202c5809c80b16121e02c582df80b16171a02c5807b80b16083602c5823180b160f8602c580a480b16085a02c5816280bb6053e02ed805880bb6133a02ed845481f2a058b09110162c144c058b05710162c290c058b06710162c0e5c0e3d02a1865a80a86089202a1810a80a860fd202a1821e80a86087202a1854880a860d0a02a1822380a86088602a1806880a8608d202a1821980a86085e02a1822280a860c0202a1821b80a86087602a1844180a860ff602a181ae80a860c3e02a1840a80a860f9602a180ac80a860aee02a182b980a860216066480acc32d402b3043d00acc180402b300f300acc0564089901d7865a8075e088601d780b38075e088e01d780688075e087a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf82198003e0c0e000f82178003e0d02000f85488003e0012000f82938003e0892000f82238003e088a000f82218003e0c02000f821b8003e0876000f81d08003e001e010f80688043e02ce010f80878075e02e601d780ba8075e037201d780c28075e02ee01d780c18075e02f601d785e28075e03ae02a1849d80a860bfe02a1854a80a860fd2) (ReplayFast.packedGroup 0 0xf865a8003e087a000f821c8003e08d2))))
def a7 : List (Nat × Nat) := [(7,0x6b00e203f81f00e4070030013808003c818406002c), (14,0x3811abcaa81c40bc02000f207103080f806002f010007c03a011), (18,0x3b51abcbf01c40bc02b4100079038818407c030017808003e01d), (44,0x1da8cbc1c40bc038018008003c81c40c203e01800b003e01d), (101,0x6880e203f41e00e4067830015a0a904f81c00c2051), (170,0xe046af04001fc0f207103701840a805001f00dc04001d), (172,0x1ac01fa0f0072030017c0b705782b415409f03801840a2011), (177,0x1c0c38817809782000fe07903881b80a0030), (180,0xd601c40bc04001e00e406002bc15a09f04001fc0f207003080a403a011), (206,0x6af0e205e010007f03c81c40c2030014808003a011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4330027c10bc009f09d70027c24f4009f04490027c111c009f04450027c110c009f04950027c1174009f077b0027c118c009f099d0027c0a8c009f021b0027c0864009f04530027c04fc009f0b130027c0ef4009f00930027c0244009f01610027c0494009f00cd0027c109c009f0b2d0027c2334009f0c8b0027c013c027707cd009dc113c02770b9701a04031e196a00c782198031e085e00c7818b8031e0f8600c782168031e0c0200c7821b8031e087600c782208031e11de00c784eb8031e0c5200c782218031e074200c781b18031e05be00c784b48031e127a00c782238031e092a00c784398031e07f600c783e58031e018e013b83e7804ee135a013b8175804ee06f6013b8081804ee0212013b83be804ee0146013b8447804ee0d52013b8096804ee0796013b8085804ee0a8e013b8010804ee1046013b8425804ee128a013b83ab804ee014209268051c1114014704430051c0174014700a3009dc179c027700b10492404b60206012d81bd804b60886012d81d0804b6088e012d8447804b60d52012d82f8804b602d6012d82c8804b614ce012d8049804b60e9604b88084c110c021303a10084c25a40213093d0084c111c0213049d0084c0e4c021303c9023a4031e088e00c780438031e10e600c782198031e085e00c7849e8031e003600c7807b8031e11aa00c783be8031e11ce00c785e68031e006200c784368031e047e00c783b78031e111208188007c32d4001f043d0007c10e4001f04690007c10cc001f042f0007c1a04001f0a910007c0024001f05270007c1124001f04470007c110c001f06010007c10dc001f043b0007c181c001f000f0063c0d6c018f0a6d0063c0d94018f044b0063c0344018f06290063c275c018f01d70063c24ec018f0a950063c03dc018f00c70084c0c24021301170084c2344021307db0084c1064021309f30084c0acc021301090096c09d4025b053d0096c13cc025b05eb0096c1024025b027b04bc4031e196a00c782248031e087a00c7821c8031e08d200c782ff8031e042a00c783f48031e0c0200c7821b8031e087600c782258031e11de00c781b58031e086600c782178031e13ae00c783148031e152200c7826b8031e088a00c7824a8031e110a00c7810b8031e018e012d80d2804b60346012d80db804b6184a012d8476804b60f6e012d82ae804b60f9a012d827a804b608ae012d822e804b60276012d8096808a603d602298230808a6067e02298106808a6195602298116808a604ee09788063c111c018f04430063c0344018f093d0063c10ec018f04950063c043c018f02ad0063c25e4018f02290063c22d4018f00c70150c05740543055b0150c1574054309750415408a6088e02298221808a601a202298224808a6052a02298061808a6171e022982b1808a6022a0462810bc1124042f0215010bc1fa4042f0443010bc0e74042f03f3010bc1114042f043b010bc052c042f077f010bc118c042f099d010bc0a7c042f020d010bc082c042f06e3010bc2684042f0aa7010bc115c042f083f027c4075e196a01d783008075e086e01d7821d8075e087a01d7821c8075e08d201d782198075e085e01d782258075e13ae01d783148075e088e01d782218075e01a201d781ad8075e0d0201d782228075e029a01d780eb8085e06120217808b8085e11b6021783588085e0aca0217825a8085e016a02178032822a203af0cb500ebc0d6c03af014d00ebc0a9c03af060100ebc10dc03af043b00ebc10f403af043900ebc11a403af043300ebc10bc03af044b00ebc275c03af062900ebc111c03af044300ebc034403af068100ebc075c042f0605010bc19f4042f02170114c0694045301a30114c06a4045301ad0114c3094045306950114c1f3404530a190114c26b405a50217865a8085e029a021783008085e086e0217821d8085e0896021784778085e087a0217821c8085e08d2021782198085e085e021784eb8085e0c52021782238085e0886021780688085e15220217849e8085e08920217824a8085e021e0217810b808a605a6022984d6808a605d202298602808a60f720229833f808a60b1e02298415808a6017e02298349808a6118208b4810bc32d4042f0601010bc10dc042f043b010bc112c042f0629010bc0534042f010f010bc0e04042f043d010bc10e4042f0469010bc10cc042f042f010bc275c042f0447010bc110c042f00d1010bc2a44042f0449010bc1114042f00f7010bc00ac042f0c4b010bc1ad4042f00a3010bc1c7c0ce101d7865a8075e06b601d780a68075e0c0201d7821b8075e087601d7821e8075e087201d782348075e086601d782178075e089601d784eb8075e088e01d782218075e01a201d781648075e089201d781f98075e0d0201d785488075e09ae01d782228075e092a01d783278075e12ce01d781f78075e07be01d784978075e0f9e01d7807b8075e03ae021780d28085e0346021780d08085e035a021780da8085e036e021785968085e0d0e021782ad8085e0aba021783e68085e050a0217815e8085e0572021785838085e0a460217814f8085e0452021784c18085e0b1e0217810b80a8604f202a1862e80a86110a02a18287813ca03af0cb500ebc10f403af043900ebc11a403af043300ebc10bc03af092f00ebc1f3c03af00f700ebc053403af060100ebc10dc03af043b00ebc112c03af09d700ebc18a403af0a9100ebc24f403af044900ebc111c03af044500ebc110c03af010f00ebc042c03af002b00ebc0e0403af0c4b00ebc028c03af009f00ebc151c03af0bcb00ebc163403af068700ebc2c2c03af028900ebc115c03af028500ebc3064067d002b865a800ae087a002b821c800ae08d2002b8219800ae085e002b849e800ae0886002b8300800ae086e002b821d800ae0896002b84eb800ae185a002b83e6800ae055a002b8548800ae0516002b801b800ae005601d780188075e08c601d782588075e002e01d783358075e12f601d7825b80cfa021f04470087c110c021f00d10087c19940d61) (ReplayFast.packedGroup 3 0x4f807b8013e0276004f822e8013e051a004f821e8013e0872004f82348013e1522004f80638013e0bfe004f83f48013e0882004f84778013e0c52004f82218013e0742004f81528013e0892004f82238013e088a004f815f8013e0ef6004f82318013e03ae004f84ce8013e0546004f810d8013e08a6004f85898013e012a004f80bc8013e136e004f8027802be0c3e00af8057802f6017a0217845c8160203af044900ebc111403af020500ebc083403af051b00ebc25dc03af021b0320404ee0726013b80a0804ee026208028027c32d4009f001b0027c10f4009f04390027c11a4009f0a910027c0d7c009f00c70027c17fc009f07e90027c1804009f04370027c10ec009f04410027c23bc009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6010027c10dc009f043b0027c006c009f00f70027c013c015f00bd0057c0574015f01850057c26dc015d00bd82ad802f60aba00bd809582062015f093d0057c18a4015f061f0057c2024015f04470057c110c015f0b1d0057c30e4015f08190057c0e640edd004f865a8013e0c02004f821b8013e0876004f824a8013e127a004f81af8013e0036) (ReplayFast.packedGroup 1 0x9f0cb50027c1104009f03630027c0d7c009f043d0027c10e4009f0a910027c111c009f))))
def a8 : List (Nat × Nat) := [(7,0x35807101fc0f8072038018009c040018406002c), (21,0xd601c407c030013e08003c01840aa050017807402200f), (39,0x35807101fc0f0072038018009f04001f80f206101800b403a011), (81,0x38811d037016006002f016808003a019), (94,0x1da8d5e17004001e40e4071037014006002d), (99,0xc681c407f030010007e03c81c40c203001780b404001d), (132,0x7100f207103280bc05a014), (135,0x70235787102fc08003f81b80c2054), (150,0xe046af2aa0710238079030815006002f016808003a019), (157,0x8003c81c40ca05001e00c005a00c), (235,0x7101e00ee072033c1800af056029c13e090)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf70014c0b6c005306f30014c2ebc005307c30014c22a4005306170014c10b40053096d0014c00a4156d00b9865a802e6088e00b98026802e60d0a00b98221802e601a200b98219802e6085e00b98300802e6086e00b9821d802e6062600b98441802e60dfe00b983fd802e6120600b981ae802e6059200b983e1802e607f600b982d9802e6085a00b982ff802e60fd200b98150802e605da00b98009802e605a200b9855b802e6097200b984fd802e6115200b98190802e601720303803a82ae200630cb50018c00240063043d0018c10e4006306810018c003c0063004f0018c110c006301670018c11a4006304330018c10bc00630a910018c111c006306010018c10dc0063043b0018c02dc006302ef0018c1bcc006307c30018c10b4006300310181c1f3c060709ad0181c1f340607037b0181c040c060702050181c17fc060709fb0181c18140607038b0181c04e406070a470181c2b04060708270181c05c406070c1d03494081606f6020582218081602ce020581d08081608920205822380816010e020580a6808160212020585338081614760205805180816107a0205835480816097202058387808160e0a020580618081603560bd68018c10cc0063042f0018c1bcc006307c30018c10b4006304430018c0e840063093d0018c28fc0063001b0018c03dc0063083d0018c04ec006300310102c17fc040b02050181c05bc060701790181c2334060705510181c05cc05f30447017cc1d2c05f304b9017cc16f40d4d0205807b8081600360205821780816088a0205821b808160876020580ce808160c0a020581f780816040a02f9817b80be6055e02f9807f80be6020602f9822680be60f9a02f980f580be6040202f980e580be6110e02f9832e80be60e2202f9842280be60fd602f98200812da05ef093d017bc04ec05ef0443017bc059c05ef03a1017bc286c05ef04e5017bc160405ef097f017bc0e6405ef0663017bc125c0edd00318219800c6085e00318379800c60f8600318216800c6147e0031841e800c6003600318223800c6088600318068800c612d20031849e800c6010e003180a6800c6179a00318473800c6006202f7831e80bde047e02f7843680bde06fe02f7844480bde0e9202f7833a80bde078607f28177c32d405df04430177c059c05df03a10177c111c05df00d10177c10cc05df042f0177c25a405df093d0177c111405df06010177c10dc05df043b0177c18b405df062f0177c0b6c05df07cf0177c26b405df07cd0177c0dec05df01030177c0bbc05ef05ff017bc27ec05ef0605017bc0e2c05ef0139017bc291c05ef078b017bc2b0405ef0827017bc06e405ef0177017bc001c05ef0bb7017bc137c0ae102ef808180bbe06f602ef831780bbe0c5a02ef822180bbe02ce02ef81d080bbe088e02ef80a680bbe14ce02ef808480bbe014602ef835480bbe05de02f7843680bde15f602f783a480bde0dca02f7849280bde035a02f780bd80bde1712010e816dc110c05b70167016dc0e8405b70447016dc034405b7093d016dc112405b7001b016dc03dc05b70405016dc187c05b70809016dc199405b7040f016dc167c05b70411016dc049405b70399016dc03040ad900b7865a802de0fae00b78342802de088e00b78221802de01a200b78219802de085e00b78300802de086e00b7821d802de05b600b78189802de110600b7837f802de0ff600b78481802de06ba00b78164802de05da00b78168802de135a00b78173802de0d5200b78177802de0bfe00b78150802de13f600b78010802de064200b7861d802de109e00b7825c802de016e02f7803a82ae205df04470177c1aa405df01030177c0dec05df04430177c059c05df03a10177c25a405df093d0177c04b405df0a670177c0f2c05df0b890177c21b408f102ed822380bb6003602ed84db80bb6054202ed830f80bb604ee05fe8164c32d4059304490164c1a140593035d0164c0fdc059304430164c0e84059304470164c0344059306010164c10dc0593043b0164c047c059301730164c069405930b89058b40a86088e02a1822180a8601a202a1815080b26037202c9816280b26102202c9827780b260cca02c980858282a058b04490162c111c058b00c10162c030c0e6d02a1820280a860c3e02a1822180a8602ce02a181d080a86127a02a1826b80a86089202a1824a80a86171202a182c080a860cca02a181cd80a86073202a181e480a86141202a182a480a8608ba02a1822980a86052a02a1810d831ca04ef0495013bc09dc054301790150c05ec18150277824a809de045a02778356809de0886027780b3809de074202778223809de01a2027785c4809de0b0202778332809de0f02027781cc809de03560a068116c110c045b03930116c0f24045b0a070116c05e40e35004f865a8013e087a004f821c8013e08d2004f82198013e085e004f85488013e088e004f82228013e0886004f83008013e086e004f821d8013e06be004f81b28013e0882004f818b8013e0c52004f84eb8013e0f86004f82168013e018e004f82ff8013e009e022d8482808b6061a022d8057808b60f9e022d84fd808b60c0a022d81c5808b60272022d8114808b60106022d804a808b602e6022d8374808b610d2022d835e8190a0453038b0114c111c0453004d0114c110c045303a10114c12d4045305b30114c285c045302190114c004c045300890114c1cdc042d021982238086608860219855b8086609720219830d8086600ea02198042815c2042f0447010bc12d4042f0443010bc2a24042f0807010bc0e6c187100af849e802be088e00af800d802be01ee00af8461802be180200af830f802be142e00af8468820ca009f0cb50027c10f4009f04390027c11a4009f0a910027c0d7c009f00c70027c17fc009f06010027c10dc009f043b0027c10cc009f042f0027c1104009f09d70027c111c009f004f0057c1f3c015f09ad0057c27ec015f02eb0057c1814015f037b0057c040c015f038b0057c04e4015f0ac10057c1a4c104d) (ReplayFast.packedGroup 4 0x630cb50018c111c006304430018c00240063043d0018c10e4006306810018c003c0063004f0018c0344006304690018c10cc0063042f0018c2a44006304450018c1804006304370018c10ec006303a10018c00c4017307cb005cc013401730117005cc02e405db00290176c1f3c05db02290176c1bcc05db0baf0176c1f0c05db08a90176c2c9405db07a50176c185c05db042d0176c02c405db083d0176c0b4405db05ff0176c27ec05db06050176c0e2c05db01390176c019405db05710176c026405f102d1804380b4614fa04d88114c32d4045304330114c10bc045306010114c10dc0453043b0114c00a4045307cf0114c110c045301670114c0e84045306850114c111c045300d10114c11240453062f0114c0a84045305ff0114c27ec045306050114c04e4045300650114c12d4045300830114c2004045309d70114c20f4045303f70114c10b4045307c30114c0e1c04530b8d0114c22fc045301230114c05dc1655008385028020e0452008383e1810b200cb04470032c0194010700830168c05cc05a30a21045440a860c5e02a1831680a86088e02a1802680a86088602a180b380a86074202a1806880a86127a02a1822280a86010e02a181fd80a8614f602a180a680a860eda02a1853e80a8611ca02a1857880a86035a02a1837282492005301170014c111c0053004d0014c110c005300d10014c24f40053))
def a9 : List (Nat × Nat) := [(20,0xd5e5d00e202000fe079038818406002d010007c03a011), (24,0x35807101fc0f8072038018009c04001e40c2030), (39,0xd601c407f03e01e00e4070030010007e03080c005a01d), (50,0x38811d04001fc0f207103080a403e01d), (65,0xe046af2e8155038811c07002000f206803080f806002d014808003e01d), (87,0x1c08d5e5540e20380100079038818407c02d010007c03a011), (91,0xc681c407f03e01e00e4060027c13808003f81e40e006101800b404001d), (258,0xd5e57e0e202000fe079038816006002f016808003a019), (267,0x3811abc38817808e02000f2061010007c03a00c), (268,0x15f8aa81c4034017807c03801800a404802000f8074014004), (276,0x38118d03880fe070030010007f03c81c40c2030016808003e01d), (278,0x38808003f81e40ca05801780b403a011), (315,0xe80702357955038808003f81e40c205801780b403a011), (336,0x1c08d5e5d00e202000fe079038818406002f016808003e01d), (354,0xe205e40f6030016808003a00c), (356,0x71023a0fe078030010007f03c81c00c2020), (360,0x55401d80c005e02d010007c03a00f), (365,0x702357871010007f03c81c40c2030016808003a011), (375,0xe046340e2030013e08003f81e40e206101800b404001d), (379,0x7030e205e01c808003f81e40e205802800c005a00c), (380,0xaa81c4096047006002d010007401e006)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1670018c0e84006306a10018c111c0063060f0018c10d4006304310018c00ac006300e10018c03dc006300f10018c03ac006300310099c10e40267060d0099c18240267011f0099c04cc0293013500a4c10bc0293046d00a4c052402e7046f00b9c265c02e707df00b9c1bec02e70b7f00b9c188c02e70c2300b9c2ebc02e7059300b9c06e409a90149865a805260996014983148052608820149809a805260886014980b380526074201498223805260c1e0149821a805260862014981248052608d601498497805260fbe0149837d8052616fe014986118052614f6014980dc8164a026b0443009ac059c026b03a1009ac132c026b0447009ac277c026b07cb009ac045c026b04b5009ac2ebc026b0c23009ac1354026b01b902c9404ce196a0133808f804ce00620133821c804ce0c1601338307804ce0266013580a4804d2023f0447008fc110c023f04cb008fc18a4023f0441008fc0344023f03a1008fc1124023f03f7008fc047c02e7017300d2c06941951014983eb805260892014981fb80526088a0149821a80526085e014982368052608de0149810a8052612fa014984c780526133a014982048052604b20149835182c32026b04cb009ac18a4026b0441009ac110c026b0167009ac111c026b09df009ac1f3c026b010b009ac076c026b037b009ac040c026b0095009ac223c026b02bf009ac26e4026b0993009ac0f24026b02ad009ac2364026b00470312404ce099601338314804ce08820133849e804ce089201338223804ce088601338124804ce029a01338099804d600ba013585c4804d602e60135845a804d603720135806182f5a02670cb50099c1124026704450099c183c026704350099c042c0267046d0099c11ac02670a8b0099c09d40267092f0099c3064026709ab0099c0b2c0267021d0099c20fc026701eb0099c0804026701fb0099c081c0b15010b83e78042e135a07cc804ac110c012b03a1004ac25a4012b093d004ac0dec012b0103004ac013c012b005d004ac0f2c012b0b89004ac042c012b058d041140176088e005d82218017601a2005d8311801760e5e06d48027c0dec009f04470027c110c009f00d10027c24f4009f04490027c0794009f05e30027c0e8c009f01110027c030c009f072f0408400c6196a00318234800c60dfa0031854a800c6086600318124800c60c0e0031849781812005706a10015c111c005704430015c310400570c2b0015c06e4005700f90015c03ec00570bc503124003e196a000f80048003e088e000f82218003e0c02000f821b8003e0876000f824a8003e087a000f821c8003e08d2000f83408003e1522000f82198003e085e000f8007800ae009e002b8068800ae0062002b81ad800ae14da002b8225800ae062a002b8314800ae13ae002b8477800ae0f86002b8216800ae0056005d818480176009a005d808b8017607f6005d82ff8017600b6005d81698017613f6005d830280176073a005d81c5801760d56005d80a080176026a005d8009801760432005d83878017617ba05b28009c110c0027039d0009c24f4002704470009c111400270013002ec022400bb06e1002ec02c40de1005b808b8016e088e005b80268016e0886005b80688016e127a005b82248016e0036005b807b8016e11a2005b84618016e0fb6005b84198016e0be2005b82108016e0da6005b8060822ea00570cb50015c1804005704370015c10ec0057043d0015c10e4005704690015c10cc0057042f0015c112c005709d70015c18a4005702dd0015c0d840057035b0015c2a44005704470015c110c0057002b002dc17fc00b7005b002ec0b4c00bb09ad002ec27ec00bb02e9002ec181400bb039f002ec0e2c00bb08e9002ec2b0400bb005d004ac0204012b0093004ac1a4c012b074b004ac1af4012b061502714016e196a005b821e8016e0872005b82348016e06b6005b80158016e0bfe005b83eb8016e0c02005b821b8016e0876005b82198016e085e005b82258016e13ae005b81b08016e088e005b82218016e01a2005b849e8016e0892005b82228016e0036005b80998016e00b60095804a8052602ba014980d2805260fa2014985898052607fe0149858a805260c0a014980a480c0e0cde0303835280c0e067e0303808a80c0e18ee04628099c32d40267001b0099c18a40267043d0099c10e402670a910099c1804026704370099c10ec026701330181c0e8c0607010b0505404ce196a0133821e804ce087201338548804ce0c020133821b804ce087601338234804ce086601338217804ce13ae01338176804ce088e013384db804ce0c5201338332804ce0be201338087804ce17c60133809981f3205db00f70176c006c05db01a10176c06ac05db08cd0176c0be40aa10133865a804ce01ee0133800d804ce051a013383eb804ce054a0133821e804ce087201338548804ce127a01338224804ce088e01338300804ce086e0133821d804ce057e013380a5804ce0292013380a3804ce0efe01338231804ce10320133858a804ce0726013380eb804ce100601338092804ce133a0133809980bb60b3202ed811780bb6160a0b268015c32d4005706010015c10dc0057043b0015c10f4005704390015c11a4005704330015c10bc0057044b0015c275c005706290015c0c54005704470015c110c005700d10015c2a44005700870015c05340057002b0176c0b4c05db09ad0176c0ba405db037b0176c2f3c05db00b90176c042c05db00fd0176c028c00430cb50010c0dec0043093d0010c111c004304430010c1804004304370010c10ec004306a90010c151c004300210176c2aec05db04b90176c1d5c05db00790176c0284124900b98221802e6021e00b982f8802e6034605908015c32d40057014d0015c111c005700870015c1804005704370015c10ec0057043d0015c10e4005704690015c10cc0057042f0015c112c005709d70015c18a4005704430015c034400570a910015c24f4005700f70015c239c0057063d0015c00ac017307d3005cc06ac021d) (ReplayFast.packedGroup 3 0x1338314804ce088201338221804ce02ce013381d0804ce12d20133849e804ce13be01338085804ce06f60133804a804ce1372013381c9804ce07920133823c8164a00630cb50018c132c006306290018c1104006306a10018c1124006304470018c110c0063060f0018c10d4006304310018c00c4026700670099c01bc0267006d0099c04cc029309b100a4c2a7c029302fd00a4c24bc0293099700a4c10bc0293046b00a4c1cec08dd0133865a804ce053601338224804ce088e01338222804ce088601338307804ce086a013383eb804ce134a01338085804ce171601338171804ce085e01338497804ce132e01338235804ce0e76046e8018c32d4006304cb0018c18a4006304410018c110c0063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1738306805ce0c1601738304805ce029201738237805ce12fa017384c7805ce08120173812c805ce0bd201738351805ce0462017384bb805ce041a099c80a4c111c0293044300a4c0344029304cb00a4c18a40293044b00a4c059c029303a100a4c24f40293008700a4c27640293024f00a4c239402930b8900a4c3154029301ab056b404ce0996) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1738225805ce023e0173801a805ce088201738224805ce07ee01738223805ce088a01738307805ce0532017383eb805ce026601738217805ce086601738234805ce0872) (ReplayFast.packedGroup 0 0x5ce196a01738265805ce0c52))))))
def a10 : List (Nat × Nat) := [(7,0x1ac03880fe07c03901c00c004e02000c2030), (9,0xe201b00d005e01f00c005a029010007c03a00b), (16,0xe045d02aa07102380c004881b80c205c02d00c005e02d011008003a019), (21,0x1ac43880f007002000fe079030814004001d), (24,0x1ac43880fe07e83c01c80e0060027010007903080c005801d), (39,0x1ac438811c07001fc0f2061010007403200c), (45,0xe046af2aa071010007f038818406002d010007c03a011), (46,0xd621c403f81e40e206e030815003a019), (74,0x6b12aa07102380e003f81e40e206e030808003a019), (92,0x3811abc38808003f81b80c205a02a0080032014), (133,0xba01c4060027c030010), (143,0xd621c408e83f81fa0c004001e40c2020), (153,0x358974038811c07f038018009f04001e40e2061016808003a010), (154,0x358974038811c04f02000fe079038818404001d), (164,0xd621c409703e010007f038818406002f016807803a010), (185,0x35887101fc0fd07c03901c00c004f82000e20610270130090030016808003a010), (374,0x155038817f08e01c40c2030016808003a011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318219800c6085e0031852e800c607ee00318222800c6055600318077800c601ca0031807a800c608ae00318231800c60676003184be800c60062012b8182804ae1766012b85cb804ae0cce012b841b804ae133e012b839682c320063097d0018c09d40063099d0018c263c0063020b0018c20fc0ff10005865a80016088e000582218001601a2000580b38001607420005830080016086e0005821d8001611020005824a8001608ce0005822480016029a0005839d80016173e0005818f80016060a000581ef800160062000583da80016000a012b80dc804ae030a012b85db830ca000b0cb50002c110c000b03a10002c0534000b01670002c1ed4000b04490002c111c000b073b0002c0c7c000b06010002c10dc000b043b0002c19cc000b043d0002c10e4000b04690002c10cc000b042f0002c2974000b00d10002c2204000b097f0002c1254000b04670002c1114000b01630002c3154000b0c270002c0684000b01b70002c18f4000b06870002c1574000b00050095c0a140257012b00f0c0cec03c305af03bc400c6196a00318339800c6089200318222800c60c020031821b800c601de00318072800c601ea0031822b800c608c60031819d800c615160031860c800c6107e003180f0800c603e2003181038162a001f0cb50007c0024001f04450007c110c001f060f0007c10d4001f04310007c003c006304cb0018c1a44006306a10018c18a40063044b0018c1104006301670018c00c403d707c700f5c1f2403d7011900f5c0a6c03d70a7900f5c2ef403d707d700f5c269403d70b8b00f5c1bdc03d7028d00f5c040c03d701a500f5c11b403d701db00f5c0bcc03d709fb00f5c11ac03d70bdf05234076e088e01db82218076e099601db83148076e088201db80688076e02ce01db81d08076e0d4201db849e8076e010e01db84ec8076e11ca01db84f38076e03560ace80d2c10bc034b044900d2c111c034b044300d2c10d4034b092f00d2c265c034b046b00d2c1cec08dd0119865a804660f92011983e380466088e011982218046609960119831480466088201198068804660896011980b380466074201198496804660d420119834880466127a0119830780466086a0119801a8046602ae0119808c80696054a01a580a48069601ee01a5807880696059a01a5817a8069602e601a581798069613f601a5823580696104a01a585ef806960bba01a58641806960b2601a580d58279a02e70cb500b9c111c02e7044300b9c034402e7016700b9c0e8402e706a100b9c24f402e7044500b9c183c02e7043500b9c021c02e7088900b9c239402e70c2900b9c1a5c02e701ab05694052609960149831480526088201498221805260896014980b380526074201498348805260292017384f0805ce00da017381e5805ce17120173851a805ce030a017384dc805ce02820bf880a4c111c0293044300a4c034402930bb700a4c051c029301b7060640466196a011983e480466085e01198265804660c52011982208046608960119822480466088e01198221804660c1e0119821a8046605e20119803780466059a0119849780466132e01198235804660e76046e8037c132c00df06290037c110400df044b0037c25a400df093d0037c111400df04430037c03dc00df00670037c2c6400df01390037c01b400df03cb0037c2e2400df00fb0037c237400df01830037c26e400df05730037c0ea40f15006d8223801b60886006d8265801b60c52006d8220801b601a2006d8225801b602ce006d81d0801b60c46006d8036801be0792006f82c9801be0b3e006f80dc801be178a07d48036c132c00db06290036c110400db07b30036c1a3c00db068d0036c26e40921006782238019e0886006780688019e0996006783148019e0896006780b38019e0742006783d98019e029a006785ea8019e0f6a006786088019e17120067862a8019e1866006783118019e0362006780da8019e12d607f48018c32d4006304470018c110c0063000f0018c132c006306290018c1104006300d10018c112c006301670018c0e84006300090018c24b4006306a10018c1ecc006306910018c1a3c0063068d0018c183c006304350018c10c4006300310033c052400cf00670036c01bc00db006d008cc013402330173008cc0bfc023309b1008cc2a7c023307c5008cc27ec0233046b008cc04e402330bdf008cc2e2402330593008cc291c02330623008cc26e4023301190248405ce196a0173814d805ce088e01738221805ce099601738314805ce088201738068805ce02ce017381d0805ce0f6601738348805ce0d1e01738346805ce088a01738307805ce086a01738218805ce0fae017384d2805ce0216017385c5805ce154201738217805ce08de017384fd805ce08d60173809c805ce17be017385c4805ce0b2601738523805ce0c46017384dc805ce023204908026c110c009b04cb0026c18a4009b044b0026c059c009b03a10026c24f4009b04470026c021c009b004d00b9c276402e7024f00b9c239402e700a900b9c2e2415ad0149865a8052600120149800780526125a01498265805260c520149822580526006201498152805260886014981d08052608820149835080526088e01498222805260c1e0149821a8052608620149801a8052602ae0149801580526023e014980708052601ee014980788052601d6014980b980526099e0149821780526009a0149823780526029201a584df806960f8a01a584fd80696022e01a5823580696104a01a585d780696027201a582b880696016208a880a4c0a940293069100a4c132c0293044700a4c11140293044300a4c10c40293014900d2c27ec034b046b00d2c2094034b013900d2c2f7c034b0c4500d2c2a14034b039b036440526099601498223805260fbe0149837d805260c46014983b180526175e04d48026c110c009b04cb0026c18a4009b044b0026c059c009b03a10026c24f4009b04470026c1114009b00870026c2224009b01490026c2394009b06970026c01340ed9) (ReplayFast.packedGroup 3 0x582338001606b200058004800161102000584bf800160cee000581ab80016088e000582218001601a20005817d8001606a6000581aa80016089200058002800c606660031849d800c60fd20031810a800c6027200318018804ae01ea012b80dc804ae02de012b80c2804ae02ee012b85db804ae0aba012b84e8804ae192e012b815f804ae002e012b8384804ae0aa2012b814f804ae051604c0807ac04e401eb0447007ac110c01eb00d1007ac25fc01eb0629007ac059c01eb03a1007ac164c01eb0ae3007ac198c01eb0399007ac1ea401eb07ff007ac06dc01eb0bb70500400c6196a00318224800c6042a003183f4800c60c020031821b800c6087600318339800c6087a0031821c800c608d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43d0002c10e4000b04690002c10cc000b042f0002c0d64000b00090002c0d4c000b03550002c1124000b04470002c110c000b032d0002c0014006305ab0018c2a540063092f0018c1cec0c090005865a80016001e00058196800160c020005821b8001608760005833980016087a0005821c8001608d20005821980016085e0005852e80016092a) (ReplayFast.packedGroup 0 0x2c32d4000b000f0002c19cc000b))))
def a11 : List (Nat × Nat) := [(2,0x7101fc0f8072038018009c04000c0058020), (7,0x3880fe07c03901c00c004e02000c2030), (38,0x6b10e203e010007f038818406002f016807803a010), (51,0x358871025c0f804001fc0e206102800c005e020), (54,0x35887101fc0f804001c40d006102a0140060020), (55,0xd626362e8871025c0fe07c02000e206101800b0040011), (122,0x7030e205e01fc0f804001fc0f20720388140060029), (140,0x6b10e203f81f00f0070030013808003080c004001c), (164,0x1ac43880fe07c02000e206102800c005a020), (185,0xd625d10e204b81e00c9060024410007f03c80c005e02d), (210,0x31b17443880ad04881fc0f2071), (237,0xd621c407f03c01c008003c81840b003001780b403c010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4430089c044c03270c0b00c9c1744032700a100c9c0294032708eb00c9c312418dd011382218044e0126011380928044e019a011386328044e0c3e011382f88044e1872011382bb8044e0226019381cd8064e114e0c6e8053c32d4014f04410053c18a4014f04cb0053c1114014f06010053c10dc014f02ab0053c03cc014f00ed0053c038c014f03410053c115c014f04630053c099c014f0c930053c09bc014f025f0053c2604014f0c8f0053c0734014f08410053c20dc014f023b0053c145c014f0abd059d4023e196a008f82208023e0c52008f82658023e087a008f821c8023e08d2008f82198023e085e008f85348023e052e008f83008023e086e008f821d8023e1532008f85798023e011e00a784cd8029e0eee0a868047c32d4011f04430047c1104011f06290047c132c011f043d0047c10e4011f04690047c2a64011f04330047c2bcc011f00730047c21cc011f03170047c10bc011f07c30047c10b4011f0a690047c1804011f04370047c10ec011f04950047c28c4011f008f0053c05d4014f01770053c05ec014f0bdb0053c2864014f096f0053c3294014f09c906374023e196a008f83008023e086e008f821d8023e092a008f82208023e0c52008f82658023e087a008f821c8023e08d2008f82198023e085e008f85188023e0886008f854c8023e15e6008f80398023e088a008f80478029e136600a7809b8029e0dd200a784518029e100a00a780428029e014e01938470831ba011f0cb50047c1804011f04370047c10ec011f04950047c1104011f06290047c132c011f043d0047c10e4011f04690047c10cc011f042f0047c28c4011f0a990047c21cc011f06070047c2bcc011f0a690047c23bc011f04470047c110c011f00090047c0584011f04570047c31b4011f03670047c303c011f06c30047c064c011f01970047c190c011f008f06524058601da06488004c110c00130a990004c10cc00130af30004c01cc001308730004c0a9c0013042f0004c01fc0013009f0004c21a400130a190004c25bc00130a4b043740016196a0005849e80016088e00058221800160c020005821b8001608760005824a800160012000580078001606aa000581a98001608ce00058440800160ce6000581ac800160742000580b38001612fe0005821e80016087200058234800160866000582178001614ba00058002805860036016182d58058600a2016180b080786066601e184fd807860c0a01e181c58078617be01e182c98078602ba01e180d480786035601e184348320a02c30cb500b0c014402c3067300b0c10f402c3043900b0c11a402c3043300b0c10bc02c305ab00b0c111c02c3044300b0c034402c3016700b0c0e8402c3093d00b0c180402c3043700b0c10ec02c3008700b0c2e7c02c308e500b0c0c1402c3010b00b0c058403c301b900f0c05ec03c30bb700f0c2314103d0161865a805860886016181d08058602ce0161849e80586088e016180438058611ca0161833980586087a0161821c8058608d2016182198058601a20161830080586086e0161821d805860ba60161819d8058602ba016180d580586035a01618568805861112081e80aec111c02bb044300aec034402bb088100aec25fc02bb049500aec119c02bb0bb700aec09640ee10051865a801460ce60051821e8014608720051823480146086600518217801460b560051822480146088e0051822180146065a0051854a80146125e0051839d8181200370cb5000dc0a6c00370469000dc10cc0037042f000dc11140037028d000dc1efc00370907000dc1f5c13490005865a800160c020005821b80016087600058007800160ce60005821e80016087200058234800160866000582178001614ba0005824a8001608ce000581ac800160012000584408001612fe0005833b8001606ae000582218001606aa000580b38001607420005817d8001606a60005849e80016088e000580028006e0036005182d58014600a2015d81998057613f6015d8302805760716015d809c8057617be015d8288805760b26015d812c805760352015d80d58057610d20c828028c32d400a303110028c19cc00a3043d0028c10e400a304690028c10cc00a3042f0028c1f0c00a3042d0028c111c00a304430028c034400a301670028c24f400a306010028c10dc00a3043b0028c021c00a3014d0028c2e7c00a303050028c042c00a302050028c227400a3005100aec062c091d001b865a8006e0ce6001b821e8006e0872001b82348006e0866001b82178006e088e001b82218006e06b2001b80688006e0c02001b821b8006e0876001b84408006e12fe001b80b38006e092a001b82338006e127a001b82248006e0036015d80f0805760666015d810e805760276015d83318057604ea015d85db805760afe015d864b805760182015d80618057602ba016180b081d3204eb01ab013ac06dc04eb0b130619409661102025984bf80966092a02598233809660cc602598223809660886025980688096602ce025985db809660daa025982bf80966075a025981d88242a043b001b010ec10ec043b0881010ec25fc043b0443010ec059c043b03a1010ec19cc043b0495010ec119c043b0449010ec03bc043b00e5010ec115c043b0463010ec25f4043b0215010ec25dc043b02b7010ec125c043b021d012cc0e4c04b30593012cc05e40e51021d82248087612fa021d810a8087612ee021d815b808761102021d84bf80876092a021d823380876088e021d822f808760cc6021d840f8087603d6021d80d582c4a042b021b010ac09b4042b02790416407ae088e01eb8221807ae01a201eb80b3807ae089201eb85db807ae0afe01eb822a807ae058e01eb810d807ae04da082c80f0c006c03c3044700f0c110c03c300d100f0c04ac03c30bd700f0c0b140061012b8223804ae010e012b800d804ae0356012b80d6804ae0e72012b8503804ae08e609e48018c111c006300870018c110c006300d10018c0e84006304490018c2f5c00630c530018c030c0e69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4370054c10ec015304950054c1104015306290054c132c0153043d0054c10e4015304690054c10cc0153042f0054c28c401530a690054c23bc015302df0054c110c015303a10054c1124015303f50054c25a40153093d0054c1114015301130054c0f2c015300fb0054c2514015300b50054c02cc015301930054c0284015300a50054c027c015301270054c02a4039b0c4900e6c2ed4039b0b6300e6c15cc039b05d100e6c0bac039b045700e6c0acc039b03a900e6c1f9c039b03d500e6c23fc08ed019382238064e010e019384398064e12d20193849e8064e08e60193836b8064e0972019384368064e0032019381c1819d2022704470089c021c022708730089c125402270a310089c24f40227) (ReplayFast.packedGroup 2 0x14f0cb50053c1804014f04370053c10ec014f04950053c1104014f08ef0053c29a4014f00050053c023c014f00fb0053c2e14014f03250053c18a4014f064f0053c02a4014f0c0f0053c029c0e0100fb80ca803ee032e0c0a8054c32d4015304470054c021c015308730054c18040153))))
def a12 : List (Nat × Nat) := [(2,0x1c407f03e01c80e00600270100030), (4,0xed46af31a155038817808883c410007903200c0058011), (13,0xcbc1c40600270042011), (24,0x1c0c38817e0bc03f810007f03c81c406002f016808003a00c), (40,0x1c407003000fe0790388180058010), (71,0x7101fc0f1060027410007e03c818406002c), (83,0x7102f00fe07c03c41c80e006002000fc07903080c005e011), (84,0x38817807f030013a08003f01e40c205001800bc05a011), (125,0x3a01bb4aa81c40be80bc05a011), (137,0x7403811abcba05540e205e013a08003c81840a805001800bc05a011), (149,0xba01c40bf80f806002f016808003a011), (174,0x35787102fc178072038010007f03c81c40c8060), (176,0x2aa04400c204d01780a4040011), (201,0x5d02aa071025c07402a80e006002f0168098024011), (245,0xeac72d0e205f81fa0ee067833415e08003f81e40e206e), (266,0x3f41dc0eb06783341760af), (300,0x35787102fc17807002000fe07903881900c0059), (314,0x38185fc0fe07903901c40c805001d80c005a00c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103012dc002c04b70a1b012dc144404b70733012dc25fc04b707b90268401260c520049843a801260886004985c48012602ce004982238012601a20049831180126006a004984ef801260082004986378012609920049801980126034e0049830e801260d8e0049802482b92008304430020c2e24008306230020c1a44008301670020c111c008300d10020c0e84008301030020c22dc00830a510020c0f2400830c430020c1e3c008301a30020c06d4008307550020c15dc00830041012dc000410fd0251865a809460886025185c480946051a025182238094601a2025181d0809460892025180028094607ea0251830080946086e0251821d8094609960251821e8094608720251823480946086602518217809461376025181258094615e6025183028094604a2025b80198096e17c2025b804b8096e014a025b80908096e0322025b80d38096e16c20b468128c32d404a3028d0128c132c04a3043d0128c10e404a304690128c10cc04a3042f0128c26ec04a306010128c10dc04a3043b0128c110c04a30b890128c199404a301670128c111c04a300d10128c0e8404a30c6f0128c1f2c04a301030128c22dc04a305110128c0e6c04a302c30128c0ae404a307a30128c113404a302110128c104404a306890128c062c0be10211865a80846088a021181f7808460892021181fa8084609ae0211830080846086e021181558084601da021180718084608ae02118231808461926021184c0808461086021185f98084605e2021186578084607b60211812d808460c7e021180ff8084607da021184fc80846042202518109809460b1608368125c0a34049709bb0125c110c04970b890125c111c049700d10125c01cc049700a70125c31bc049700330125c2f84049700850125c25bc199500a782218029e02ce00a782238029e01a200a784b48029e020600a780058029e116e00a7861f8029e07360c028050c32d4014300050050c0a5c014304490050c1804014304370050c10ec0143035f0050c1104014306290050c132c0143043d0050c10e4014304690050c10cc0143042f0050c023c014300a70050c266c014302d70050c2a1c01430a790050c0284049703390125c2624049707e90125c251c0497021f0125c181404970a270125c0e2c049703410125c256c049702510125c0bc4049702b90125c098c049709650125c25dc04970be10125c086c0497028b026140286196a00a18220802860c5200a1826580286087a00a1821c80286000a00a1814b80286014e00a1854380286020600a182218028608d200a1821980286085e00a184cd80286008600a1853c8028605ae00a1853480286074200a1830080286086e00a1821d80286007600a180508092e02e2024b80ba8092e0be6024b849182f8200770443001dc010c00770a79001dc132c0077043d001dc10dc0077043b001dc0da4007702ab001dc09440077024b001dc113400770463001dc2b1c0077003b0179c131c05e708fd0179c048417c100a1865a80286014e00a1816b80286088200a18314802860c0200a1821b80286087600a1826580286087a00a1821c8028608d200a1821980286085e00a1800280286133600a1853480286052e00a18543802860eee00a1819280286044600a1804780286088e00a1804380286020600a184958028614f200a183f780286088a00a1822180286052600a180598028602d600a1817180286057200a1817880286057e00a184c080286082600a1823180286014202f3805280bce007602f382f982f8205e307f70178c14940a0102e3853c80b8e088602e381d080b8e143e02e384b280b8e105205f08149c040c052700430149c0a64052704410149c18a4052704cb0149c0e840527043b0149c12540527064f0149c27140527080d0149c22dc052705110149c285c052707010149c0e6c052702b90149c23cc0527054d0149c1fdc052702950149c018c052709810149c1bd405270ac302314029e196a00a780028029e011e00a782208029e0c5200a782658029e087a00a7821c8029e08d200a782198029e085e00a785348029e088600a781d08029e127a00a782238029e0c0200a7821b8029e087600a7824a8029e146200a7805380a4e0672029384c480a4e0fd2029384a380a4e0c0a029380ca80a4e043a029380b780a4e02ee029380bc82d9a043b0cb5010ec1104043b0629010ec132c043b043d010ec10e4043b0469010ec10cc043b0605010ec0e2c043b0601010ec10dc043b043b010ec1254043b042f010ec28c4043b028d010ec29a4043b0443010ec0e84043b0447010ec1114043b01cd010ec0a4c043b09a7010ec31bc043b0905010ec0784043b021d0171c02d405c700b30171c0b3405c700970171c026405c707590171c25bc139d02cd822380b36172202cd842f80b360ce202cd803f80b360a8a02cd838c80b36003204f0810ec32d4043b01e1010ec1104043b0629010ec132c043b043d010ec10e4043b0469010ec10cc043b042f010ec0a4c043b0c6f010ec1fa4043b0601010ec10dc043b043b010ec1254043b0a31010ec0a34043b02a5010ec29a4043b0443010ec0e84043b0449010ec111c043b0445010ec2dcc043b09c5010ec0d04043b0a17010ec0874059b04630166c31d4059b04570166c007c059b023b0166c025c059b00990166c2d941671023b83f4808ee051a023b8152808ee0892023b8223808ee088a023b8221808ee1722023b85ad808ee0ce2023b803f81512043b0c1f010ec01840e8501e1865a80786088201e1831480786099601e1830080786086e01e180798078601da01e1807180786068201e1822b8078618ea046280e6c32d4039b044100e6c18a4039b04cb00e6c10f4039b043900e6c11a4039b043300e6c0bac039b0a6b03aa406560fd20195849e80656088e01958221806560096019580408065601260b668053c32d4014f00050053c023c014f04410053c29a4014f06010053c10dc014f043b0053c23bc014f04950053c029c032b017900cac05ec1815) (ReplayFast.packedGroup 4 0x126196a004980508012604a2004983148012610ea0049837980126051a004982218012602ce0049800280126088e00498222801260c020049821b801260f86004982168012600920211821e808460872021182348084608660211812d80846147e0211804380846107a021185c2808460c0a0211810880bce022e02f385f480bce006602f380fe80bce0d5e02f383e680bce0c3202f383d380bce08c602f3815f80bce17ee02f3822b80bce16a602f3822680bce195602f3813780bce04ce02f3859d82cd204230cb50108c10f4042304390108c11a4042304330108c1804042304370108c0014042302510108c18a4042308750108c096c042306f30108c1f0c0423042d0108c28fc0423083d0108c2e14042306050108c111c042300870108c110c042301670108c0344042303a10108c24f404230c6f0108c1f2c042301030108c22dc042305110108c0e6c042303990108c0b0c042302b90108c299c042302110179c0a2c05e707e50179c198405e704b90179c00640a89028b85da80a2e012206be8108c32d40423043d0108c1804042300f30108c08440899025b83798096e0f86025b82168096e0886025b80b38096e15e6025b83038096e18da025b822b8096e01da025b812d80a2e18de028b808b80a2e0066028b839e80a2e0c32028b85bb80a2e06f2083c812dc110c04b70073012dc059c04b703a1012dc111c04b7))
def a13 : List (Nat × Nat) := [(29,0x1c08cba1c407f03c41c00d104882000c205801c00bc03e019), (32,0x3819ac4aa81c40bc04b810007f03c81c00c20300178080032011), (36,0x5d00e205e01fc0f807883901c00c004001e40e006101800bc040011), (80,0xe203f81f00e4070030010007e03c81c00c2030), (83,0x70235787102f008003f81e40c20290130080032011), (202,0x155038811907882bc07003001680a4040011), (230,0x1c40bc04601fc0c0054026012008003f01e40c2020), (240,0x7101fc0ee06002bc13a09903f01840a2011), (270,0x1c40bc04601fc0ee070030015e0a804e82000fc07903080c005a011), (285,0x2aa07102580cf064830015e09902800e006002d014808002200c), (293,0x3811abcba01c40bc03f81f009d04001fc0f206101800bc052011), (296,0x38107102f00fe07c03c41c80e006002000fe07903080c005e011), (325,0x5001d80c005e02d012008002200b), (329,0x1a1cba017807f03c41c80e006802c013a09804882000fc07903b018407c037017808003e019), (358,0x155038812c02800c005a029013008003e011), (369,0x1c08d5e1c40bc02000f2068030815803e019), (376,0xfe07c03c41dc0e807003401800b0)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4490193c31bc064f01170193c0c9c06a70a3f01a9c20f406a7035301adc10e406b7046901adc17fc06b7032b01adc0c6406b7038b01adc293c06b7056501adc204406b709cd01adc030406b7018901adc25fc06b704a501adc1e1406b7008501adc026406b705d105f540d4e022e0353831480d4e10ea0353822180d4e02ce0353822380d4e01a2035381d080d4e127a0353822480d4e087a0353834880d4e0992035380d380d4e0356035380da80d4e17d6035384f580d4e0032035382e880d4e0722035384b980d4e0c120353850480d4e05460353805f80d4e057a0353843580d4e0b360353822f80d4e0c160353822a80d4e13020353813c820b2065704330195c17fc06570947030240c9e196a0327863780c9e022e032783e680c9e0886032780b380c9e088e0327806880c9e088a0327830780c9e15320327857a80c9e08d2032785b980c9e08720327830680c9e087a032780ab80c9e13be0327826480c9e034e032780da80c9e17d6032784f580c9e12de0327830480c9e01620327863680c9e0e2a0327819580c9e064e035384c0831d201270cb50049c110c01270b890049c059c012704470049c0344012703a10049c1124012703f50049c24f4012706010049c10dc0127043b0049c132c0127043d0049c10e4012704690049c10cc01270a990049c17fc012709890049c251c012706050049c293c012703530049c040c0127000b0049c22dc012707550049c30fc0127039b0049c02040127009301adc047406b7018f01adc068c06b703a501adc02e406b70b61062340d4e196a0353830080d4e09960353821e80d4e0886035380b380d4e08720353823480d4e0866035384a380d4e0c0a035385b980d4e089a035381c580d4e086e0353821d80d4e0c5e035385c480d4e07420353822480d4e07ea0353849e80d4e18de035383e680d4e025e035380d380d4e03560353818c80d4e183e0353841e80d4e08c60353821680d4e18ea035383e180d4e08ae035381c481372025f0cb50097c110c025f0a4f0097c1804025f04370097c10ec025f0b890097c1994025f01670097c111c025f00d10097c2f14025f08110097c0c0c025f061f0097c0624025f08750097c1444025f012f032140c660fd20319849e80c66088e0319822180c660342031980d480c6603560b668181c32d4060704430181c2e24060704470181c0344060703a10181c1804060704370181c10ec06070bc50181c17c4060705f70181c048415ed0049865a80126051a00498221801260142004980b380126088e00498068801260892004980028012607ea0049849e801260c1e0049821a8012608620049802480c0e0372030380bc80c0e02f60303846280c0e06060319853c80c6613760319803880c66085e0319821980c6608d20319821c80c66087a0319826580c660c520319818980c6613b60319804380c66030e031982e880c6608e60319824680c66087e0319814480c66003e0319800880c660c120319825c80c6604be031983e280c660f620b288189c110c062701670189c111c062700730189c1ee4062708a3034b40c0e196a0303822180c0e02ce030380dc80c0e05fe030380bd80c0e02f2030380ba80c0e088e0303806880c0e0892030381fa80c0e127a0303826b80c0e088a0303830780c0e086a0303817980c0e03020303821780c0e08660303823480c0e08720303821e80c0e0c160303826580c0e04920303818080c0e091a030384c080c0e0c520303823580c0e010e030382e880c0e08e60303800f80c0e00220303843a80c0e0c120303825c80c0e048e0303812f80c0e0f8a0303861080c0e03ea03038633825ea03030cb500c0c05d4030301b900c0c05ec030302f300c0c110c0303016700c0c0bfc0303044700c0c2f140303017900c0c060c0303017100c0c0604060700d10181c0e84060702970181c24f4060704450181c1804060704370181c10ec060702510181c31bc060707cb0181c28bc060701030181c0bd4060706f30181c18a4060707c30181c21d40607042d0181c20f4060703030189c021c062705d10189c11cc0627063d0189c12e4062707890189c1afc062700b10189c0e5c06270399046c40c0e196a0303822180c0e0c020303857980c0e08660303823480c0e08720303821e80c0e0c16030384a180c0e05fa030385a980c0e0c1a0303830480c0e18da0303818c80c0e04ce02fa817fc04540bc102fb822480bee03ea02fb83eb80bee088a02fb822180bee18b202fa817ec03b4182902fb822480bee07ea02fb864980bee04be02fb865080bee13f202fb820480bee108202fb8597828da05eb0cb5017ac110c05eb0601017ac10dc05eb043b017ac132c05eb05fd017ac10f405eb0439017ac11a405eb0953017ac10cc05eb003f057940bce088602f3801980bce13c60bac801fc1114007f03ef001fc11cc007f093d001fc111c007f0087001fc1744007f02a5001fc0a14007f025b001fc21b4007f04b9001fc15b4007f083d001fc00fc05e7042d0179c27740f85025b81538096e051a025b85478096e0dae025b814f82aca04a3017b0128c05dc04a301750128c110c04a300730128c2f6c04a3096f0128c288c18dd0049865a80126051a0049805080126000a0049830780126086a004982188012604a2004980248096e14f2025b84dd8096e00e2025b82178096e0866025b82348096e0872025b821e8096e097a025b84ed8096e0422025b80d68096e00ae025b85948096e134e07c48108c110c04230b890108c188c042306910108c059c042304470108c2f14042307750108c0f2407290049865a80126014200498128801260c52004982238012608860049806880126000a0049830780126086a004982188012610ea0049802480846085e021182198084608d20211821c80846087a0211801a8084606020211825380846010e0211802b808461652021184d3808460f8a02118019808460bbe04ba802bc111c00af0443002bc034400af0473002bc015c042300190108c00440971) (ReplayFast.packedGroup 4 0x93865a8024e0142009382218024e1712009380248024e02ce009382238024e01a2009382248024e000a009381fa8024e088a009383078024e086a00938049808f6085e023d84a6808f60866023d8237808f6054a023d8234808f61312023d84a3808f60872023d8235808f6104a023d821e808f616e6023d8527808f60996023d8348808f60c46023d853a808f60c1a023d8314808f60352023d80d8808f6036a023d843a808f610d2023d85a6808f613d6023d83bc808f61412023d8398808f60c12023d8131808f60512023d814a808f616de023d85b6808f604f6023d84bc808f6047a08f68049c32d4012700a10049c110c01270b890049c0124012701670049c0e84012700050049c024c064f06f30193c1f0c064f042d0193c0c9c06b7010301adc22dc06b7051101adc0f2406b7018901adc28fc06b7083d01adc0d4c06b7035b01aec10f406bb043901aec11a406bb05ff01aec0cac06bb019501aec002c0ea9035b822380d6e0886035b806880d6e0c460c4281a9c068c06a701ab062440626196a0189822180626074201898081806261436018984bf8062602ce01898288806261712018982238062601a2018983078062615320189857a8062608d2018980058062609a20189821c806260eaa018980c480d4e087a035380d18301a064f0cb50193c1bcc064f07c30193c10b4064f06290193c21d4064f04430193c059c064f04470193c0344064f03a10193c24f4064f))
def a14 : List (Nat × Nat) := [(31,0xbf05d00e204b82580c005480f806002f0168048022009), (36,0x3880fe07c03c41c80e006002000f207003080c005e011), (43,0xd625540e205e025c0f804001fc0e006101800bc05a011), (73,0x7102f00fe07c03c41c80e006002000f207003080c0040011), (151,0xe041c40bf05e01fc0c005e02000fe07903080a404001f), (192,0x174038817907f03c418009d04001fc0f206101800bc040011), (196,0x1c0c388178078839018008003f81e40c202e0160080032011), (264,0x1c0cd621c40bf05e01f008003f81e40c202f), (296,0x174038817904e81e40c203001780a4040011), (301,0xbf012e09603001700ac054822007c03b01800bc02200b), (377,0xe205f825c11e03f81e40c2030017808003e011), (378,0x1c08ba01c40a004b825811807883000c205a01f00c005e0280100064024011), (381,0x155038811807e83a01a00cf066832415209f04e8080032011), (382,0x6b10b002000fe0610268080032011), (383,0xbf02000fe076030813c06e02f), (385,0xe041c40bf05e01fc0fd06002f010007f03c818404001f), (393,0xd621c409702000fe07903300c005e029), (396,0x155038817f07882bc07003001680a4040011), (405,0x6340e203c405c028), (425,0x155038817f0bc02000f206101800b4032011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60900d7c097c09650093865a8024e1336009382178024e0866009382348024e08720093821e8024e0996009383148024e0f66009382218024e02ce009382238024e01a2009382248024e07ea0093849e8024e0c1e0093821a8024e097a009381088024e13b6009380d58024e035a009380d78024e0362009380438024e030e009381ba8024e0e4a0093821f8024e0126023d845b808f60932023d81cc808f60792023d8144808f609ba023d82b7808f60fe6023d8304808f612ea023d812f808f6052a04b28049c32d40127099b0049c10bc012704330049c11a4012704390049c10f4012704cb0049c18a4012701870049c10fc012704430049c0844012701ad0049c111c012700870049c1c94012701b10049c06ac012707b30049c1a34012702970049c24f401270a770049c080c012704dd0049c024c0c110209865a80826014202098221808261712020980248082602ce020982238082601a20209822480826000a020981fa80826127a02098222808260c1e0209821a8082608620209803880826085e020982198082608d20209821c80826087a02098265808260d2202098180808260c460209831480826054a0209843a808260412023d8237808f602ae023d84c4808f6128e023d8235808f6104a023d85b9808f6149e023d8434808f6169a023d853a808f60c1a023d83bc808f6129e023d8045808f61412023d80d1808f60356023d80d8808f604c6023d8375808f6084e023d84a5808f60ade023d8144808f6052a023d8304808f6057a023d847c808f60d76023d85bf808f6182e06f88104c32d4041300050104c0284041300490104c01c40413042f0104c10cc041304690104c10e40413043d0104c132c041306290104c21d4041304430104c2e24041306230104c0c04041307b30104c1a440413068d0104c1a14041301670104c111c041300d10104c0e84041304490104c0fd4041302970104c24f4041304d70104c11140413060f0104c10d4041302490104c08440413046b0104c021c041301ab0104c06b4041301af0104c06c4041303750104c1c94041304a70104c29dc041302030104c13740413056d0104c15bc041306090104c0a240413086b0104c024c041307790104c1fcc041301fd0104c099404130209011ec1db4047b060b011ec0a54047b0981011ec319c047b0b3305b74080e0f66020382658080e088e020382218080e01a20203849e8080e0732020381c88080e0726020381ca8080e0972020382fc81fca01270cb50049c097c012704470049c021c012704430049c059c012703a10049c1124012703f50049c24f4012704450049c15b40127056f0049c0a240127086b0049c1fcc0127076d0049c0a54012708f90049c12cc012702cb0049c080c05c10071814b801c61336007183e7801c617d20a708024c32d4009300a10024c0014009304470024c183c009304350024c10c40093028d0024c012400e300930038c06e400e301770038c05e400e3023d0038c29e400e309bb0038c01c40637042f018dc253406370433018dc11bc063702a5018dc11a406370989018dc251c06370439018dc11ac06370825018dc10f406370b91018dc04dc06370b29018dc269c0f890137865a804de088601378519804de085e01378219804de08d20137821c804de088e01378068804de074201378307804de086a01378644804de0ce2013785b4804de026e056a811ec32d4047b0093011ec05e4047b0183011ec05dc047b016f011ec06e4047b0175011ec0124047b00a1011ec110c047b03a1011ec0014047b0969011ec24f4047b0447011ec1114047b060f011ec10d4047b0431011ec08f4063706f3018dc18a406370875018dc0c3c0637042f018dc253406370433018dc11bc063702a5018dc11a4063707e9018dc251c06370439018dc11ac06370825018dc10f406370bdb018dc2d9c06370a33018dc2ca4063709a7018dc1f1406370117018dc2eb406370c95018dc253c0637062703c540c3e196a030f822180c3e088e030f80dc80c3e178a030f80bc80c3e0306030f80ba80c3e02e2030f806880c3e0892030f81fa80c3e088a030f83e180c3e085a030f818780c6e147e031b841e80c6e064e031b863780c6e0f96031b808180c6e17b6031b83eb80c6e03ea031b819580c6e08d2031b821c80c6e087a031b84a180c6e05fa031b830680c6e0c12031b812f80c6e0906031b808a80c6e0c16031b862c80c6e1942031b863580c6e1086031b831b80c6e13f2031b85ab80c6e03fe031b841b80c6e0636035b810380d6e0382058a808ac045414290327849e80c9e08920327822380c9e0886032785d680c9e17d60327806081742061f0cb50187c060c061f01b90187c05d4061f04430187c0e84061f09690187c24f4061f060f0187c2a64061f0af50187c11a4061f0bdb0187c10e4061f0c6f0187c10f4061f01170187c277c061f0c950187c2fac061f03cb0187c189c061f038d023c408f6196a023d8221808f6088e023d80dc808f6178a023d80bc808f60306023d80bb808f602de023d80ba808f60742023d849e808f60c02023d821b808f60876023d8265808f60c5e023d830f808f6087a023d821c808f608d2023d8219808f61532023d82ff808f60656023d8217808f61312023d83f4808f60716023d85ed808f610f2023d85b3808f618de023d83e6808f6089a023d841e808f6022e023d863e808f6085a023d850a808f601da023d83e1808f608c6023d863a80c3a01270cb50049c01240127028d0049c111c012704430049c0284012700d10049c1124012700050049c0fd4012704450049c183c012704350049c2e2401270093011ec0a6c047b09bb011ec10bc047b094d011ec10cc047b046f011ec0a94047b0469011ec251c047b0439011ec11ac047b0825011ec10f4047b04cb011ec188c047b0a75011ec18a4047b01a9011ec06ac047b01b1011ec06ec047b0b4d011ec2704047b0a09011ec2ea4047b0731011ec10fc047b0289011ec1824047b0295011ec097c0965) (ReplayFast.packedGroup 3 0xb3b00fcc088c03f3099900fcc319c03f301f9037d40826088e020982218082601a20209814b808260892020984cd808260f9e0209808b80826175a02098538808260186059c80d7c32d4035f004900d7c111c035f044300d7c0284035f00d100d7c1124035f000500d7c0fd4035f093d00d7c1114035f060f00d7c10d4035f0b8900d7c0824035f029b00d7c29e4035f099b00d7c10bc035f043300d7c11a4035f043900d7c10f4035f04cb00d7c188c035f062900d7c024c035f094d00d7c11bc035f02a500d7c251c035f046b00d7c2094035f0a7500d7c06a4035f01ab00d7c06c4035f01bb00d7c2d34035f09c100d7c022c035f0a0900d7c2b64035f043f00d7c252c035f028900d7c0a54035f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4d700fcc111c03f3044500fcc183c03f3043500fcc10c403f3026f00fcc097c03f3024700fcc18d403f3052100fcc25dc03f3098300fcc099403f3048500fcc131403f3) (ReplayFast.packedGroup 0 0x238011808f6002a04b880fcc32d403f3098100fcc112403f303f500fcc24f403f3))))
def a15 : List (Nat × Nat) := [(17,0x55402680b401a006), (36,0x1c407f03e01e20e407003001000790380184060011), (56,0x5d00e205e013a07f03c8184040010), (73,0xe205e01f00f1060028013a08003f81e40e006101800bc03c010), (138,0xb002000fe06102c013c040011), (155,0x1744aa81c40bf04b02500ee06002bc15808003f81e40e0030014809002200a), (215,0x1c40bc03f81f00f1072038018008003c81c00c2030), (252,0x174438812c07f03f41f00f1072038019e0cd06002a413a08c01800bc03c010), (257,0x6b12aa07102f013a07c02000fe06603080b404a006), (260,0xba01c40bf047813a07f03c8184040010), (391,0x1dacba01c40bc83f41f00f1070030013a08003f81e40c20300170088040011), (403,0x2aa07102fc12c08f01fc0f206101800b403e011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf70050c1124014304430050c233c01430b630050c30e4014305eb0050c0b0c014305f504bc4001e196a000780028001e052e000782218001e0142000780b38001e000e010783508041e087a0107821c8041e08d2010782198041e085e01078083805f6150e017d84cd805f61242017d85f4805f60da2017d80ba80822020f0cb50083c1a84020f043d0083c10e4020f04690083c10cc020f042f0083c240c020f07fb0083c220c020f093d0083c1124020f04470083c1114020f04430083c1804020f04370083c10ec020f04950083c28c4020f08750083c041c02fb033500bec1fa402fb017d00bfc05c402ff017500bfc06e402ff018300bfc05e402ff0bc500bfc187c02ff011500bfc0d3402ff017f00d7c0c9c035f030700d7c31bc035f0bdb00d7c31e4035f0c770190405fe196a017f80ba805fe066a017f83f4805fe0d42017f821e805fe0872017f8234805fe0866017f8217805fe1106017f8224805fe088a017f8197805fe1276017f863f805fe17b6017f8140805fe17d60c6e80bec32d402fb090300bec180402fb043700bec10ec02fb049500bec1a8402fb043d00bec10e402fb046900bec10cc02fb042f00bec1fec02fb0a3100bec21d402fb010700bec0cd402fb088300bec110c02fb0b8900bec199402fb004700bec069c02fb01a100bec06d402fb004900bec0d1402fb0c6d00bec181c02fb035300bec31bc02fb02e700bec307c02fb0bf700bec0d3402fb033d00bec25f418e90047865a8011e0886004785c48011e10ea004780b38011e088e004780688011e0742004782248011e07ea004783008011e086e0047821d8011e178a004781818011e16560047830f8011e0be2004786378011e008e041e8083c32d4020f06010083c10dc020f043b0083c1254020f06a10083c10f4020f04390083c11a4020f04330083c10bc020f07fb0083c28c4020f06ff0083c220c020f04430083c059c020f00750083c05d4020f01b90083c060c020f01790083c05ec020f02510083c0bfc020f0c0b0083c0bcc020f03210083c0d34020f032f0083c0c1c020f0c6f0083c31b4020f00cb0083c24d408ad0075865a801d60c020075821b801d608760075824a801d60d420075821e801d6087200758234801d6086600758217801d60ff600758518801d60dfe00758441801d60886007585c4801d60cca0075800a801d60356007580d6801d6036a00758024801d61816007581a2801d618da032e8024c03b4009304190024c15dc00930107030f400560886001585c480056088e0015824a80056178a00158087800561872001581e481ab2000f0cb50003c0284000f04430003c0e84000f00050003c25a4000f093d0003c1124000f04470003c183c000f04350003c0124000f01af0003c06e4000f01770003c2f14000f0007000ac0a6c002b0a79000ac266c002b0263000ac10bc002b0433000ac11a4002b0439000ac10f4002b0015003ac253400eb046f003ac0a9400eb0947003ac0b2c00eb046b003ac209400eb072b003ac01d402fb002300bec0a2402fb060900bec266402fb061100bec0f2c02fb037d023c40056196a0015802480056000a001580038005614f2001584cd80056085e001582198005608d20015821c80056087a00158265800560536001580d78005602fa001580bd8005602f2001580dc800560886001580508005602ce001582238005601a20015830780056086a001584628005605fe00158189800560c16001584ed8005608d6001585ca80056030e0015824680056010e001585bf8005605aa001581448005606ea001580118005603f206088003c32d4000f01af0003c05fc000f01790003c060c000f01770003c06e4000f01750003c05c4000f00490003c111c000f04430003c0284000f00d10003c0014000f09690003c24f4000f04450003c183c000f04350003c0824000f042f0003c10cc000f04690003c10e4000f043d0003c132c000f03010003c18a4000f02a50003c21d4000f00150003c11bc000f09470003c11ac000f08250003c28cc000f00750003c001c04cb01170132c2eb404cb0c950132c253c04cb062703c54001e05120007821c8001e087a000782218001e04c6000780818001e0bf60007834e8001e0e5600078003809960c1a02658165809960046026583048099604de0265812f80996049a0265813280b3e046e05208165c32d40597060f0165c10d4059704310165c26fc059701d903e240996196a026582218099604c602658395809960fd20265822480996088e0265822280996182e02658215809960dd6026581638099616de026581178099603ea026585df80b3a04c70cb50131c0a5c04c7060f0131c10d404c704310131c08f404c709950131c269c0df1023d865a808f60c1e023d821a808f60862023d856480b3a00eb0177003ac110c00eb0a33003ac1a4400eb068f003ac1a3400eb04cb003ac05e400eb01b9003ac059c00eb0447003ac034400eb03a1003ac25a400eb093d003ac112400eb0445003ac1e0c00eb056d003ac1b7c00eb0089003ac030400eb04d1003ac129400eb0c07003ac203c00eb057f003ac176400eb078b003ac160c00eb0075011ec0e0c08f50015865a80056000a00158050800560092001580d78005602ea001580dc80056041200158217800560866001582348005608720015821e800560602001583d9800560d1a00158265800560d0a0015822180056088e001585e28005602fa001580bd8005602f2001580b38005601a20015849e800560c1e0015821a800560492001584628005605fe0015824680056010e00158235800560c16001581448005606ea0015811e800560c120015826e80056002a026381c98098e0d96026383c781b6a047b0cb5011ec2604047b042f011ec10cc047b0469011ec10e4047b043d011ec132c047b0629011ec21d4047b0005011ec1114047b026f011ec097c047b0247011ec1eb4047b01f9011ec18d4047b0603011ec17dc047b0977011ec260c047b0465011ec09940989) (ReplayFast.packedGroup 3 0x107821c8041e08d2010782198041e085e010785188041e11de0107807b8041e0886010786378041e020601078083805f606ce017d8445805f6181e017d84ff805f6033605728083c32d4020f04410083c18a4020f04cb0083c10f4020f04390083c11a4020f04330083c10bc020f0c6f0083c040c020f04490083c0c34020f01f50083c1f5c020f00f70083c02a4020f03310083c1804020f04370083c10ec020f04950083c28c4020f0a690083c0fd4020f04450083c31b4020f04570083c041c02fb040f00bec15cc02fb0b6300bec028402fb02b500bec226c02fb02b300bec0f6c02fb035100bec24dc02fb053300bec0744123d0107808e8041e0236010783aa8041e0cb201078000818f20143))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa98219802a6085e00a98518802a614d200a98477802a601ee00a98221802a6074200a980548041e066201078083805fe11c6017f8019805fe02fa017f81a4805fe18da017f81b3805fe181e017f80c8805fe032e0b4880bec2d8c02fb0a1700244041e196a010783008041e086e0107821d8041e092a010782208041e0c52010782658041e087a) (ReplayFast.packedGroup 1 0x2a6196a00a98300802a6086e00a9821d802a6092a00a98220802a60c5200a98265802a6087a00a9821c802a608d2))))
def a16 : List (Nat × Nat) := [(3,0x7101fc0f8072038018008003c81c00c2030), (10,0x1d00e046af0e205f82f008003f81e40c202f), (35,0x1dace045d00e205f82f00fe070030013a08003f81e40c2020), (36,0xe046af0b002000f206102f0134040011), (58,0x1c40bc03f41e00c004e82000fe079038018405e011), (80,0x70235787102f016008003f41a809d04001e40e206102c0134040011), (84,0x7102f010007f038018009d04001f80f207103080c005e011), (190,0x1c08d5e16007002000f2061026808003e011), (286,0x71018009e00f0070030010), (305,0x3880c004e8078030010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x810023c03dc008f06010023c10dc008f043b0023c183c008f00470050c18a4014308750050c02840253042f0094c10cc025304690094c10e40253043d0094c0524025300350037402860d0a00a182218028602ce00a181d0802860b2600a185c480286088e00a180688028601ee00a1814b8028618de00a1808180286116e00a1827280286143600a181cd802860fe600a184bf8028612ae00a185db80286028e00a180d180286036200a180da80286036e00a185178028612d600a182b9802860f3600a1823e815f2008f0cb50023c110c008f01670023c0e84008f05930023c2e24008f06010023c10dc008f043b0023c132c008f06650023c0284008f043d0023c1dfc008f04390023c11a4008f04330023c10bc008f0c6f0023c011c025301030094c06d4081d0001865a800060886000180b3800060742000182c9800061712000182238000601a20001807b80006052e0001830080006086e0001821d80006029a00018050800060de6000180b18000600ce0001862a80006087a000180d18000608720001823480006086600018217800060f860001863780006145e00018216800060206000183aa80006107a0001850d800060002012984bf804a60c7a087c8050c32d4014306010050c10dc0143043b0050c132c014306650050c043c0143043d0050c06d4014304390050c103c014304690050c040c014304330050c10bc18dd0081865a8020601ee008182218020607420081830080206086e0081821d80206092a0081822080206062e008183148020614d20081826580206087a0081821c8020608d20081821980206085e008183e18020614620081821680206010200a180b88028602ea00a180b78028602ee00a180c180286014201298604804a61922012985ae804a602fa0129819c804a606a201298175804a60692012984be804a618ea01298226804a616be01298638824ea01430cb50050c05ec014301790050c060c0143016f0050c05c4014303170050c1104014306290050c132c0143043d0050c10e4014304690050c10cc0143042f0050c1f0c0143042d0050c1804014304370050c10ec014304950050c28c401430a690050c03dc014302c10050c24f4014304490050c1114014304430050c0c3401430c6f0050c1f5c014301030050c2f6c01430c790050c233c014303250050c17f4014302850050c0004014306610050c0284025303390094c24ec02530c770094c313408c500a1865a80286050e00a182228028607de00a1830080286086e00a1821d80286092a00a18220802860c5200a1826580286087a00a1821c8028608d200a1821980286085e00a185188028614d200a182238028610e600a1831e8028604b600a1849f80286155e03488040c32d4010306010040c10dc0103043b0040c1254010304410040c18a4010304cb0040c10f4010304390040c11a4010304330040c10bc01030a310040c23bc010300f70040c110c010300a90040c0ce4010300810050c0284025303670094c222c02530c0f0094c27fc0253018f0094c06440253019b0094c2d740253017d0094c1064025302eb0094c04a4069100a1865a80286067200a1830080286086e00a1821d80286092a00a18220802860c5200a1826580286087a00a1821c8028608d200a1821980286085e00a185188028614d200a1816f80286088e00a18050806be039a01af81a4806be035e01f18175800be005e01f1808e807c602420c368017c040c005f04950017c28c4005f00f70017c110c005f03a10017c24f4005f040f0017c27d4005f0a7f0017c285c005f004b0017c018c005f0a2d0017c321c005f089f0017c00bc10d901cd807b8073602fa01cd808d80736024a0c7a80d7c32d4035f03d500d7c1804035f043700d7c10ec035f049500d7c1104035f062900d7c132c035f043d00d7c10e4035f046900d7c10cc035f042f00d7c28c4035f0a6900d7c0d8c035f00f700d7c1124035f03f500d7c111c035f044500d7c110c035f025f00d7c28e4035f09f900d7c2064035f012900d7c05fc035f040f00d7c0484035f012500d7c25cc1671017f865a805fe0882017f8314805fe0c02017f821b805fe0876017f807f805fe0c3e017f81a0805fe0562017f8655805fe1946017f8573805fe037e08368094c32d4025304410094c18a4025304430094c0e84025306010094c10dc0253043b0094c0da402530a170094c27bc02530acd0094c0d44025303410094c25f418e900a1865a802860fde00a1830080286086e00a1821d80286092a00a18220802860c5200a1826580286087a00a1821c8028608d200a1821980286085e00a185188028606c600a1807b80286088600a181d08028612d200a1819880286127600a1863680286027200a1822b8028602fa00a180b280286024600a180948028614420aca8040c32d4010303390040c1804010304370040c10ec010304950040c1104010306290040c132c0103043d0040c10e4010304690040c10cc0103042f0040c28c401030a690040c23bc010300f70040c0a34010304430040c0c3401030c6f0040c269c010301030040c0204014300a100bfc0d9c02ff088b00bfc303c02ff09ff00bfc066c0ae500a1815280286088600a180818028609ca00a1821d80286092a00a1821780286146200a182658028601ee00a1816080286127a00a1822480286088e00a180bf8028608ae00a1800f80286027600a1826680286057600a185d48028609ee00a1809280286014201af82048327201030cb50040c0ce4010304410040c18a4010304cb0040c10f4010304390040c11a4010304330040c0cc40103093b0040c24e401030a0f0040c02040399017f8081805fe0892017f80fa805fe01ee017f81fa805fe18da017f812f805fe0c0e017f8241805fe108a017f8083805fe0fc6017f815a805fe081e017f808e805fe024a0c488083c1124020f01f50083c0fd4020f025f0083c120c020f04450083c07cc020f01f10083c20dc020f08a10083c27e4020f027b0083c0f6c12f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x47849e8011e1712004782c98011e0142004784dd8011e008e0055808b8015618b6005585f480156087a005583e6801560872005582348015608660055802a803e60de600f98314803e6175e00f983e1803e610ea00f983d2803e6085a00f9841e803e617d600f98140803e606da00f981b7803e601fe00f982ff803e617f600f98303803e610da00f9800c803e605ee00f98504803e601f2019180c88066e0342019b813a8066e0a8a019b81e18066e06e6047080c8c045c0323044700c8c110c032300d100c8c2f14032306a500c8c273408fd00ff807b803fe14f600ff8019803fe03420630802ac32d400ab0117002ac110c00ab0b89002ac059c00ab0447002ac034400ab0601002ac10dc00ab043b002ac015401ff040f007fc104401ff0121007fc06d401ff018b007fc17dc0be10055865a8015608720055808b801560886005580b380156088e00558068801560c020055821b801560876005581578015601fe0055830f80156089a005585e28015603160055802a806460366019180d480646091201918148806461442019185ce8254a025304430094c29ec025300330094c069c17c100a1865a80286088e00a182218028601a200a1807b80286058200a1830780286086a00a1821780286086600a1823480286087200a1821e80286099600a1834880286125a00a184dc80286182200a18606802860f3600a182368028618da06088023c32d4008f00050023c001c008f02c10023c149c008f) (ReplayFast.packedGroup 1 0x47865a8011e0886004780028011e000e004781608011e0a4e004780408011e02ce004782238011e01a20047807b8011e051a004781d08011e0892004781fa8011e12d2))))
def a17 : List (Nat × Nat) := [(0,0x7102f00f8060027410007f03c81c40c2030017808003c011), (23,0x3811abcba05540e20380100079038818406002d00f8064024011), (35,0xe205e01fc0f8072038018008003c8184060011), (64,0x38810007f03901c00c004e82000fc0790388184060011), (80,0x17443880fe07c039018009d04001fc0f20710320184060011), (127,0x4001fc0f207103080dc06002f010007c022005), (131,0x7101fa0cd057827c13a097), (148,0x3811abc38808003f81e40e206102a00bc03e011), (191,0x7f03f419a0c005b826412808a03f01e40c2059), (230,0x1c08d5e55407002000f20710308134076030016808003e011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4784c08011e0906004786108011e1086004785f98011e07b6004782048011e0c7e004784fc8011e0bda004783518011e03fe0047841b8011e197e004784bb8011e041e004782c58011e1536004780e081462000f0cb50003c0014000f02970003c24f4000f04490003c111c000f04430003c183c000f04350003c0e84000f00070023c0b04008f00470061c03e4018701710061c05d4018701b90061c060c018701110061c0344018701670061c040c01870a790061c045c01870ba70061c2eb4018702090061c0304018700c30098c167402630a870098c10e40263043d0098c32c40263092d0098c26e402630c6d0098c239408d90103865a8040e000e010382238040e0886010380028040e008e0103807c8040e02e2010380ba8040e0306010380888040e01a2010380b38040e0372010382df8040e176e010380c28040e0582010383078040e1336010381318040e085e01038081804c6086601318234804c608720131821e804c60c1601318265804c60f6601318496804c613c201318098804e60c1201398075804e613960c328098c06e4026304470098c110c026300d10098c2edc026309e10098c1a44026304cb0098c266c0263042f0098c059c026302c10098c0e84026309690098c24f4026304490098c10d402630c6d0098c11b4026301db0098c11bc0263097d0098c0854026309770098c1154026302b70098c117c026304970098c0f24026303930098c2394026305c50098c11e4026300c10098c0eac180d0111865a804460892011181fa8044608860111830080446086e0111821d8044608820111816b804460c520111849580446132a0111817580446120a01118186804461556011180818044614fe01118389804460b3a011182ba80446051e0111814a804460566069a807cc32d401f30047007cc001c01f302c1007cc110c01f303a1007cc001401f30297007cc111c01f3060f007cc10d401f300f90088c0344022301670088c2e24022305930088c044402630a790098c2fa4026300710098c2a1c026304390098c10f40263092d0098c279c026301ab0098c06d402630cb10098c097c02630c6d0098c28e40263046d0098c1a5c02630ad70098c022c12a90111865a804460886011181d08044602ce011182c980446088e0111806880446058201118222804460c1e0111821a8044613360111813180446085e01118081804460ba60111845b8044608660111827280446143601118523804460a22011181cd804460732011182348044612fe011182358044608720111830680446087a011182658044613ce011184f0804460ef2011180d1804460356011180d6804460d7a0111858c8044608da0111834c8044607be01118058804460b5e011181428161a01f30cb5007cc011c01f30007007cc110c01f303a1007cc001401f3093d007cc111c01f30601007cc10dc01f3043b007cc125401f3064f007cc0d8c01f30441007cc0b5c01f30629007cc23bc01f30a69007cc24ac01f30995007cc132c01f302eb007cc241401f3030d007cc2aac01f3043d007cc040c01f30043007cc10e401f304e5007cc11a401f30433007cc10bc01f30081007cc1c0401f300a1007cc0c9401f309fb007cc24bc01f30339007cc19e401f30607007cc206401f300f90088c23540223077d0088c156c0223015b0088c057c02230a7f0088c248c0abd00f9865a803e6058200f98293803e601e200f98075803e6068200f9803580d22014301030050c110c014301390050c291c0143016b01714020608860081802180206088e008181e380206181e00818410802061872008180c781e4200d701c90035c112400d704450035c097c00d700550035c16bc00d709770035c09b41219005582248015607ea005582238015607ce005581f4801560d3600558119817a2008f0cb50023c001c008f02c10023c149c008f00050023c0a5c008f04470023c110c008f06010023c10dc008f043b0023c03dc008f00810023c0344008f0047002ac05d400ab01b9002ac061400ab0183002ac2f1400ab0bb7002ac015400d7006b0050c045c014307a50050c2734014305f70050c1a1401430c7d0050c1f6c014304190050c25fc01430c330050c11f40143049b0050c272c0af90055865a80156033e005580c28015601ee0055814680156088e0055830780156086a0055802a80286053600a184dd80286085e00a18050803e6086600f98098803e6128200f982d8803e608d200f98431803e6139600f98237803e6087200f980a0803e60c1200f984c8803e608da00f9863680c2a00ab0cb5002ac111c00ab0443002ac034400ab0167002ac06e400ab05bf002ac2f1400ab017b002ac060c00ab0185002ac05c400ab060f002ac015401f30629007cc21d401f300f90088c10bc022300a10088c10cc022301310088c11a4022308630088c10e4022301410088c01bc087900f9865a803e601ee00f98223803e6088600f98068803e6037200f980c2803e6176e00f980b8803e6030600f985e2803e602ce00f982df803e600aa00f9807c804460de6011180bc8044602de011181d080446052e011184b480446127a0111830080446086e0111821d80446145e01118637804460f96011183e1804460206011185ed80446085a01118207804460ae60111841e80446056a01118088806460c4601918609806460796019181d4811e202230cb50088c1124022301f50088c1f5c022304470088c1114022304430088c1804022304370088c10f4022304630088c10e402230c590088c11a402230c6b0088c24ec02230c8d022b403e6029a00f984a0803e6093e0c32802ac32d400ab00f7002ac110c00ab03a1002ac112400ab03f5002ac180400ab0437002ac10ec00ab0369002ac132c00ab061f002ac10f400ab0463002ac103c00ab0573002ac10e400ab0111002ac199400ab02b3002ac11a400ab05ef002ac2d8c00ab0433002ac115c00ab042f002ac31bc00ab07cb002ac1f7400ab07d7002ac07d400ab0291002ac120c16a1) (ReplayFast.packedGroup 4 0x316196a00c5830080316086e00c5821d80316092a00c58225803160c5200c5826580316087a00c5821c8031608d200c5821980316085e00c584cd80316146200c581b28031618de00c5832880316061200c5853680316018600c5807e803160be200c5833280316083200c581d780316020200c5819f80316049a00c5822380316031600c58636803160c0e00c5822180316073e00c585348031601a200c5822280316010e00c585c28031618ca00c5825080316064600c580628033e019e013185a2804c604ce02fa8081c32d4020704430081c112c020706290081c132c0207043d0081c10e4020704690081c10cc0207042f0081c31bc0207039f0081c1804020704370081c10ec020704950081c266c02070a310081c0c2402070a690081c111c020700d10081c193c020700f90081c0cdc0207032b0081c2624020703190081c065402070b790081c0d3c02070b5504c7403e6127a00f98223803e6088a00f98221803e60e8e00f983b68190a01870cb50061c1124018701f50061c0fd40187025f0061c120c018707d70061c1804018704370061c10ec018704950061c112c018706290061c132c0187043d0061c10e4018704690061c10cc0187042f0061c28c4018705770061c0454018702b50061c0d3c01870cb306504011e196a004782248011e03ea004781468011e07ea004782228011e0556004780798011e01da004780718011e067e004781a38011e069e0047812f8011e18da))
def a18 : List (Nat × Nat) := [(3,0x3880fe07c03901c00c004001e40c2030), (35,0x1c407e83e01e20e4070030013e09d03c01840a2011), (42,0x3880fe07e83e01c00dc060029413a091), (53,0x1c408003f81fa0f8072038019a0c906002a413a091), (64,0x7403811abc38817804001f40f206101f008003e019), (80,0x1c08d5e1c40bc02000f207103080a403e019), (97,0x7102c00fd07c033418009f04e82000fe07803081600a0011), (98,0x1c40bc05801fc0f8078833418009d04001e00c205001800bc04801e), (124,0x1da8d5e1c404001fc0f406401800bc05a01a), (129,0x1c40bc03e01e20e407003341920c004e82000fe07a03c01900c205401800b403c01a), (136,0x1c40b004782300fe070030013a08003f01e40c2010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3853c8030e088e00c382218030e167200c3863e8030e035609728059c32d4016700070059c0d94016700470059c045c01670a790059c112c016706290059c132c0167043d0059c10e4016704690059c10cc0167042f0059c29a4016704470059c110c016706010059c10dc0167043b0059c02cc018704570061c03b4018700c30079c007c01e700d30079c0cdc01e7032b0079c0e7401e700e30079c0c6401e70b390079c31f401e700030079c046c0a8900c380768030e14f200c382198030e153200c385798030e006600c384718030e0c9200c383ed8030e00c20be08059c32d4016700070059c011c01670a790059c29b4016703650059c045c0167044b0059c18a4016704cb0059c10f4016704390059c11a4016704330059c10bc01670a690059c0014016704470059c110c016706010059c10dc0167043b0059c31b4016706070059c030c016700b30079c034c01e703370079c0cac01e7039d0079c0c6401e700e30079c2ce401e70c7d0079c006401e700030079c046c0a8900e382218038e073a00e383f48038e127a00e382238038e00c200e380428038e012e0b668069c29e401a706290069c00cc01a708e30069c1f6c01a70be10069c025c01a700a505a3402ce196a00b38155802ce01e600b38071802ce0166033e8061c32d4018701170061c29e4018702990061c112c018706290061c132c0187043d0061c10e4018704690061c10cc0187042f0061c29a4018704470061c110c018700d10061c0b74018703150061c1114018706010061c10dc0187043b0061c0ba40187039f0061c030c01a703370069c0cac01a703190069c30d401a701950069c1d6c01a70b390069c13b401a70085064d4030e196a00c3808b8030e14f200c382658030e087a00c3821c8030e08d200c382198030e085e00c382238030e088600c380688030e0c0200c3821b8030e087600c380198030e0eee00c380438030e0fda00c384aa8030e01a600c380318030e012e00c3805280bd201670cb50059c0d3c016709810059c112c016706290059c132c0167043d0059c10e4016704690059c10cc01670c6d0059c181c0167026f0059c0a3401670a690059c111401670c750059c32ac016703370059c2e14016703230059c099c01670b3b059a4011e196a004780038011e0896004783148011e09960047821e8011e0872004782348011e0866004782178011e14d2004781b28011e000a0047849e8011e088e004782218011e0c020047821b8011e08760047824a8011e1336004781848011e18de004785188011e0fae004781cf8011e14da004780618011e008e00b38059803f602de00fd80bb803f6030600fd80bc803f602f600fd849a803f6068e00fd8636803f60c0e00fd85a3803f6066e00fd85b380caa01870cb50061c1804018704370061c10ec018704950061c112c018706290061c132c0187043d0061c10e4018704690061c10cc0187042f0061c266c01870a310061c29b401870c6f0061c0c2401870a690061c0c54018703610061c0d94018704470061c149c018709030061c03dc018700c3007ec115c01fb0935007ec06d401fb011b007ec059401fb0125007ec049c01fb0655007ec1d7401fb0c7b007ec24ec01fb014d007ec31a401fb0941007ec231401fb04ab007ec2be4092500c3865a8030e01ee00c383008030e086e00c3821d8030e092a00c382258030e0c5200c382658030e087a00c3821c8030e08d200c382198030e085e00c385188030e14d200c384778030e06c200c382248030e18da00c383038030e019e00c38061803f6023a00fd80b2803f610c600fd82ad803f60cd200fd8642803f6057200fd8501803f6069e00fd819f803f6064600fd812280bea01870cb50061c112c018706290061c132c0187043d0061c10e4018704690061c10cc01870c6d0061c181c018700f70061c1804018704370061c10ec018704950061c10bc01870a310061c111c018704430061c0344018703610061c1944018700c3007ec0abc01fb00fd0080c0404020706650081c17c40207033f0081c062c020700c50081c0cdc020708fb0081c0afc0207014b0081c0d3c0207098f0081c0f6c160500cf815e8033e103200cf815b82432018b04470062c110c018b00d10062c0534018b07470062c206411f500b3865a802ce000e00b38300802ce086e00b3821d802ce092a00b38225802ce0c5200b38265802ce087a00b3821c802ce08d200b38219802ce085e00b38002802ce133600b38518802ce14da00b38221802ce18de00b381cf802ce061200b383eb802ce14d200b381b2802ce127a00b38223802ce008e00b380598031608ae00c5849a80316023600c5809180316024a00c5809380316016a00c5819b80316153200c585b380caa016b0495005ac10bc016b0629005ac28c4016b0161005ac2d1c15e500b3865a802ce000e00b38300802ce086e00b3821d802ce092a00b38225802ce0c5200b38265802ce087a00b3821c802ce08d200b38219802ce085e00b38002802ce133600b38518802ce14da00b38221802ce18de00b381cf802ce061200b383eb802ce14d200b3849e802ce088e00b38636802ce0c0e00b38059802d6023600b58091802d6024a00b58093802d6168e00b5819b802d616ce032a8059c32d4016700070059c112c016706290059c132c0167043d0059c10e4016704690059c10cc016706010059c10dc0167043b0059c12540167042f0059c00140167099b0059c28c401670a6d0059c31b4016706070059c0c24016700470059c110c01670c6f0059c0e7c016707d70059c29a4016704470059c0d94016700d10059c24f4016704490059c1114016706510059c030c016700fd0059c0404016706650059c17c40167033f0059c10640167018b0059c0ebc016701030059c26cc016700c50059c0cdc0167032b0059c2624016703190059c002c016701950059c13b4016700b50059c02cc019f0c9b0067c152c019f06b30067c0264019f0a630067c191c019f0b590067c263c069d) (ReplayFast.packedGroup 3 0xfd80d382f8201e70cb50079c03dc01e701170079c29e401e7044b0079c18a401e704cb0079c10f401e704390079c11a401e704330079c29a401e703610079c112401e704470079c110c01e706010079c10dc01e7043b0079c31b401e706070079c033c01e700f3007ec2ce401fb00c3007ec049412e500f3865a803ce022e00f3850e803ce066e00f3807b803ce14f200f38225803ce0c5200f38265803ce087a00f3821c803ce08d200f38219803ce085e00f38534803ce088e00f38300803ce086e00f3821d803ce00c200f3804b803ce02be00f385af803ce12e600f382ad803ce0cd200f3819f803ce09e200f3815f803ce069e00f38643803ce18ea02e88076c324c01db083b058d4030e022e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf3807b803ce01e60103822b8040e0202010380a18040e00c20103859c8040e018601038092825ca00c300610081c025c19190101807b8040614f2010180808040e02ca010384718040e0eba093a8080c03dc020301170080c29e4020306290080c1f6c020300fd0080c24ec0203075d0080c057c020301b7063e403f6029a00fd8019803f6021e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb38225802ce0c5200b38265802ce087a00b3821c802ce08d200b38534802ce000a00b38223802ce088600b38300802ce086e00b3821d802ce016600f38293803ce1206) (ReplayFast.packedGroup 0 0x2ce196a00b38003802ce008e00b3853c802ce14da00b381b2802ce022e))))))
def a19 : List (Nat × Nat) := [(35,0x3880fe07c03901c00c0040018406001e), (48,0x55408f81c409a03b01800b4040011), (89,0x3880fe07c03901c00c00400184060011), (90,0xed46af2fc155038812e09604401e206102680c005e011), (97,0x1c08d5e5540e2058023c08003f81b00c205001800b403e011), (98,0x76a357871010007f03d01c80e205e02800c005e02d), (103,0x1da8d5e10007e833417609d03901c40da02d), (105,0xed46af2e8155038808003081780a003001780b403e011), (113,0xaa81c408f83c415e03001680a4040011), (118,0x12c06783341920be05782a413a07103280f006002d), (126,0x1c08d5e1c404001fc0e206102a00bc03e011), (128,0xed46af31a155038808003f81c40c204d01800b003e011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d049b400de0342003780d4800de035a0c2e8006c32d4001b00050006c1124001b00430006c0c14001b01f50006c19cc001b043d0006c10e4001b04690006c10cc001b042f0006c31bc001b099b0006c1804001b04370006c10ec001b0a5d0006c0d54001b04430006c0d64001b01670006c111c001b00d10006c2204001b097f0006c1254001b04670006c13ac001b03a10006c0fd4001b000d001bc149c006f06ff001bc19dc006f0357001bc097c006f0c6d001bc120c006f0607001bc00dc009704630025c03940097014b0025c1ed4009700470025c0ccc009701070025c2114009707e30025c0ad4009708570025c2844009701b70025c04fc192d004782238011e0886004780688011e010e0054801bc1124006f01f5001bc0fd4006f025f001bc120c006f07d7001bc111c006f0443001bc0344006f0ca1001bc0f6c006f0409001bc2db4006f0cb3001bc27dc006f09f9001bc3274006f0289001bc0ad4006f02c7001bc20dc006f02bd001bc2bf4006f0283001bc06ac1195000d865a800360086000d8182800360fae000d8002800360ce6000d821e800360872000d8234800360866000d82178003618de000d84cd80036088e000d82218003606b2000d80688003606aa000d8224800360c02000d821b800360876000d8006800de0536003784c8800de0f3a0037831f800de0666003784c2800de08c60037801b8011e02a60047801c821ba001b0cb50006c0014001b00430006c19cc001b043d0006c10e4001b04690006c10cc001b042f0006c31bc001b099b0006c1804001b04370006c10ec001b0a5d0006c1254001b04670006c18a4001b03550006c1114001b04430006c21d4001b00470006c31b4001b024d0006c091c001b06070006c1134001b04630006c0034009707450025c04140097004b0035c05bc0ee50047865a8011e000a004782248011e0086004781828011e03ea004783398011e087a0047821c8011e08d2004782198011e085e004786378011e1336004783008011e086e0047821d8011e14ba0047824a8011e08ce004783148011e0886004781aa8011e0742004781ac8011e07ea004782238011e088a0047843a8011e04be004786368011e0906004783038011e008e006b8199801ae0656006b8083801ae108a006b8005801ae032a006b818c801ae0fc6006b815a801ae11a6006b844e801ae13a607728023c32d4008f00430023c19cc008f043d0023c10e4008f04690023c10cc008f00050023c31b4008f06070023c1124008f03050023c07d4008f03f50023c097c008f04830023c09bc008f042f0023c266c008f028d0023c31bc008f06010023c10dc008f043b0023c2974008f03550023c110c008f03590023c059c008f04470023c0344008f02970023c0a9c008f0b850023c021c008f031f0023c0154008f034b0023c2604008f0c210023c3284008f0a610023c0ad4008d0055801b801560072087a8023c111c008f04430023c0344008f04490023c1024008f0b310023c17b4008f01ab0023c0b1c08190043865a8010e000a0043814b8010e0886004383008010e086e0043821d8010e000e004381b28010e0896004383148010e09960043821e8010e0872004380238010e14f20043808b8010e0166004385438010e073e004380218015600aa006b8481801ae00d60085822b8021601d60085849a8021617b20085847e80216024200858414817c200d70cb50035c001c00d7044b0035c015400d709030035c149c00d700470035c110c00d706290035c132c00d7043d0035c10e400d700050035c0a5c00d700b30035c2a1c00d700430035c0e7c00d702d30035c29e400d70a6d0035c0d9400d701170035c11a400d704330035c29a400d704470035c180400d704370035c10ec00d70c6d0035c181c00d7006b0042c2f64010b08fd0042c17c4010b06130042c2e84010b00630042c021401b30a5b006cc0224182d006b865a801ae14f2006b8536801ae0192006b8225801ae0c52006b8265801ae087a006b821c801ae08d2006b8219801ae14d2006b8224801ae088a006b8300801ae086e006b821d801ae01c2006b8078801ae069e006b819f801ae00d600d98302803660eee00d9819b803660fd200d980ee8036612fa00d9826080366042a00d98106825da0193025f0064c1124019303f50064c111c0193022f0064c08c40193069b0064c0fac11bd0055865a80156008e0055822180156000e00558225801560c520055826580156087a0055821c80156000a0055814b80156016600558543801560086005581cf8015614f2005585368015606ca0055808b8015608d2005582198015614d2005582238015601a20055830080156086e0055821d8015600aa00c985ec8032611fa00c982f8803260c2600c985d080326031600c9803180326010a00c9804b80326019200d9809080366034e00d98206803660ac600d9849a8036602da00d981df80366068e00d983218036618da00d984d9803660c0e00d9852d803660dd60c16802ac32d400ab0007002ac112c00ab0629002ac132c00ab043d002ac10e400ab0005002ac0a5c00ab00b3002ac2a1c00ab02d3002ac011c00ab0a69002ac180400ab0437002ac10ec00ab02ab002ac015401b30457006cc036401bb00e7006ec0d3c01bb033f006ec260401bb0cc3006ec247401bb0777006ec0c8c01bb0223006ec099c05e10055865a80156055600558003801560896005583148015609960055821e8015608720055800280156052e0055805980156150e0055816980156008e0055853c8015614da00558234801560866005581b2801560c020055821b8015604de0055812f8015618da005580e78015615d20055802a803760c0e00dd807980376066e00dd84c48037615de00dd810f8037608c600dd806e803de067e00f7811b803de1072084c8079c32d401e701170079c112c01e70a690079c18a401e704450079c180401e704370079c10ec01e701fd0079c1ddc01e7034f0079c0c8c01e706350079c088c14bd) (ReplayFast.packedGroup 3 0x6b865a801ae06aa006b8221801ae00fe006b804f801ae02de006b84348330200ab0cb5002ac19cc00ab043d002ac10e400ab0469002ac10cc00ab042f002ac31bc00ab099b002ac002c00ab0449002ac0c1400ab01f5002ac1f5c00ab0601002ac10dc00ab043b002ac297400ab0881002ac25fc00ab0495002ac119c00ab0297002ac009c00ab00db002ac0d2c00ab00550035c0a6c00d7064b0035c16a412350055822380156088600558068801560892005581fa80156006e005583ba80156056a00558025801560502005581f18015603a20055831e8015609f2005582a98015605460055804f8134a009704490025c07d4009707d70025c0fd4009704450025c32840097091f0025c0f6c0097))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d7002ac19cc00ab043d002ac10e400ab0469002ac10cc00ab042f002ac31bc00ab099b002ac180400ab0437002ac10ec00ab0a5d002ac0d5400ab0443002ac0d6400ab0167002ac0cb400ab0a99002ac2bcc00ab0271002ac01cc00ab08a3002ac0154010b006b0042c1924010b029b0042c192c010b05a90042c2614010b04630042c00e41155) (ReplayFast.packedGroup 0 0xab0cb5002ac112400ab0305002ac07d400ab))))
def a20 : List (Nat × Nat) := [(6,0x3880fe07c03901c00cd060020006001e), (27,0x2aa07102fe02f014808002200c), (33,0x1c407f03e01c80e006002000c2030), (35,0x35787101c008003f81e409e03001780b4032011), (37,0xe203f41bc0cf056827c13a084), (42,0x3880fe07e83e01e20e0060027410006002680c005801e), (53,0x7102220fe07c038018008003000c005e029), (100,0x3880fe07e83e01c00cd06002ac13a091)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x145006fc05ec01bf02af059f40376196a00dd8222803760c0200dd821b80376087600dd833980376087a00dd821c8037608d200dd821980376085e00dd852e80376170a00dd818f8037607de00dd814680376053200dd82248037604be00dd806e8037e053600df84808037e17820854806ec32d401bb0601006ec10dc01bb043b006ec19cc01bb043d006ec10e401bb0469006ec10cc01bb042f006ec297401bb0b85006ec0c7c01bb0447006ec021c01bb0033006ec0a9c01bb0299006ec0c4401bb07c3006ec10b401bb0443006ec059c01bb00d1006ec0e8401bb02d9006ec24f401bb0955006ec037401bf02e5006fc245401bf089d006fc1e4c01bf06ef006fc01e401bf0bfd006fc018c01bf0097006fc029401bf003f029740376196a00dd81378037604be00dd833980376087a00dd82248037607ea00dd8222803760c0200dd821b8037607aa00dd84fc8037600be00dd864980376010a00dd82268037601be0462802fc32d400bf0601002fc10dc00bf043b002fc19cc00bf043d002fc10e400bf0469002fc10cc00bf042f002fc297400bf0837002fc017c01bb0019006ec004408a1008581f78021603a6008580e18021607c20085831a8021613060864802fc32d400bf03d5002fc111400bf03ef002fc0a9400bf028d002fc24f400bf0449002fc06f400bf0b75002fc081c00bf0ab3002fc0fa400bf029d002fc327c00bf076b002fc24a406750003865a8000e0c020003821b8000e0876000383398000e087a0003821c8000e08d2000382198000e085e0003852e8000e06aa000382218000e06b2000380b38000e1102000384bf8000e092a000382338000e0892000381fa8000e09ae000382228000e065a000385798000e18da000384528000e00d60003822b8000e05ca000380138000e01d2000381ea8000e07e20003819d8000e0006005f814d8017e0c9a005f80068017e106e005f81f18017e03a2005f80e28017e095a005f840d82b9a001b03f10006c06fc001b01ed029c4000e088a000381f88000e0886000380b38000e00e6000384518000e0066000382238000e01a2000381d08000e127a0003801b8000e0dde000382a98000e0eea000381488000e00be000381428000e0006000d8386800360eda000d8282800361996000d8511800360796000d81578003602f60b3e8005c32d4001700430005c19cc0017043d0005c10e4001704690005c10cc0017042f0005c0d54001704430005c0d64001701670005c1804001704370005c10ec001708810005c25fc001704950005c119c001704eb0005c0e84001700050005c266c001703050005c31bc0017000d0005c115c001700850005c002c01bb06ff006ec036401bb0147006ec198c01bb049b006ec164c01bb018502544036601de00d982218036602ce00d984408036612fe00d981d080366092a00d98233803660f6a00d983cd80366036e00d980c280572010b0cb50042c1124010b01f50042c1f5c010b06730042c10f4010b04390042c11a4010b04470042c110c010b03590042c0344010b06010042c10dc010b043b0042c1254010b04670042c18a4010b03550042c0fd4010b093d0042c135c010b04450042c21d4010b043f0042c0a6c010b03c70042c1b14010b04af0042c06ec010b01990042c067c010b034b0042c2904010b09090042c122c010b02b50042c18ec010b040b0042c22c4010b04fb0042c30f4010b02250042c2d2c010b01e3033c4002e196a000b80218002e0ce6000b83008002e086e000b80068002e08ae000b80028002e0892000b81828002e03ea000b83eb8002e087a000b821c8002e08d2000b82198002e085e000b86378002e1336000b821d8002e14ba000b82238002e0886000b81ac8002e01a2000b84408002e12fe000b81aa8002e0742000b824a8002e08ce000b849e8002e00aa000b800f8002e010a000b806c8002e0666000b81958002e0716000b80058037600fe00dd814d803760b5200dd80488037608c600dd84648037609a200dd82b580376035200dd804c80376101e00dd806081372012301e304c3401fe0016007f8223801fe032a007f82a2801fe00fe009180488037617220c16806cc32d401b30449006cc0c1401b301f5006cc1f5c01b30673006cc10f401b30439006cc11a401b30433006cc10bc01b30c6f006cc266c01b30601006cc10dc01b3043b006cc297401b30297006cc111401b30443006cc2e1401b30047006cc0c7c01b3034b006cc0fbc01b300d9006ec0a6c01bb05a9006ec246c01bb070b006ec25ec01bb03e1006ec0f3c01bb040b006ec089c10c900d982178036614ba00d9822380366088600d9806880366016600d985e680366051600d980a880366029e00d984d98207a016704470059c021c0167093d0059c110c016706610059c1f940a890085865a802160ce60085821e80216087200858234802160866008582178021613360085830080216086e0085822b80216003e0085822480216060a008580fa802160fae008581fa8021609ae008581558021601b6008580748021606960085819d80216130200858042802ce066600b3865f802ce03c600b38450802ce046a00b3810d802ce12ee00b3811c802ce13fa00b38121802ce04c204808042c32d4010b09810042c1124010b03050042c07d4010b06730042c10f4010b04390042c11a4010b04330042c10bc010b099b0042c1804010b04370042c10ec010b0a5d0042c111c010b04430042c0d64010b00d10042c0fd4010b0b850042c0c7c010b02670042c0bc4010b009f0042c2fcc010b0cc50042c02140167029b02a04027e04ce009f82228027e07de009f82248027e07ea009f826b8027e0812009f812e8027e195a009f82f68027e0426009f813c8027e165e09768042c099c010b04450042c0fbc010b09810042c1124010b01f50042c0a34010b03f50042c111c010b0bf30042c3314010b02810042c0f64010b03e10042c071c010b0cb70042c150c010b063d0042c148c010b027f0042c0a7c0175) (ReplayFast.packedGroup 3 0x63844e8018e0f26006383778018e00f2006385fe8018e00c60097804b80296014a00dd801f814ba013f0cb5004fc010c013f0673004fc1804013f0437004fc0014013f0355004fc0d64013f000b004fc000c013f00dd004fc115c013f00db004fc0d2c013f043b004fc10f4013f0439004fc11a4013f0433004fc10bc013f0a5d004fc2e14013f031f004fc03a4013f033b004fc099c013f0981004fc0aac013f02f1004fc027c01bf0b37006fc111401bf03ef006fc00cc01bf0447006fc110c01bf00d1006fc0e8401bf0449006fc0f5401bf01cb006fc2b9c01bf0257006fc17b401bf03e9006fc0b0c01bf0865006fc0a7c01bf0983006fc089c01bf08d7006fc1e2401bf02bb006fc2e7401bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x383e18000e085a000383008000e086e0003821d8000e14ba0003816c8000e06b2000381aa8000e000a000382218000e0006007985c2801e6063e0079804f801e605ca0079848a801e610ba0063865a8018e088e006380438018e0066006382178018e0886006380b38018e01a2006381d08018e127a006383008018e086e0063821d8018e12aa) (ReplayFast.packedGroup 1 0x3865a8000e051a000380058000e0532000380218000e0622000383398000e087a0003821c8000e08d2000382198000e085e))))
def a21 : List (Nat × Nat) := [(1,0x1c407f03f41f00f1072038018008002880c005e011), (5,0x1c407f03e01c80e0060020006001e), (6,0x1920b70500274132087), (47,0x3880fd07603801800ae054827413208a042018006002d015008002200e), (49,0xbf057e0e203801800a904001fc0f203001780b404001f00c8058024011), (63,0x5540e203c415e05001c00c005a029010006402200c), (66,0x1e20e406e033c19a0b70548274132085), (72,0x35019e0be057828013e09a), (89,0x2aa07100a003e01800bc05a02000c804401800a), (108,0x6af0e203901c008003f81e40e206e0300134060011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x43b000cc19cc0033043d000cc10e400330469000cc10cc0033042f000cc297400330443000cc059c00330447000cc0344003303a1000cc112400330445000cc038c00330195000cc0c64003308c7000cc17dc0033063b000cc0ab400330791000cc0b9400330011000cc115c00330027000cc036c003300e9000cc00cc0033034b000cc0cec003300c1000cc02fc00330089000cc2e5c0033040d000cc1384003302b5000cc113c003301df04d14004607aa001181e580046055a001181c5800460886001180b380046088e0011806880046087a001182248004607ea0011822280046086e0011812f8004613f200118008800660502001985c080066090600198651800660fce001982268006601620019809e81d4a002304450008c20dc0023020b0008c017c002300330008c00640023001102284017e0fd2005f82238017e0886005f80688017e0892005f81518017e0182005f84cf8017e101e04628019c0f2c006704430019c0e84006709690019c24f40067056d0019c19d4006701790019c0e9c0e350003865a8000e051a000380058000e0532000383008000e086e0003821d8000e0086000383398000e087a0003821c8000e08d2000382198000e085e0003852e8000e088e000382218000e06b2000380688000e06aa000380028000e127a000382248000e088a000380198000e0006005f804b8017e170a005f80438017e063e005f81f78017e00be0063814d8018e1202006383818018e1782006381ea8018e106e0063842a8018e050e0063831c8018e04ba0063812b8018e0fca006381448018e12f2006382b38018e03de00638142814ea00bf0cb5002fc180400bf0437002fc10ec00bf0673002fc10f400bf0439002fc11a400bf0433002fc10bc00bf0a5d002fc2e1400bf031f002fc0a6400bf0311002fc1f0c00bf042d002fc111c00bf0443002fc034400bf02d9002fc027c00bf0343002fc017c00c702e50031c245400c5009f82238027e010e009f80198027e127a009f82228027e0886009f800f8027e0fe2009f84988027e1932009f84898027e0fca009f81c88027e016209ce802fc32d400bf03d5002fc180400bf0437002fc10ec00bf0673002fc10f400bf0439002fc11a400bf0433002fc10bc00bf0a5d002fc2e1400bf031f002fc111c00bf0087002fc00cc00bf02a7002fc112400bf03f5002fc111400bf025f002fc09bc00bf09f9002fc017c013f0483004fc0214013f0295004fc22f408c50097865a8025e0066009783008025e086e0097821d8025e0ce60097821e8025e0872009782348025e0866009782178025e14ba009781aa8025e0886009781ac8025e02ce009782248025e07ea009782238025e088a009781968025e15e6009781388025e18da009784528025e00d60097822b8025e05ca009783248025e07aa0097814d8025e0c9a0097803c8025e106e009781f18025e03a20097827c8025e045e0528803cc0a0c00f301ed003cc194c00f3053b003cc0a140acd) (ReplayFast.packedGroup 4 0xcd0043c05e4010f04750043c00cc010f08690043c2954010f0a4f03b44018e088a006381f88018e07aa006383f48018e0892006381fa8018e09ae006382d28018e0d6e006380318021e169e0087813e8021e03de008786538021e07fa04da8008c32d4002300430008c19cc0023043d0008c10e4002304690008c000c00230a990008c0cac0023038b0008c0ccc0023000b0008c1804002304370008c10ec002304330008c10bc00230a5d0008c22040023097f0008c1254002304670008c18a4002304430008c0d54002303a10008c0d64002300050008c111c002300e30008c0654002303190008c231c002305f70008c18ec002303cb0008c1e44002302e50008c0044010f04570043c007c010f00330043c022c010f00890043c1344010f06710043c15ac010f0177057140066196a001981c5800661352001984a380066051a0019814c800660ce60019821e800660872001982218006602ce001982248006607ea0019826b80066088a0019830080066086e0019800c8021e0536008784808021e07aa008781f88021e004e0087822b8021e01d20087819d8021e170e008780318021e038a0087827f8021e12520087812b8021e03ee05348031c0f5400c705a50031c318c00c704ad04bc4009e07aa002781fa8009e05520027812f8009e13f2002785dc8009e0a560027843c8009e027a002784288009e02ee002781578144200330cb5000cc0aac0033038b000cc262400330601000cc10dc0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1181598004615c2001180cf8216a00070cb50001c0a340007000b0001c0a64000706010001c10dc0007043b0001c010c000706730001c10f4000704390001c11a4000704330001c10bc00070a5d0001c0d54000704430001c0d64000701670001c111c000700d10001c0e84000708810001c0c44000704490001c0014000703f50001c0a5c000709690001c24f4000704450001c000c002303330008c2a640023032b0008c251c002309a90008c0e2c002300190008c0044003f029b000fc01a4003f0901000fc00f4003f03f1000fc009c003f0457000fc007c00a708170029c018c00a702810029c257c00a704b10029c2d3c00a70b910029c014c010f00890043c0b0c010f01ab0043c0264010f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43d0008c10e4002304690008c10cc002304430008c0d64002301670008c0e84002300050008c111c0023032d0008c2a6400230af30008c01cc00230be50008c0d2c00230011000cc115c003306c5000cc06ec00330197000cc067c003306d906604004607aa0011843a800460536001182238004608860011855f8004616fa0011813980046048e) (ReplayFast.packedGroup 0 0x8c14940023000b0008c19cc0023))))))
def a22 : List (Nat × Nat) := [(1,0x7101fc0fd07c03c41c80e00600200060011), (8,0x3b59a1ccba1c407f03f01f00f1072038018009904001f40f2074030010006002c), (19,0x35819741fa0cd05d82e014009d04c82000f207601800a4048011), (25,0x38808003f81e40aa03001680a804800c), (47,0x3581a1c38817e07202bc14c08404001fc0f202b), (60,0x2aa044016e0a004e826410e05002680c002200e), (79,0x155038805002680f806002f016808003e011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1648 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1648 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1648 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1648 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1648 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1648 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1648 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1648 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1648 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1648 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1648 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1648 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1648 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1648 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1648 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1648 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1648 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1648 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1648 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1648 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1648 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1648 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1648 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1648 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1648 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1648 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1648 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1648 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1648 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1648 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1648 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1648 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1648 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1648 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1648 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1648 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1648 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1648 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1648 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1648 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1648 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1648 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1648 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1648 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1648 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1648 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1648 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1648 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1648 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1648 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1648 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1648 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1648 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1648 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1648 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1648 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1648 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1648 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1648 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1648 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1648 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1648 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1648 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1648 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1648 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1648 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1648 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1648 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1648 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1648 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1648 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1648 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1648 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1648 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1648 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1648 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1648 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1648 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1648 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1648 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1648 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1648 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1648 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1648 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1648 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1648 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1648 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1648 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1648 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1648 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1648 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1648 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1648 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1648 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1648 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1648 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1648 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1648 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1648 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1648 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1648 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1648 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1648 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1648 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1648 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1648 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1648 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1648 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1648 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1648 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1648 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1648 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1648 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1648 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1648 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1648 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1648 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1648 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1648 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1648 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1648 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1648 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1648 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1648 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1648 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1648 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1648 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1648 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1648 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1648 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1648 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1648 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1648 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1648 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1648 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1648 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1648 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1648 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1648 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1648 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1648 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1648 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1648 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1648 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1648 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1648 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1648 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1648 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1648 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1648 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1648 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1648 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 19, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1648 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9747) : outRef i%2≠0 → outRef i/2<1648 ∧ newAt (outRef i/2)=i := by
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
      · by_cases he133_143 : i<9152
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9747 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9747 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9747 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9747 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9747 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9747 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9747 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9747 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9747 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9747 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9747 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9747 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9747 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9747 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9747 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9747 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9747 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9747 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9747 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9747 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9747 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9747 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9747 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9747 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9747 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 48, newAt (1600+i.val)<9747 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1648) : newAt i<9747 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
