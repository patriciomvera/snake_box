import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x42b64048f923d9251095a200104644c63fa8f8e3cb8eee3e28f5e3ca8ee91740ff434f43190c4430e3e13e441eb07a86c98f563c88ee097c14a23c78edc3fb0fe4b942e7033e0cf0b962e5433b8ed898407741dc25dc1db076897525d01d914c452414703fc0fb03030ae42b806cc1b0 else 0x461518e5de508a42755725d3d09855bd76b8ffe3f48fa63cf3a98dd45858ccc334ccda33296be56c4b3d2d30b3b2d195fe55895a88fa051557f551c100d57d55e55788ef82d153d94ef07e41f754623f905b816d54094fc53dd4f536ccdbd370d21936c935e36ee4058f963da511cb6e) else (if page < 3 then 0x6b65a22688571e5c7d7205f117c790d643490ca42f90624038fb63e08f4e3c590ce43190ba424900a3ec8f7e3d25b354665b094695b1178490c23f68fae3de8f456b45a9538e4e756a44e856a65dc642c909a4239076415903e40990023f58faa3dd8f423c24b152ca5ddd62c4609192 else (if page < 4 then 0x6fbe2b38abe2ae6dde2f16dd62ef8bb9aee8a8da6c8b21a698b0a2c15431514544d5127e59f9e84cdf9284e5f9484bd41f503dd15836a0458145a62811da618119ca87345dee723dce9787dc997ba5cc57ae9f177ae5eb66d59e4076c1ad07121c446f59bd86cc1b2d6cadad76b95add else 0x56fd58555d152453993e34bc92dc493519743690a13e78ec537c8cde2eb4993101435a0b501fb05c637d8dfe3818eae3a1886a21988923648d9a39f8d6a359871635087121c78d4639685323138315ffd7ff1fb78da5f507d79f4f8c31f4e8d81e948b9de928d25d4070f96435919645))) else (if page < 8 then (if page < 6 then 0x4360f9c3e6d76c541d7502ead5812ea56bf56009905a8150354055005a1410c45e8cbe45d8b374204b214d68b2b246cf5124414a24f889143d30f4b4bb0f473d1090e24243530d0430506c8119919e2a053b583460a981f60057ff5f917e05e317855df17725d6d7315b396c55ae568c else (if page < 7 then 0x70b1a167f421ce6e80b738c462ea24aa2d939c13d08e2e3a8838e2f68e5639180ae2be8af62bc8e523888e15ece7b35dbd76f1dbb8b2634875fe2ba8ae62b88d2d9687d061fb79aa0af795219079860a8758202e75e61e975ee17c6d6db2e68a1a2367519a8662d97e68a59805a257dd else 0x61660ef83ae36760961cb67ac27758603974e44f274ec515f17994a752f1ac751f117c8ad18387458b719184a5b6b71c2e6681c2b012402606192c2524562144d4b3f24ac87b23fd34f47b901b3108a5a5d2d681000005455697fd609981a917245b91664569156454914e45000b0152)) else (if page < 9 then 0xf8820a53194c911a446711c92a959392bc4ab12ae0d9c25522f0389237039008459c2663a2268875c0a6e29f697fb632a89a626a89b623d76f9aa68335ed171cdc776f461e887861e35b19eae896a23e772c28c5aa9ed87025a7070a83d56b25a7c69bdfe77fae1e27175c0f701a000 else (if page < 10 then 0x46a955b569501d5af535147c16702aee2170e54b8307da30066659ed6940f1f236838c4d28f8242ec96b25a8f7b37194b47ac5fec697db4666ddc306d153ec0bc61c67b16189680d8d42bd8cc0235129122e498e4f2929a0cb88ee68654cb0a816d3527038a39b8f0d3ca42830f293ce else 0x4e294532340cd407850a45a8c58515b49d680d80693ca035d2d5167e12184703cc926805a516158b960b876c3335ef9c805cdcc620a9a4623c188b53cb8aee4db82a1066d0d3189171852b98ab2a2e1dd0228384007007791a46474b9966a1001e8c78e09397fa145b7faa1de0321673)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x1894a5c359cc442188ed83b64ce1886daae1e848d35f643c587954db1189eaf58f428b1240ccd2d0d0d483c0aa225221cf67c238f8d0ce4c0eb05435d741d52d2e30e374a1d281854f10245bff0f48e49663d34b861173c0da96a90f2104811e077049646781bfcf84526863b4aac8e7 else 0x2d3940964e985e6e0e330632004a6b3589f707d89c628583a4dd017653fda998d1809252fd4a955914bd49c541b89713bd82e0ccf4a40a5d88517633d4dd1e243e23b3ae0eb070690855a5948e3c31cf18c34c5c870a3231205cd332fe2304cd169021849258b3c4a52d01cf30f5013e) else (if page < 14 then 0x6a022fb5a3595315388b749ad2d92d05ab44b6806d151984a21ad022015c0ea4994e10140548d63653ba0dad84850e936f4acd916797c1882c78b532a14c76893d3875129c8736f9ee47d75cf0335831e725d2eb7d5407c018103b06043396beda597f9230b5e5184d4dc932f50fd85b else (if page < 15 then 0x5d5d33261d12de02398cd64ad8817f6630189398f47245e87893588f8929891646dfe27f8613c64e1f7b8c21f597a4e17b648613d79bd88a657a31a812631b8306326684e3458d4e1497ed632f8e0cf3583193d42c1446b6df844e517d91d040d15c4b7583c455e35200bd336210898d else 0x6fe576086e62e279580b8024c45f8a960ac79f19337b25e5c78dd7ca61a515b63683df7334b0766793bb53699ee54161a60ac0af108a622d372950623542a50945b9a83a175a583d36c6cf09232eb1fee87445e5633e044834996f5dd644e59b99b667e9c4575743c90305c23728408c))) else (if page < 19 then (if page < 17 then 0x376cd7d55a09b272ad638655d2a17460e5d4a5dcf4413d7e803c4148632624b7395cf54a7a1b26480e1941060e964a99557ea43321220dd80cc40db036619872f1a556dec08478e59cc6de9ca07871aff3cdd42c68e0ec43ad014c608dac08245c9f05ce1a24ab507d098c2db8b8e20d else (if page < 18 then 0x623a0a7724864c36f22dd55b19b31b619c92b88ca532c4a75617483c8aee37b73d9c7d4090b1f6a89efe7242216528dcbf29d21b625599127d6a20c323c73478ad40200ec0a754d953e86dd43535da1372964c8b63e4802135e13624c03dc6a36249042dc8a03d04a66b5199d7724c9c else 0x11e605658e8f12121213b0398d7a01884382c0810152d904a4a54af24dad4ab64ecdb44a740d3615135c097d2e152b19f32a6434552b432c32b104d011004864f506b6c6567f13f4c8a396963b4ae49727e6d4e0114a319865dce61aae19a31f1fa18235e1a73b61a14b518ca6241e88)) else (if page < 20 then 0x50914253f98c0728591a7348cfee288530946ccd2c26d4bc32750cfa304130b27c4a3428b4c164c411c234f8ffe2f8058217bc5e01670603170c56a54e8d162ff8fd7283169c3aa036f72e848d055917f39018271e014c8459c18c84e83dd05392a37d81f38454df6a8706215868e131 else (if page < 21 then 0x50286c43adc0cd3c78cc801444a95388e9f51f494766518b738f12234888b302f054d453540cc2a24ea04e08ec338ed381391c78265680da1261e8d372cdcc1bc595265114e41b1d8fb12e862618822682448172188501a47b11ed30fcd65295ca55508d1eb406631789c627089c95fb else 0x91bd17017c40d7455917245cd73e2fc4d932ae085f7c51151737d47e45a117b3f2914e464d14d46611364a4d16c89b85111c818aa16898fa)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x47399002bdd1864c50ce14318ca337c14f25de07157ff58f75448d072a20bdc38f4ac238b101f038975985ed1cf034ca9e3bbd8fd73dcef432520f573bd6b601900e04730cac0d4a366467c0542a7cce003851a52d18632039c0fe29d11af323438f3320c0d32785911c5907030311b8 else 0x12c0ce492b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b0ee492b24ac5ee24ac33a24ac92b195792b1fae92b24ac338a4ac92b24ac29fd28d92b1c7c92b24ac155a4ac92b0a7e4bd24ac92b1a0992b24ac92b0ca5521cee3782a4ac92b24ac8d9e4ac1c500004734b372339768) else (if page < 3 then 0x92b104a92b24ac92b24ac92b24ac92b0a8092b24ac92b0ce592b24ac92b24ac92b24ac92b24ac2a364ac2a5c0e892b24ac2a8e4ac92b24ac92b08da92b10050340cdf25f00e337d64ac92b24ac64ee4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b101e92b24ac92b24ac else (if page < 4 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b11a692b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b110f92b24ac92b24ac92b24ac92b24ac92b24ac5ddc8fc92b24ac92b24ac37d24ac92b150d92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac))) else (if page < 8 then (if page < 6 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else (if page < 7 then 0x92b24ac92b24ac461e4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b00ba92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b0c1c92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac5dee4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac)) else (if page < 9 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b119392b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else (if page < 10 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac03d64ac92b24ac92b24ac92b24ac92b24ac)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac) else (if page < 14 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else (if page < 15 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac))) else (if page < 19 then (if page < 17 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac16ba4ac92b24ac92b24ac92b24ac92b24ac92b24ac else (if page < 18 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac)) else (if page < 20 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else (if page < 21 then 0x92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac else 0x24ac38ae4ac92b24ac92b12e092b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x13a05d01e807c03c01d80c805537097cdc23f3708ecd816c03e01c00dc06402600b4d816c07601f00e006e03200b7101880b4023c406202d014f101880bc05b2f096cbc23f2f08ccbc2232d08fcb423b2d08ccb4223c40da031016e202d0158037580b405600bd603b01680af580bc05a02bec05e02d015ca423f9c06e02f013e7014809c00fb80a404e0078403e01d008c7c23b1f08cc7c2237c03e01b00bfc036017007c742331d088dd010807401b7403a01b006c201f00e806ed80ec03e01bec03e01b005f601d00d802ed807c03a01bec03e01d00dfc03a01b005c642235c06e01f00bd700f805c00fb807c02e007ae03700c805eb806402e007dc032017003d700f806402fb807c032017f806402e0079e02f00f803e780bc02200f9e01f008803e680b403a00db403a011006da01d006802e48064022009a4032011004c9014802400f48064012007,0xa5d09f909e309cd09b7095308ef08c108930865084f08390823080d07f707e107cb07b50787075a072c06fe06d006a3068d065f0631060405d705c105ab05950567053b0525050f04e104b304860458042b03fe03d003a3037703610333030502d802aa027c024f022101f401c8019a016c013e011000e300b60088005b002d0000) else (0x71036819405bc40da06b016c081e40e2069e206902480a7c81c40d2029f20710348127c81c40d2065e206903380a7881a40ce049f2071034819ec212db084a6c211fb08467081740b2021be05b027807ff81840be04ffa05d0268077e81740aa01dfa05d02d8076e816c09a01dfa06102e816f081740b604df20590248067c81840b2019b20570248067081640ae019e2061028813f8814409e049e205102781369e11fa701b80bc050027812808c00ecf02f814409f9e051027811ee813408a00dd605b027812f5813c09a04bb604f026812e92111d2049022802748164092045d20490238116b813c08e0079e049023801f3813c092047a284af140ca045002e2815408a005c5032815408b8a0550268117140ca049022e28154092045fe03f017807ff80fc06e01ffe03f01d807ff80fc07602ffc07602f00fff01f80ec06ff80ec06e01f9d84be7611f9d8477f81ec07e03b9d02e807c03c01d80c805401a,0xb030ad50aa70a780a4a0a1c09ee09c00992096409360920090a08f408de08b008820854082607f807ca079c076e0740071206e406b60688065a062c05fe05e805840555052604f804ca049c046e0458042a03fc03ce03a003720344032e02ff02d002a102720243021401e601b8018a015c012f010100d400be00a8009200640000)) else (if page < 3 then (0x648264122089c9048822410f52091044821e040f2071030c081f40e20618103f81c40c30207f03c81c6040fe07d038dfc2fb7f0bcdfc2e37f0b0dfc2777f096dfc23f7f08edfc2337f088df42f37d0b8df42c37d0a6df425b7d08fdf423b7d08cc081f40f605dfe07b03580efe81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc84a6f211fbc8476f2119f20770348167f81dc0ce057f207702b80dfc81dc0ce037f2077033815ff81e40ee037fe07903b815ff81e40ee067b88586e214fb88536e2149b884eee2137b884bee212db884a6e211fb88476e2119b88447881a40a20318103881a40630207103681a7f81c40de04fe206d02680b7e81c40da02d,0x82b07fc07cd079e076f0740071106e206b3069d06870671065b0645062f0619060305ed05d705c105ab0595057f05690553053d052704f804ca049c046e0440041203fc03e603d003ba03a403760348031a02ec02be029002620234021e020801f201dc01c601b0019a0184016e01580142012c011600e800b9008a005c002e0000) else (if page < 4 then (0x3b419a0c5046f6837419a0c5ed066832c18bba0cd06583176c19e0cb045f5836c19e0cbcf066832c117d60cf066832f6c19e0cd065e4831c18a089d9064831c18bce0cf063821f9c1ae0cf063e7832418e087e7067832418fae0cf064831f9418a085022f2835418a045d5066831408baa0c90628117fc17e0af04fff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb057df82ec15e09fbf05d82dc15ff40be05e02ec1640aa01d7d02f01760b20550268075620af0548247ac1760af055d882bc1520a7e705b82bc14f6e0a9053821f9c15e0a9053d782a414e087b705782a414fc20a104c82478414209d048f0828413a099a104e8264123c20a104f82478414209f04cd0827c132091e1050827c13b4209f04e8246fc14209f04df0837414209ddb05d8274137b609f04e826e7c13a09b045f08364142099d705b827c12f4209104682273c15e091047e7827c12208fa104e824411b9a09d04882373413a08d045e6824411a08b9d048823411742099048822724152099044e482a4122089,0xc0e0bdf0bb00b810b520b230af40ac50a960a670a380a0909da09ab097c094d091e08ef08c0089108620833080407d507a607770748071906c3066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x19a04dcb025e481271c08f7e03fb901cd980cec40635e02fad016d580aea40534e027a1010cf807e7403b3601b9700bc680362c0171200987003c28016020fd07c8386020ff07c8386020ff07e8386020ff07e83e6020fd07d83b7fc1f60db05dfe83ec1b60bbfd07d83ac177fa0fb075836ffc1fa0fb06dff83f41f60eb8083e41d20d9f907b83a41b3fe0f707382dffc1ee0e706bfc83dc1ce0b7ff07c83dc16ffe0f907b835ffc1f20f7073ff83bc19e0affd07683ac19bf20e907382a6020e106c8287841ba0d9050f0837c19e09f8083f41c20ddfd06e833413bfa0e106e8277841ba0cd04efe83841ba0cddd06d833413bfa0e106e836fe41c20d904cfc83841b20c9f906c835c133f20e106c835f841a20cf048f703781a00cf065031811dbe0cf065813fbc1a20cf027ef834419e04f,0x9990984096f095a09450930091b090608f108dc08c708b2089d08880873085e08490834081f080a07f507e007cb07b607860756072606f606c6069706680639060a05db05ac057c054d051e04ef04c0049104620433040403d503a603760347031802e802b9028a025b022c01fd01ce019f01700141011200e3008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x7b03580afb819c04fa40ce027ee069033e9032811758197d816c037ec0b604bba05b00dfb02e816ee816c097640ae017ee05902bf502a8116e815408b640aa045b6055a201900a804c0240114009f407a02df405a01df407602df203900cf901c80a790148067c80e406fc80dc033d402bd404b28057a80f7a80e7900af2025cc04bd80dc0679405a025b4052025aa01d00af40320159602b005d601b005d600d005ce009003c500480178b1c0f8a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7b40dbd606be9034f3819f940cbc2061dd02eed816f640b3aa055,0x6fb06da06b906980677065606420621060005df05be059d057c055b053a051904f804e4048d046c044c042c040b03ea03ca03a9038903750361034e033a03260313030002ed02cd02ac028c026b024c022b020b01eb01cb01aa0192017c01660150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 7 then (0x3b81760b0057829811dcc0d6064031c10dfc0fc07803841bc0dc06803001410007c83941b00c505c6e02e413a09a0464e80f403e01e00ec05401ae2839419bc507283263c04f01f008003e01a00b71419a0c9b002000c205e02e01400417803c81d80e807102c00e3e41ea0e5fd07c83d7ec1d60abed075832fdc1de0e7ef074839f9418a0a5f50728317b41ca0c5e90728317ac1cfd60e5e7072fd836c137be0db04dfb835c12fbe0d704bec835c12fb20d7063ef83641afaa0c504afa835418bba0d5062ec835418bb60d7e406a03301900c50427e82f413bfa0bd05dfc82e4133f20b9054dc82a4133f20b905bdc82dc133720b7054fa02f01700b20520253d414b4a095bd05cd98256ec16e0b3ab04d822e6c11a08bc7044821e5c112087c505282171412a085c50468217141120858b043c58217c81d40abf40f2075,0x9f209a9096d08fd08b30877082007fd07da07830760070906b20690066e064c062a060805e605c405a20580055e05490534051f04fd04db04b90497047504530431040f03ed03cb03a90394034b0329030702e502c302a1027f025d023b01f201dd01c801b3019e017c015a0138011600f400d200b0008e006c0057004200210000) else (0x1980ac04e0234114084fc07803b41d40e40567803b41d40e406602b2000fd07d03b01b9dac2000fa07b03b81bc07e8003e41d00d506282e38a0c9042c600ea0580100064011ac41aa06102f813e3803b00f807403200cbc02000f2071033816006f2c02680f006002d01500938a0b701bdc00e206b034014009e030016db024006c0108003f81f40dc06c02f016c09a03e8003f81e80e206e03601a00bc05001f7c83a01c20cf0648318111c505d80efab1c0c0e206d033011405b0007f83841aa0d00678317201500980448218109dc0cf05f02dc15e0a9048ce817403e01d80e405401ae046b1b4c09800c7203501980c50548244113da0eb05802bc14c08eb705782a4122085ee05f02bc1540a60477202d015006e02200c805c014004aa800a0030012aa0214014006f007403001700ae05602a414c0a40185f010007d03a01b00b803ceac70303881bc0c804f9601c40ca03b01780b6f007d03c81c40920198003f81e80ec05e01f008003e01a00b5140e405a02b01500257903a00f007003201200531b17e416c036c6c5f905700bafd1744150028b5057f04e0072d415fc130018e5870307201936d1ac41a8054eac72d07501aaaa022810800a00268832e8320091dac1f0078ed60fe03f76b07e01f3571a1f44197f4319771b17ef1a17e6fd174efc1746d315feaa021810800600247008a03c0100074034005,0xfed0fa40f5b0f120ed50e7c0e320e0f0dc50d860d3c0ce50c8e0c6b0c070bd80b680aeb0a950a720a1909c20979092308cc08b4088f083907f007b4076b06fc06ca0698061b05c40578052e04e40467041d03c603940362033002fe02cc029a0268023601f701c501a0017b0156013e0126010e00f600de00c600ae009600570000))) else (if page < 9 then (0x5300d805c028013409400c88014006001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017804001f00d005801d1e02f00f804001f00b003ae007103701b00d00500185c010007103701b00d0050b802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184400a0030010004401c00c8c016007002000c80500111802c00e004001900b00523803c01000740340140064700b803c01000740340148e017007802000e80500191002800c00400110060023141780a004e826810ba00c5050024411c0858003f41f40f407602ee000fd07a03b01b80bbe105f027c1340960476e028013a09a04a0233f81800bf05d02d813d0007083781b80d00504001c20de06e03601a10107e03e01e00e00604041fc0f807803801810107f03f01f00f00604001fa0f40760370179c00c00508278138098e805c02a414c0a40447d03b81d80eb06502abf01800bd05d02b0139e00c005882b0150090f006002c415c0ac0487603701a00cd0650232000f907b03d01d00b8f907b03d01d00d805c4001f20f607403601717c04001f40f406c02e7d03781b80db065026bfc1f40f6077037817d0007e83e81e80dc05e7c03641ac0d406402625006801800a404c008bc02000f20760340163f01ba0da06a0330139bc0be04f826812c08ed0058024411c08c0447702c015e0aa053023a5806c01800b405400ce806c03401920c60446802c01400910470223401400910470230111c20de06e03601a00a08003841bc0d80680282000f907a03a01b00b8c005082781380980486f02f814009f04b023b7814009f04d025811dd00b805802a414c0a4,0x135b130412ad125611ff11a8115110fa10a3104c0ff50f9e0f470ef00e990e420deb0d940d3d0ce60c9d0c540c0a0bc00b770b2e0ae50a9b0a510a0709bd0973092908e00897084e080507bc0773072a06e00697064d060305ba0571052704de0494044a040103b8036f032602dc0293024a020101b8016e012400db009200490000) else (if page < 10 then (0xc6c0b605700d805d97c190048d120cc0265f805400a36d83680b58d016c036c680ae0176b106b03500ac0548c01600aa037010007c0330007e83d01c20db05dc7007802000e806803200ce284e80f403e01e00ec06e01a9b02d80ec03e01c00dc0640078003f41c20de06c033c19b7609f04e824410bc50668217b81bc0d0067832812e0879401c40ce03701800a40491c02680f004001d00d00523805c01e007c03a0140067b039c17c0b705902a406d7903b01b80d0067023009ae207a03701b00d604a0155e40ec05e02c015c08c016b881d80bc05802b811802d1103b01b80d0067023009afc07f03e81c409e03b00fdf80fe076038818409e03efa070836c19e0cd04d7c83841bc0dc0680283a01700b0054829010fa00b0050026c12208bd806282e0140099042f702f815e0aa054823aec14009d04a02441177a03e01ec0d405a01d4a80d403a01700ac015fe0fd07c83a016ff80fb07502e8137fc0f7073035816dac0b604c025c10da809c04c02541096004001840bc04f02480800333a05d01fc0b603e01d80c803b18034812408a03801000640297006782000e206c02f813c0611802480e004001900b0052f008003c81d00ae03800bde010007903a017c0ae038b802000e206c034013c0611c02e00f004001d00a002e3807b02d80f004001d00a67832414c096047022010f7e03f81e80ec07102f00fa9006802c01400920460045f810007f03d01d80dc05ebe02000fa07a03a01b00791c02e00f003a01a00a0032c008003081780b00500104a00d003801800a404c0249601b007803001680a80492803400e006002901200225806c01e00c005a0240065e010007903a01a00b0038,0x1350131112ec12c712a2127d1258123311f4119d115310fc109810340fdd0fa10f7e0f280ed10e7a0e230dcd0d760d1f0cc80c710c1a0bc30b6c0b230ada0a910a4809ff09b6096d092308d9089d0861082507e907ad074906e50681061d05c6056f051804c1046a041303bd0366030f02b80261020a01b3015c010500ae00570000) else (0x2f008003e81e40b005701bdf010007d03601840b603b8c01600ae03701000640297c04001f40d805500ec600ae049010006400f2c03e819406002d0155e00fe07903401840af74813809000e0042e902601200180085d204f026003c018f907282c01520a6d6255408f03500bc05401f008003e01d0070013881b80d806802800f006002d0150092800f006002000e80680280110070033881700a004d02500b404001d00d6b106a01fc0f607903b81900a91e02b813c07c02000f806401d1e02f00ec04001f00b003a5807103580ec06002d0125c010007103701b00920450184b00d804501e00c005a005b802000fa071034013c06002deac71707503980e206f027eb1030817c0a804fff07e83e41ec0c905c47007602d010007403200bd620f00386e02f013a09a04a02475881a80cc0648f82000fa06c02e00ec04001f00ed540148064014009eae6b1d62023d620139601f40e203b01780b40490007d03601840aa05001e00800337e03f81e80dc05702780f806f55004e00d0050026aa047007602d015808003a01a00363405702b007602bafc0900086b10700182fc08003f819c0ae04f01f7c839c1900b005482901300900424700fa05b01d808003a0198003e41ec0e106a82e2aa013c02200f002554088014009e045018008002200cd403a01700ac02400a0030013ab1c0caa812e037019007c03001780b401c004ed47038f017809e03e010007c02c0119d02e80fe05d02d80f807803b0196b102d01580a97c04001f40e804d02280f001b0007c83841bc0dc0680267841bc0dc06783241400998003e81840b605001f00ec04001f00b7f83841b80d80680282f808003f81f40d805c01dfe83841bc0d80680283f41f20e80708360171ac4aa80d402a007c03a01b00b801358835c0b4054,0x148e143713e01389133f12f512ab1261122211e311a4116810ce10520fd60f670f010e9d0e460def0d8b0d340cd00c770c380bef0b980b730b2a0af80a870a480a300a180a0009a9093908d50896082307e407bf079a074306d3067c063205f30580051e0484046c040803970365030102aa025401d7018e013700ee00a500320000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0xba00900085d004c0062e8027803d74013801cfe07e03e4180011ba05a70115d22d4808ae9169c13c02200f7f83f41e80e106e02efe01e00e406402e01600a90520222e80270130021008c001f40f205701b8080032014d620738003881b80a004d01e00c005a0240064001fa0f907b03601718d016c0ae03f80fef017007c03b010007c03a0140077e83e81bc0db067833413500070835419e0c5050013fe81c40dc06802800c00520260044780c204f01f008003e01a0075f010007d03a01b009a01db002000c205e02e01400337c04001f40e807103580f0057f80f0076839c1590006102f014009a02d00e80666c0b603b00f806e02600b7c83d81ca0e106282e32f871410b97c38a0e5cbe1c506aeb10b002000f206102a013c0920208e017004001d00d00338a0c0028803f2f87140cb1802c00e004001900a001f5881e40b405900cc001fa0fa076038419bac40be054027807e000f907a039c18e0b8e284001f20f006a82e015197c18a04c0240116aa013c05e00f0026c832418a0b0050024411d2c03600f006002d0148032c008003081780aa0450106803141600910470217e41ce0be05b82c81520368003f81f20e507083141700b6eac70307303900cc064bc05c01f00f004001f00e806801c00ceac7030bc03900fe07903881a80c80588003881b80d805001e00c005a02400655404001c40ca05001e00e005a029b803e01e00dc03e01d00d006401d55022004f02480c005a020008fd03a01c40dc06102680f006110027812406001f00c80465806c01800b404801d008dc40ec071033813c092026be01fc0fa07403881ac0791c03e813404001d00a0046e007d03881b80d00500184700fa04d016808003a014,0x13a81383135e1339131412d812b3128e124f12061196115710f410dc105f10150fd60f670f110eba0e4b0de70d900d390cd50c990c360bdf0b960b710b4c0b270ab40a6a0a3a0a1509be097f093508f608ac0855081607d70781072a06d3068a063405d0058405080488040b0398032902c30261020a01b3015c010500ae00570000) else (0xd620fd06a034019e0a003c8164033d60db05f02ec11603aee06782f81600af0530213a018a0b705802a412208a04268033c18a0b00500244119f60df06b0353b81a00be05802bc14009104257e01b806402e00a0026282a412208a044e7827c11e084fa077039c1bc0dc06a034019e0ca04d023b3c12208f0426782bc11e0848a04302135885f810007f03701900bc05401f00df2f871400b97c18a071028813c08bb00a004c8258111dac2000ff07d03e01dc0e606f035b58974013c084027803c009ac42fc08003f81f40dc06402f015007dac42fc0e406a02000fe079032015009e03ed6217806b035010007f03c81a00a8049d6217e06a02000fe07903701900bc05401f75638185c010007d038819009e0490187e836c17c0bb059027c075fe0fa07c83b81bc0bebc02000f206502c01140710007c83d01c20c9054d8010006102f01600a001d8003c81d80e206c034016009e0308f017807c03700f8074034019ff07c83d81dc0e106782ef2f87140d4066bf45d105602a004bfe0cf05f02c015e0aa048dd204f027013001e00ac001fa0f9075837017974813c09c04c024004374813c09c04c0184043bc0b7050027c13408ed6207103501a408a029cbe1c502d015af808003e81c40ca05c01e4001c40dc06802800e00600290130092000e106c033c13e0918003f41f40eb07083363805502280ec04001f00ec001fe0fa077037816ffe0fa07c83d81dc0e1067c780bc037017808003e01900772035019e0cc064831415e0a904e8246f808003e81e809a02d00ec001fa0f4075832c179ec0be05b829812c036cbe1c502aff03e41ea0c0008c600b005501c0080032016cbe1c506603235884780ac05402780f804001f00e803b8185e01f80f807801c8092019e283841aa09f048c001c40dc06c02800f005a0290064b007802f01680a8022005,0x152c14b91470141a13b71361133212cf128312471218118e115f1130110e108e1069101d0fe10f6e0f150e950e080d880cfb0c7b0c250bdc0b850b3b0ae40a740a1009ba0988094908f308a7085d081107c5077c073006fe06a7062a05e00596053f04f5049f043b03be0367031d02d402af0273021c01ea016a010400c700570000)) else (if page < 14 then (0xd805b82741320910444041f60e006e835019997438a0e502af2033c17c0b705802bc1097481380980480054021780b003e01c008003e01a00c80580297004001c40ca04f02280c38a0cd04f824406397438a0d606a01840b204c00cf402c01520a604478030015c0ac05400c6aa04780bc03b01b808003e00e0025a82aa8240024010de06b03401980b6050027c13809804882201097e04001fc0fa06e03201780a8037011007c02571068028012208e03400f007003001680a80535500bc05c01f00f003e01d00c8038018004d6255408f02100a804f01f00dc04001f00263405b02a00fe07903881b80bc05001f00c35881e40e2064030815009e04901800831a02d81580a803400ec070030017803b5887142f807f03e81c40d406602b00f3901ae0d006783281920af04b8212fa07d03c81c40dc06c0248114071780b803e01d808003e01d00700334016e09d04c824411c0880425f810007f038816c09e03e01ddf810007f038815c09e03e01be5f0e285c00fe07d0388140061dc0de05f02c015e0a004f8213fc1fa0f9072036c1800b604cd5409601b0076030016803000d0007d03881b809202d01480678817009a02d014808003a01afa05b01f00ec05402000e80678a13a03580ec06e01f00ec001fe0fd072035019e0bebc02000fe07902c015406f7c04001fc0fa06502280ef8419e0bb04f8258123fc0c005700fc06e01fd506282ec14009f04ec001fe0fd07a036c13bc20dc06c033c13e091d0e0cc03e81740ac01d8e00ec03a019008802ff419a09d04c8246f60b201d00d80670007083781b00d004ef56381955025c06e03200f807603001780380092e03901b80c803e01b80c005e02d009003800971068028012208e03601a007803801800b405374005a025009002800d3a05d00f80760320168068017dc0ea05802bc1580a6047022ba01b00d00678324132087ff07e83841bc0d00668282000fd075836c19b97438a0fe0660320108071037f203301900c505c02801320880425f80fe079038817809e03e01bfc83b81ce0cf05b82c01520a604f024406d97c38a17e04001fc09e03e01def035c14009f04e0238114084,0x18ac1863181917e71791174516c91672163515cf1593154a14d714981401136912d1124411b7112a10aa102a0faa0f3a0ec90e5a0df70d930d2f0cc90c660c030b9d0b3a0ad80a760a1f09c80971091a08d10888083f07f507ac0760071606da069d065305b905210489043d03d90376032002ca028d022701b7015300c900630000) else (if page < 15 then (0x32e871410a065c6c5f905f02e01640a604b00db781a80be050027c13208e0426b109b02d80b405902280f8070037019554027807c01e004e406f035019e0ca064031818a0af04882139019e0bb05802bc13e084de06a02f81760a004f82381090007e83841a80cf0648314141fa0f907083781b40cf066ff83f41f20e406a033c17da80cf05f028013e0990426a02ec16e09d04c8247f41f20e106a033c19a099ff07d03d81c80d406782fbb81c80be05b82c015e08e0427f83e41c80e106a033c17ddc0e405f02ec1600af04702135019e0be05b828013e084ff07c83841a80d00668282000f9070833c19a0a08003fc1f20d406782ec15fc80cf05f02bc1540a604272033c17c0af055029813fc20dd06b0337841ba0d604efc83681b2099ba05b02cff01ba0d4067833017c0a004f8212000ff07c83b81bc0d405d82bffc1fa0f907703901bc0d406682fc133dc0e405f02c015e0a90470213901bc0d0067832818c0af04270837c1a80cfea07202dc1520a7ff06f835019f0007c83d81d40d8054ff83bc1c80cfe2839819a0af055821bf41c20dd06b7c83841b40d9ef072033c15fbe0d4067827f681ac0d4ea0730392e904b013809003601340780300168093e41d40e9054eb10bc02000fa07903401740b4038d6216004001fc0c205e02d01400400198f00f807602000f807402c00ec005e027813a09a04c025012008c88013c09a030016808002200ee0607d03d81980c803bff06a033c16e0a004f821358955025c06e032013c07c03701800bc0097003c81c40dc04f02680c005bfe0ef06780c74019e0b0050027412208604275638185c01c808003881b809e04901800b6000f907b03a01b174823009e04e0260070037011008003c00a0040013d81d40e405f02dc15209601b65d0e283c00a204f008dd004f026006e017,0x14ee14bc145613f31373133412aa125411f1118d113710e1108b10420fec0f960f330edd0e7a0e240dce0d840d2d0cd70c810c520c230bf40bd20b620afe0a810a1e09bb098c0950092108d708a8085e082f080007d107a20780075e06de06af063c05bc055804e80484043803e2035502f102c2025f01d2019500ee008b003f0000) else (0x1fe0e406f03641a80d0067833018a0a004e024411d97438a0cc06401a80cd0007e83e41b00d705bc001f20e706b8327a01c20d00648318152099aa8110027813406002d01000440098d8aa80ae04f013c01e004b005702780f807002000f806402800e8003e41e80e7070033c18e0c58003e41e80e705b82a6000f9072838418a0998003e41c80e106a033c18a0a00426e835818a09bf006602e415c0998003841a80cf0648280133dac1f80f804081c74016009d04c824411c084d6217004001c40c804f02680c005bc80d406783281920c606002bc14209e04e02601092c07703901920be05d82dc15e0a904700f006002d00672035019e0c5058028013a091d6216004001fc0f606102f0140040019cf06282c0140091042de0100079034015408a038c680b604f01fc07fc506a82172e83301900c502a8116000ff07703901bc0d405f02de9c06e02f013c09404902280380137808c02000f20760248114040019bc05802b80f804001f00c80380110007e83d01cc0dc06282f32f030016c07f01f807f5881f40c205d02b01163005702380e004001900a554022805c0140098c00dc04001f00c8050011b80bb050027413208c8003f41e80f007203701980bc05665d0e28330190065d6207f02f815009fac42fc08003f81e40dc05402780f806fdc0eb06f03581a00cf06402381171802a811407002000c805ae8027813805b00dfe83e41c20de0680282000f907a035c18e0b8f605f02ec17009604800d8021c80d4068833c18a0910426382d81500a7cb05d02b0157c80e106a034419e0c50426b103c81c40d4069d625d02aaeb1070836419205602a6b83141700a004c82171413a091046821b3c18a0b0050024411fbe0db05e028013a0948003881b80d806801e00c005a0240065d009701c80dc06402780f806e03001780b4024004de06e83641a80be050027c11dc80d4068033c18a0b005002641236a012004f017804801e004,0x16351591154514fb14be146813f5139c132012bc1272122811b71188114c10f510b610600fed0f490e970e340db40d6b0d140cd50cb20c660c020b910b200ab10a5a0a0e09c2096b092c08d5088c081b07dc079d071d06ad0656061705ce0584052104cb049c046d041703d803b30367031e02e20299025001d3012c00c900590000)))) else (if page < 19 then (if page < 17 then (0x197438a0fe02f813c03f974ba01c508f027010a04f01f008003f7804001e40ec07102b8126e9038414209100e00639418a0af054826412300070835419e0c504c824409ffe0e406782ec1600af04265d0e285c02020e106a81c40dc04f01872831416e0af05482472e974038a16007c038013c09804001840a004f01075638199742e00cc06402000fa071032013c061c80d4067831415e0a90500247b585c01f80f8038813c05a029ed60e106f034014007c03c756381955025c06e03200f806002f016807c0091802280e004001900b0017fc1fa0e4070835019e0c50500244109fe0fd07203841a80cf05f7703501a00cf06282f814009f048f2035019e0c505802a4140091cba1c50b803e01aa08003881b809e0308003fc1f20e506282dffc1a80cf05d828013e084d625d008f046013c098042013c08a03e01c00dc041d58e0617007202000e2064028013c06002d014f142000fd07a03c01c80d505e02b39019e0b705802bc13e084ff072033c16e0b00578212000ff072035019e0bb04fc7007802b010007403200bcba5d00e2847813805e01f008003e01900765d0e283800be04f00ff6030016809004001d00c802f2e955038a11e042813c07c02000f8074009ac4ba011e02b015009e03e010007c03a0048003fc1c80d406782ec16ffe0fd070833c132091da06a0324140099043f803401800ae056028012208e04675638198d0aa812e05b02b80dc06401f00c001c0048003841bc0cf0668280133b80c505e028013a085d0054828012208e0466a83141520a004c8247601aa0b7050027c133b00a004c825812208a9601ec0d603c01800b4049c0c2f80fc04001e40d806603200f00776e0a004c8250122087ba009e04e026004374013c09803080863004501b808003e019002f6b07e83d81dc0e106f02ec0fdce0d8068033c1920a904472831416e0b005782a73c15e0a9050026412397438a0cc0640017fc1f80fa07803b81c00de06002f816f7003c81c40dc06c02800c35885e010007903881a00c205a01b80a75884600c205a01b808003e0190045d02aa046013809801c008002c0110054001fe0f9074035c1930007e83b01c20de06e03401920bb,0x18fd18b1183117da178e174516e1168b160b15c2151b1481141e13b8135f12c5126e11f1119b112b10c810480ffe0fa80f010e670df60da00d4a0cf30c9c0c0f0bc30b620ad50a4809f109a8095f08ef084807f107a8075f071606cd0684062d05ad0564052504e6048f042903d3038a034103020285022e01ae013b00bb00710000) else (if page < 18 then (0xee05d82dc1600af0470212000fe07c835418a0b6054ea83141780b804e82641231c01e00b403a01a00c80466c0b603c815c07603700fc001fe0fd07c838419e0c9b801e40e206e03601840938a0b805b028013c099042c780fe04f01d807c03a011c505e02e814009e04e8216000f204901800a4040019c0054027813002801080765807102680b405201d8c012406e01f00e80676013e0990488228109e00cc064014409e011fd07d03e41ca0e1062c001fe0fd07c83941c39e0cd05802a4140091d80548280132094048cb00fa07101680a805328038812405a02900cf0835c13e0990447c838418009f04edd82dc13a099048fe83e41c20d905dfe030015809c01efe83e41c2099048dd013c07603700f80740330007f83e81dc0d406782dfab1c0cd5e0e407002d810007f032015c09e03e01c00dc064016e283901bc0d4068033c1760b70578274109fe0fd07c83841b209d8003fc1fa0e506282ef5885801fe0e005d82000e204f022808003b1e02b813c07c037010007c023c20c005f02dc13e099fd07c839019e0bb05b82bc10803a90035019006e02f013808802000a0025d02aa027813005001e00e006001d00880132e871410a04c02465d0e28354098048fd07c83841bc0d806802df8198d8bf217e072038017e0af04f82000e406402a013c07c03bd6265d2aa07141c80d504202000fe05e02a013c07c037010007f8a10007f83f41dc0de05b82bf589748aaa09800c6b10b003f01c0080028013c08a02000eff83841a80cf057827c132084d6212e033019009e03e01d80c005e0119701c409e03e01800bc04c00e8003fc1c80de06a02dc15fac423c06102a00f807602000f807402d2c03881ac0760300168033e01c00d406402dc14009904a0222020ff07e03d81dc0e006e83501980bed626342fd04b815c0ac054019009e03e01800138a0e106a033c1980c904f8270130091d625d008f027813008402b813c07c0200026b132e955038a11e06a033019005e01f008003e01d0077f83901a80d0067832418a0b604f026012208e044f0834019e0c504f824410b0007c03841bc0d606a034019a0c804c6b10b003e01c008002f014004001d,0x18dc1886182f17d91782172b16d4167d162715d0157a152414ce1484143a13f113a8135f131512cc1283123911ef11b31177113b10ff10c3108710310fda0f0c0e810e380dee0d610cfd0cb40c440bc70b3a0afb0abc0a66099808ca0866082707a7074406c4066006090589053204c2044403aa032c029f01eb014700f100730000) else (0x38a13a07702d81600af04701780b003e01e00ec06e02000f806803200e8003e41ce0d8053fe83e41c20cf04e826409fd58e0655409604a00e206601e00ec07003001680a4049ac423c05402780f807602000f806401d0007f83901a80cf05d82beaa04780bc04f01d80dc04001f0026b131b17e4aa817e08f03b81c80cf06282ec1600af04202000a804f02280f804001fe066362e884b815c0ac039019009e03e01b80c002400e0025d00e284401980c8060013c06002000e804401dac4cba160066032010007f03081500a002000cd5409701c80dc06402780f806e03001780b400997438a17e066032010007f03e81b809e03eeac7032aa04b025007103780f007002d014e5d0b8033019008003c81c40dc06402780c32f858018a08003f81840a004f0228080033ac42fc0e404001fc0c805402780f806fac42fc0d404001fc0f206402a013c07dc507c839019e0be05d82dc15e0a60426b10bf035010007f03c81900a802f00fe5d0e285c010a08003c81c40dc04f01855408f02100c204f01f00ec03e01900272035019e0cc062828012208c04502138185f810007f03701900bc03e01d80ded807c03701900c005a02901300580117809b02d810007903a015c07c0370196b10bf035010007f03e81900a804f01f4001fe0f9074036016c09e04c822010d55025812803400ec06002d0148074033b809e03e01d80c005e02d0100074017ac42fc08003f81f40c805402780fa5811c01800b404802000e805001700071037013c09a030016809003bac42e008003881b80a004501680a6aa046005202000f806402800a00265d2e807140b401f00c805c014004e4067832c1740b005782b0152084bc04a0100079024811407a030014f141f20ea07202f816e0b2057822b5885e01c20d904c82000fe06802a7140fa06e03580ec06e030017803b588580100061027812408a02000eeb10b002000f2071030817809a0208003e41c20cf062827c13204fcbe1c50b802000fa07103200c32e974038a09c00f806c0320178003fc1f20ee072035015e09fc6c5f907f03001740ae04f00fe000e206e02680b40400110077f83f41f20ee075835c1a80cfff07383901b60d406782ec16fba0d906a033c17c0a004f824690079033813c092019008fe83e41c20de06802ec16f60040018409e04d00f8076000ff07703901a80b704ff283141700b605802b8153a80cf05d82bc14009f04cf141c20cf05f02ec13e091e284001fe0ee06f02ec16ffe0cf057828013e084018f2033c17c0af0548244109fe0e405b82c015e08e0424001fa0e106f033c19a099,0x1d961cb01c731c1d1b691ae91a921a1f1910184f17b5171b168115f4156714da144d13cd134d12cf124f11cf114f10d210520fd50f570ed70e590dd90d5d0cea0c790c090b960b230ab00a4009cf095e08eb087a08070794073006ca06640600059a053704d40471040e03b70361030a02b3025d020701b00159010300ad00570000))) else (if page < 20 then (0x18d41800ba01d65e06002e8075800b605400d8051800b604e00d8039800b604c00d8031800b605700d805d800b604f00d803d800ba05400e8051800ba04c00e8031800ba05b00e806d800ba05700e805d800ba04f00e803d8009c04c00700318009e04e00780398009e04c0078031800a804f00a003d800ba04e00e8039900c005b012006d800a804c00a0031980c004c0130031900c004c0120031900c004e0120039980c005b013006d980c0057013005d980c004f013003d980c00540130051800a804e00a00398009c0480070021800ba04800e8021800ae04800b80218009e0480078021980c00480130021800a804800a0021800980480060021980c80600130091800ae04f00b803d800ae04e00b8039800ae05400b8051800ae04c00b8031ac438a0d506002e80fe07b02b5d008003f41a80c905d82781220840308087f81b009e03e01800bc05a02a0070032000fd070834019e099048de01f00ec06002f016809804001f00d003a3803b016808003e01d002df010007d03d018409a02dcbe16007c031410007f03c81840a805002781140417e438a17e06002e816c08003feb132f955038a14e08802100fe05e028013c060020008df810808003f81f40f206e02f00fb8185c00fe07903901c40a0030016d5402680b401a006fd07703ac19e0cd05d82be000f2071032814007803001680323005802280e0040019002e5d0e285c01f00e504001c409e030fd07c83d01d80e104efe83d01d80db05d82775885c0100079038814009e04501800b7fc1fa0fb07c83901c20d4067832018a0bf05b027a000ff07e83e41dc0e106f02de000ff07e83e41dc0e106782effc1f20eb07403901ac0cf06282f816fc507e83e41e80e406782ec16e0af,0x13ed13bb1389134d131112d51299125d122111e511a9116d113110f510b9107d104110050fc90f8d0f510f150ed90e9d0e610e250de90dad0d710d350cf90cbd0c810c450c090bcd0b910b550b190add0a7709ea096e0917088e083707e0073906d3061f05ae053b04fc04a6043603df036c032302da025a01b6015200ee00710000) else (if page < 21 then (0x2000fd07703841b20d4068033c1920c505d82b815808e01d6b132f955038a0d402f00f806002000f807402374038a10007203841a809e048821004355023e03001680a404001f00e80640091f05b019c07c03b01b80c0052024d620d7030817408a01dafc55405b01d80bc04f01f00dc04c02000f8028009ac0b604f01f00ec05a02000f803bf81800ba05b027807fc507703901a80d004f8244108031010eb109782000fe07d03701780b805402280f80796c08003f81d80dc05e01f00dc04c016f906282d813c09d04c824410bf20ee07203501a00cf062828013a09904882132f87141fc0fc070020007c020fe06002d813c03f017e5e0e2838418009103f80fc05f97cba01c50bf028412208003f81f40dc06101f80dc03374014209100f00738a0fe07083501800ba050826012208003e81e407d97c38a0fe07083501800a104c024410007d03c80fb5883841a80c0050826012208003f81f40c805402780f803e0180024001f40e804d016808003a019e006002d813c09801b00871a02b813c03f01bf0030013c09c04c00872f87141fc0f807203801a808001f0083f81800ae04f00fc06fac4cbe16006282000fa06102f014008a020d625d00e2844013809802800c0040011e283f81f00e406f03501a00cd05f02e016e0b205782135895501a808003f81f40c805402780f804001f00e8012e80f406e01f00ec06002f015006801d0007e83841bc0dc0680267f81800ba05b027807e01fcbc0c005d02d807e01fcbe5540e2844006002000e80479019e0bb05b82c015e084ee072033c16e0b005782a8109c507f03541800b604f00ff58955038a11e03f80f806e02000f8074023c508003901c20de06a0280132084d625f908f03001740b602a013c04001f0077141fe0e106a82800215541800900085550e28354181800ae04e026005c015e28394180005cbc0c00480042aa8300150028aaa0c005700bad3830015c02eaaa0c004e0072aa830013c01eaaa0c004c00638a0c004c0214031980c806002e8075c506603201800ae0177141980c806002a0051c506763706065e31a83032e03038a04e,0x183a177b16e1166115e115701524147d140e13c5134712ad123011cd113610d0108710210f6d0f2e0e890de20d070ca40c4e0c0f0bc60b460afd0a7009f0093e088a080d07b60760071406ae065805f5059e051104a0041303c903970365031c02ec02ba02880256022401f201c0018e0151011500cb0081006b0053002e00160000) else (0x7563969b6c1d40da04001c40dc06802780ec06002dd625d107e838418009d03c81a406002dbf21c506f034018009e04e82400fe03f0086b132f97481f80c5050827813009004201e40e206e030015009e04501800b4038004d6265f0be04b018a08003e81e40e206902280c005bac4ba20e1060028013a07901800b75897441f80e106002800f2030016f56381997cbf45d107f839019e0b703c81c40d2064d625d0060018006002d00e6b12aa071423c10007f83f41c80de06001bc04001fd621c508c03fc1f20e106c8350180056017008003e0198083e41c20c0008f141fe0fd070835014009dd620cf04001fc0f207603881a00b004f02280f806002dfd07c838419e09d048f0332e871410007f03e81b80d806902f01700aa03e01e6b131a04b01a00b1050024411c07903881a40a2030016c001fc0fa07903881ac0bc04f01f00b78a17009603501a00c0050024410007d03c81c40dc06c035819006002d0146b12fc04b01a00a004882380f207103480ec06002ded60f907082740e206d016c001c40dc06b034016c09e03b01800b758871018002deac70309601c40de03b01780b7ab1c0c2e008003881b00c806102780c2e008003c81c40dc06501800b7c4181c509703941800bf04f81b806002f0075d005d027012003b01780b404001f008f142000fd07203841bc0d0064830015e0ac04e8260120084bf21c508003f41c80e106a03401800af050827813809003f80b4040010e284001c80e106a027c132084,0x112b108410040f770e680dc10d4e0cdb0c340bdb0b340a800a4309ec093808ef083b0787070a061705700517049a046804020382031e0309028b020b014c00640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1376 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9327 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x40000000002000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000100024100000080000801200000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9328 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9328 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9328 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9328 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9328 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9328 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9328 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9328 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9328 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9328 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9328 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9328 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9328 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9328 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9328 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9328 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9328 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9328 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9328 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9328 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9328 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 32, refAt (1344+i.val)<9328 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1376) : refAt i<9328 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
    · by_cases he16_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9328, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1376) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9328, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1376
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6110190c1714064305e70190c281c0643038d0190c05cc0643099b0190c1ebc0643016b0190c04540643013f0190c1944064309310190c16640643041f0190c09dc064309e70190c0a44064302970190c04a40643012b0190c13c4064307930190c0eb4064303450190c2754064307050190c23540751022380ff8088e140e022381c68088e07120223829f8088e0be6022381d38088e142e022385498088e070e022381c58088e140a022382e28088e1412022382e38088e054a022382e18088e0f320223839e8088e0a82022385458088e0a96022381e78088e1402022382dd8088e0772022381518088e0cbe022383308088e0c22022381368088e051e0223807a8088e01f6022380768088e0f2e0223807b8088e09fa022382d68088e1316022382ce8088e0522022381d48088e06da022380898088e02d6022380868088e022e0223809f8088e03c6022381fd8088e0fee022384f38088e0642022381328088e0fea022382978088e0302022380d68088e0826022384f28088e044a0223811180d360f26034d83bb80d360b66034d800c80d361002034d82ae827fa064302d50190c1cf4064303cf0190c146c064305070190c1dbc0643067f0190c1e4c0643024d0190c0e5c064307af0190c04a4064304910190c0da4064302ff0190c0b14064302c901f4407fe053201ff850b807fe152601ff8500807fe054601ff8152807fe151601ff82a5807fe070e01ff81c5807fe140a01ff832f807fe04da01ff81e7807fe0a3601ff8503807fe071a01ff81c4807fe0fc201ff81ca807fe156601ff8465807fe131601ff8180807fe020201ff8132807fe021a01ff808b807fe027e01ff80ac807fe077601ff855b807fe091e01ff8176807fe0e4201ff815f807fe05aa01ff8241807fe10f201ff8289807fe0ae201ff82c8816b203d30a9300f4c2abc03d3038700f4c0e2c03d30a0500f4c171403d30a0900f4c171c03d302a500f4c14b403d305c300f4c1e6403d3073d00f4c0f3c03d305bb00f4c0e8c03d3054100f4c2a2c03d3054b00f4c280403d303b900f4c0a8c03d3065f00f4c09b403d3051b00f4c281c03d3038d00f4c1c6403d3039900f4c234403d30a9700f4c07a403ff033300ffc0d9403ff021b00ffc25ec03ff025100ffc2a8c03ff063500ffc263c03ff07b300ffc109403ff07c100ffc0e7c03ff01ff0190c07ec0643027f0190c0db40643076d0190c09140643034d0190c16b4064309ff0190c1c6c064303770190c0b5c064300570190c0c7c064305b10190c1cfc064304350190c14a4064303a90190c18ec064300f902b3407a6151601e982a5807a6079e01e9828d807a6152e01e98468807a6152601e981c3807a6071601e98502807a60b8a01e98504807a60b8e01e98152807a60b8601e983cc807a60e7a01e982a0807a6140201e982dd807a6077201e98151807a60cbe01e98308807a6140e01e981c6807a6071201e9829f807a60be601e9829e807a6072a01e9855a807a604ca01e980d9807a6036201e980d0807a603d20321812780c860ebe032180c580c860d3e0321813b80c8608e20321810780c8602260321808680c8609fa0321855f80c860dce0321850a80c860b1a0a1280f4c0f3c03d3051b00f4c0e5403d30a0100f4c0a8c03d302a500f4c2a2c03d3054b00f4c0e2c03d30a0500f4c197c03d305c300f4c184403d305bb00f4c0e5c03d305f700f4c05c403d306c700f4c2aec03d3016b04a54062e051e018b85498062e070e018b81c58062e140a018b82e28062e1412018b82e38062e054a018b82e18062e0f32018b839e8062e0b76018b81368062e1516018b82a58062e0a82018b81e78062e140e018b81c68062e049e018b834f8062e0e5e018b81078062e066a018b827e8062e03de018b807c8062e01de018b81d48062e0b3a018b81968062e0b9e018b81168062e0866018b82188062e031601e98190807a60cca01e98294807a603d20ab9839f810d2156b0a09055ac0a94156b0799055ac1cf4156b03cf055ac146c156b07e9055ac1314156b02a1055ac093c156b0287055ac1d34156b0469055ac0e5c156b0501055ac0564156b0143021541c6615260719855781c66070e071981c581c66140a071982e281c661412071982e381c66054a0719829681c660b86071983cc81c660e7a071982a081c661516071982a581c66079e0719850081c660b76071981dc81c6605460719832f81c660cc20719830881c660a36071982f381c66140e071981c681c6607120719855a81c6604ca071980d981c66034e071980d881c6615720719855e81c661582071981cb81c6602e6071984cd81c660f5e071980b581c66021a0719809181c660ca20719855d81c66133e0719850a81c6614260719800781c660b1a0719838c816b2158303cf0560c2a4c1583038b0560c2814158305c50560c16ec158303a30560c150415830a8b0560c152c15830a010560c0ee4158302a30560c0a941583065f0560c170c158303910560c282415830a070560c0e34158303890560c14fc158305f30560c14f41583024d0560c2174158302770560c0fdc158301130560c043415830abf0560c1b9c15830a150560c284c1583000f0560c16341583071902d642afe15260abf81c582afe140a0abf833082afe14020abf815282afe05460abf840b82afe0fea0abf82c8816b2102f038b040bc2814102f05c3040bc1984102f0611040bc171c102f05c5040bc2824102f0a01040bc281c102f09c3040bc26f4102f0777040bc1b74102f0977040bc0eb4102f083904ff40fde049a03f781f280fde0e2203f781cf80fde09f603f7811e8188a053f0a93014fc2824053f0a05014fc1714053f0735014fc0934053f029f01fbc184407ef05c301fbc0e8407ef073d01fbc0f3c07ef05bb01fbc0e8c07ef054101fbc2a2c07ef054b01fbc280407ef03b901fbc0a8c07ef02a501fbc197c07ef051b01fbc262c07ef013f01fbc107c07ef029701fbc205c07ef03f7055fc27fc157f023d055fc08fc157d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x181118000603fe0001850b800060a8200018545800060a96000181e78000615260001850080006070e000181c580006140a000182dd8000607720001815180006054a0001832f800060b8600018308800060b8e000182e280006141200018136800060a36000182f380006140e000181c6800060712000180d68000610f2000184f28000605aa000181a680006072e000180b9800061336000180b580006022a0001808b800060caa000184ac8000604ee000184db80006120a000181d4800060c76000183138000611d6000182428000600020377813380dde0b5a037784cc80dde0ea60377808180dde04d6041481a6c2a4c069b038b01a6c2814069b066101a6c2804069b0a1701a6c1ddc069b03cf01a6c1714069b05bb01a6c0e8c069b054101a6c2a2c069b054b01a6c0ee4069b02a301a6c0a94069b065f01a6c170c069b061101a6c171c069b039101a6c2824069b0a0701a6c0934069b085d01a6c0fdc069b027701a6c044c069b06dd01a6c25dc069b03ad01a6c20e413bd032180ff80c861526032181c380c8607160321850280c860b8a0321850480c860b8e0321815280c860b86032183cc80c860e7a032181e780c860a360321828380c860642034d81cb80d36049a034d834780d360ede060a8190c0a0c064302230190c150406430a8b0190c152c064303cf0190c2a4c06430a010190c0e1c0643038b0190c2814064305bb0190c0ee4064302a30190c0a940643065f0190c170c0643) (ReplayFast.packedGroup 0 0x181908000604ca))))
def a0 : List (Nat × Nat) := [(0,0xd625d1070830013809103c80c005a01c), (197,0x6b12e883fc1f80f9070837018009d04c02400d202d), (244,0x1ac418009d03000c005a01c), (255,0xd625d107e038418009c03c80c005a01c), (273,0xd625d1070830013807903480c005a01c), (335,0x35898d41fe0fd0708300100079034016006002d), (400,0xd625d1070830014009c03c80c005a01c), (507,0x1d58e5a6890b803fc1fa0e103c81c40dc068028013c06002d), (1035,0xd625f92aa071423c10007f830013c09804800f8040010), (1370,0x35887141f20e4070835014009d04201f40e206e03601500a0030), (1375,0x1ac4bf255408f04402000ff060027813009001f00c005a020), (1376,0xd625f907f83f41c20c004f026012007903400c005a020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78d00bec19dc02fb070d00bec104402fb018d00bec05ec02fb017d0505400060a5a000185498000614120001850080006054a0001815180006079e0001828d800061516000182a5800060a820001850380006071a000181c480006155e000181c380006071600018502800060722000182e2800060b76000182e3800060cc2000182e1800060cbe000181dc8000607460001839e800060f32000180f480006142e00018000807fe073201ff80ff8104e0f4a041381328104e07d2041382128104e0226041380868104e0826052981a6815c20827038b0209c2814082705c50209c2824082705c70209c0a94082705c30209c1e640827073d0209c1e94082702650209c285c082706610209c184408270a010209c0f3c0827051b0209c281c0827038d0209c0e24082701ad0209c21e4082709e50209c1ddc082704130294c0e5c0a5305130294c0eb40a5309150294c27fc0a53009304bb4144e012a06dc8212c0944084b03e50212c11c4084b039f0212c040c084b04fb0212c1a340ed9041381c58104e140a041382e28104e1412041382e38104e054a041382e18104e0f320413839e8104e0f4a041381328104e04a2041382a08104e1516041382a58104e079e041385008104e0b76041381dc8104e05460413832f8104e0c220413839a8104e0ed60413847a8104e130a041384c38104e066a041385158104e13120413810b8104e0226041381fc8104e0526047081f4c0e1c07d3038b01f4c281407d305c501f4c282407d305c701f4c0a9407d305c301f4c1e6407d3073d01f4c1e9407d3025101f4c0d9407d3061101f4c16ec07d302a301f4c2a2c07d3054b01f4c150407d303cf01f4c281c07d3038d01f4c0a3c07d303a701f4c275407d3033501f4c02bc07d300ef01f4c03e407d300b101f4c1db407d3059d01f4c0ea407d3028501f4c07bc07d304ed01f4c1fb407d3032d01f4c145407d305b101f4c10c407d303e90209c24040827035f0209c101c0827066d010340fa604ca03e9850b80fa6070e03e981c580fa6140a03e9833080fa60c2203e9850080fa6140e03e981c680fa6071203e980d680fa610f203e984f280fa60eee03e982d980fa6044603e9851d81f0a074f025101d3c0d94074f020f01d3c191c074f044901d3c0ea4074f073101d3c03c4074f07f902ce40dde0a82037781e780dde0772037783ee80dde0e1605ac80ffc0f3c03ff051b00ffc000403ff039900ffc281c03ff038d00ffc0e2403ff053f00ffc17cc03ff03a700ffc150403ff0a8b00ffc152c03ff0a9300ffc280403ff038700ffc0e2c03ff0a0500ffc16ec03ff03b900ffc0a8c03ff02a500ffc197c03ff05c300ffc198403ff061100ffc171c03ff05c500ffc282403ff026d00ffc14f403ff039500ffc07fc06ef026501bbc0ddc07d3052f01f4c06b407d3087901f4c0c8407d309e501f4c160c07d305b301f4c044c07d3016b01f4c045407d3011901f4c0fa4082703970209c05c4082706570209c132c082706e30209c09dc082700970209c277c082703ad0209c26dc082709050209c256c082703a90209c18ec082702670209c0b44091103e9854980fa6140203e9850b80fa60eee03e982a080fa6151603e982a580fa6079e03e981dc80fa6141203e983af80fa604ee03e984bb80fa60a3a03e984ef80fa6039e09b681bbc2a4c06ef038b01bbc281406ef05c501bbc16ec06ef05c701bbc184406ef05c301bbc280406ef02a301bbc0a9406ef0a8b01bbc152c06ef065f01bbc07fc06ef026501bbc285c06ef054101bbc0f3c06ef03b901bbc198406ef0a0901bbc148c06ef0aa901bbc17dc06ef034d01bbc1d7c06ef004301bbc019c06ef027701bbc147406ef09b701bbc075c06ef075501bbc074c06ef0a2b04f240c8604ca032182a080c861516032182a580c86079e0321850080c86070e032181c580c86140a032182dd80c8607720321815180c86054a0321832f80c860c22032182e380c860b8a0321850480c860a360321829f80c860a7a0321850380c86071a032181c480c86035a0321843c80c8613ca032182d980c860446032181cb80c8602e20321836380c8602d60321837180c860cae0321826580c86075a0321813b80c86012e032184ef80c86136e0321848280c8612b6032181d480c86037e0321807881672044703870111c0e2c04470a050111c184404470a010111c16cc044706610111c285c044707770111c170c044705bb0111c171404470a090111c0a8c04470a8b0111c152c044705410111c0f3c04470a070111c0e340447024f0111c1d7c044702770111c088c064309d50190c02bc064300ef0190c03e4064300b10190c151c0643059d0190c0ea4064307c30190c0a440643022d0190c13c40643020b039b4088e049e022381478088e0a82022381e78088e041e022384018088e0e12022382788088e052e022381168088e0462022382af8088e0032022382ce8088e13f20223803d8088e05f605ca80ffc2a2c03ff054b00ffc0f3c03ff051b00ffc0e5403ff010100ffc09b403ff08cb00ffc281c03ff038d00ffc0e2403ff053f00ffc17cc03ff03a700ffc0e8403ff0a9300ffc282403ff02a500ffc1e6403ff073d00ffc0e8c03ff054100ffc280403ff03b900ffc1fa403ff04c500ffc0a8403ff024f00ffc2aa403ff028700ffc11a403ff039700ffc14bc03ff016b00ffc056403ff07af00ffc195c03ff050900ffc10ac03ff03bb00ffc09dc03ff09df00ffc050c03ff014100ffc0b2403ff050100ffc13dc03ff039f00ffc165c03ff074f00ffc19f403ff025b04a940006142e000181e7800061526000181c380006071600018502800060b8a000182dd800060746000182a0800061516000182a5800061402000181dc80006054600018152800060cbe000183308000607220001828d800060bce0001850380006071a000181c48000603fe0001811180006064200018132800060002037782b880dde069a0377808680dde1336037781fb80e5a069b07f501a6c16440b59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27100f1c01c403c7017d00f1c287c03c705c500f1c282403c7006f00f1c271403c7072d00f1c171c03c7066700f1c26fc03c7074100f1c09dc03c702a500f1c170c03c7079900f1c1cf403c7054100f1c0f3c03c70a0100f1c16ec03c703b900f1c184403c7052f00f1c0e1403c7005d00f1c09b403c7051b00f1c14fc03c70a0700f1c0e3403c7038900f1c042403c701b300f1c0e6403c7086500f1c234403c707e900f1c131403c705f100f1c093c03c7074d00f1c086403c705b300f1c0e5c03c7050100f1c0f84138101b38333806ce0e5a01b3807a806ce01da01b3827e806ce0b3a01b380f1806ce037601b3839f806ce06fe093680bec282402fb02a500bec082402fb01b300bec1f4c02fb) (ReplayFast.packedGroup 2 0x7a6053201e982a0807a6079e01e981dc807a600ba01e98039807a604e201e9828d807a60fc201e981ca807a608de01e98180807a605b601e980b5807a6027e01e980ac807a6091e01e984a1807a6077601e981cb807a605da01e98390807a6109201e9816780f8a03c70a9300f1c2a2c03c7054b00f1c01cc03c7))))
def a1 : List (Nat × Nat) := [(0,0xd620c003000c005a01c), (190,0x7141c20c00580274122028), (217,0x3ab1c0ccbe0e406f034019e0b005782b015208403c81c40d2064), (241,0x35883841800a004e81a406202d), (244,0x6b107e039019e0af04802100f207103401900a805002780f806202d), (273,0x6b12e887141fe0f90708300138069010007c038019), (400,0x6b12e887141f20e1060028413809103e81a406001c), (422,0x197caa8110062813c08a0300168080022004), (443,0x358997c2e00e406282000e2064027811406002d), (467,0xeac7032fd17441fa0f907203841bc0d006481c40d2064), (500,0xd625d10e283f41f20e106002700d201c), (530,0x3ab1cb4d1217007e83e41c20de06781c40dc068028013c06002d), (649,0x1ac4aa811e04201fc0a804f01b808003e004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31003ac17e400eb09c9003ac26dc00eb09cb003ac0e1c00eb0209003ac064c00eb038b003ac168c00eb0a05003ac171400eb05c3003ac216400eb072d003ac241400eb073d003ac099400eb01ad003ac21e400eb0277003ac279400eb018b003ac0e6400eb032d003ac042400eb007500d0c0d940343025100d0c191c0343033500d0c1db4034301ef00d0c1a340343020700d0c16c40e4d007582a0801d61516007582a5801d6079e00758549801d61402007582fc801d6070e007581c5801d6140a007582dd801d6077200758151801d6054a0075832f801d60b8600758308801d604da0075828d801d6072a00758465801d6002e007581cb801d602e2007584a5801d602d6046e800bc17e4002f0387000bc0e2c002f0a05000bc1984002f0a01000bc285c002f0777000bc2824002f05c3000bc1cf4002f05c5000bc1cb4002f0611000bc16ec002f03cf000bc093c002f0745000bc2124002f09ff000bc27e4002f0a2b000bc0aec002f02cd000bc005c00eb007b003ac021c00eb007500d0c01dc0343026700d0c0bf40343041700d0c1c5c0343026b003f404260bf2010981c380426071601098502804260cc20109850080426142e010983bb804261412010982e2804260e5a010982e1804260c22010982dd8042604e2010981e7804260a3601098545804260a960109850380426021201a181f480686044601a181ca80686072e01a184a58068602c601a182898068612ee01a181d68068611fe09de80c5c150403170a8b00c5c152c031703cf00c5c2a4c03170a0100c5c17e40317038700c5c0e2c03170a0500c5c16ec031703b900c5c0a8c031702a500c5c197c031705c300c5c1844031705c500c5c28240317026d00c5c146c031701b300c5c062c0343039700d0c05cc0343065500d0c05ac08dd018b816a8062e1526018b82fc8062e070e018b81c58062e140a018b83308062e1402018b850b8062e0eee018b85048062e0b8a018b83968062e0b86018b83088062e0b76018b81368062e0a82018b81e78062e10e6018b84248062e13fe018b849b8062e13f2018b85158062e0576018b81038062e002e018b803d8062e00ea018b847b8062e025e018b82788062e03ce059c8018c2a2c0063054b0018c01c40063006f0018c01cc006302710018c2a4c00630a090018c0a940063026d0018c0f3c0063051b0018c05f400630a1f0018c2714006309bf0018c1714006305c70018c170c0063072d0018c199c0063073d0018c1e64006301e30018c0684006301ff0018c0e640063032d0018c00c40317039500c5c0ccc0317036500c5c09440317098f00c5c1ecc031707c100c5c07ec031705b10103400c6079e0031828d800c603fe003181cc800c60316003180f1800c60362003180d3800c604ca00318549800c61516003182a5800c600e600318138800c600e2003180be800c6143e003182e2800c6141200318037800c6138a00318396800c60b8e00318333800c6137e003183a0800c604ee003182a0800c61402003182dd800c6077200318151800c6054a0031832f800c60b8600318308800c600ba0031816d800c60062021981cb8086602e2021984a58086602d6046e8018c287c006306110018c28040063052f0018c0e140063053f0018c281c0063038d0018c0e24006305f10018c16cc006306610018c289c006307770018c15bc006305c50018c2824006305c70018c0a94006305c30018c1e640063073d0018c17fc006303870018c0e2c006309c50018c199c0063072d0018c093c006307450018c2124006308170018c1a7c006309ff0018c0f8c006300450018c021c006302830018c083c00630aab0018c25fc006304fd0018c15dc0063003101e0407fe031601ff80f1807fe036201ff8549807fe151601ff82a5807fe00e601ff8138807fe00e201ff80be807fe143e01ff82e2807fe141201ff8037807fe138a01ff8396807fe0b8e01ff8333807fe137e01ff83a0807fe04ee01ff82a0807fe079e01ff8500807fe0b7601ff81dc807fe054601ff8152807fe0cbe01ff82e1807fe0c2201ff802e807fe04da01ff828d807fe053201ff80f4807fe03fe021981cb8086602e60219832a8086602d6046e80ffc282403ff02a500ffc1e6403ff073d00ffc199c03ff072d00ffc093403ff087300ffc1a7c03ff0a8500ffc24dc03ff042300ffc0d0c040d018b85038062e071a018b81c48062e1526018b81388062e1516018b82a58062e00e2018b80be8062e00e6018b80f18062e0362018b82b78062e0a5e018b81c28062e0a7e018b80d38062e0be2018b80d08062e04ca018b850f8062e0b8a018b85048062e00de018b84e28062e0e5a018b82e38062e0cce018b84df8062e0e82018b813b8062e054a018b82e18062e0f32018b839e8062e0cc2018b83088062e0b76018b85138062e0bfe018b81368062e079e018b828d8062e0a82018b81478062e0212018b80d98062e0732018b81968062e031601ff8199807fe06ca01ff8128807fe0a0a01ff8218807fe0f8201ff8466807fe117e01ff81198113203170a9300c5c28040317077700c5c0e1c0317038b00c5c28240317066700c5c0f3c0317051b00c5c281c0317039500c5c062c03ff039700ffc252c03ff016300ffc144c03ff097700ffc0eb403ff08ff04ff4078e152601e385458078e0a9601e380398078e04e201e380388078e02fa01e3850f8078e0b8a01e385048078e00de01e384e28078e0e5a01e382e38078e0cce01e384df8078e0e8201e3813b8078e054a01e382e18078e0f3201e3839e8078e0a8201e381e78078e140201e382dd8078e077201e381518078e0cbe01e383088078e00ba01e3828d8078e03c601ff80ff80866073202198432808660fd20219815080866049e0219823780866072e021980b58252a03ff0a0900ffc0a9403ff079900ffc1cf403ff054100ffc0f3c03ff0a0100ffc0ee403ff005d00ffc146c03ff01e900ffc086c03ff0aa700ffc112c03ff039700ffc0a8403ff065500ffc05ac08dd) (ReplayFast.packedGroup 3 0x10012c0b64004b02610012c0a94004b051b0012c0e54004b0ab30012c0c04004b00310012c2084004b05790012c1754004b048f0012c0eec004b03a10012c16b4004b01470012c0a1c004b04f70012c2814004b09fd0012c1454004b037b0012c2824004b06690012c1cf4004b02090012c2804004b02a50012c1cd4004b050b0012c214c004b091b0012c0a0c004b07ff0012c17ec004b04f50012c07bc004b05b30012c009400eb057f003ac04c400eb0207003ac09e409a1003180ac800c602a60a9a8000c14b400030a930000c2824000302a50000c0f3c0003051b0000c2a2c0003054b0000c281c0003038d0000c0e24000300010018c09c4006300730018c01bc006300710018c01740063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3181c5800c6070e0031827c800c60f2a00318434800c6105600318279800c604b60031802a800c614be003182d5826b2004b05410012c0f3c004b0a930012c0a8c004b02f70012c2a2c004b054b0012c03b4004b059d0012c0f64004b0a010012c0ee4004b07970012c03d4004b00f70012c03ec004b052d0012c2824004b073d0012c0824004b) (ReplayFast.packedGroup 1 0xc6152600318504800c6041200318500800c6054a00318151800c60c2200318050800c6140a))))
def a2 : List (Nat × Nat) := [(0,0x6b1060018005a01c), (11,0xd621c507f83e41c20c005802bc13808e04201f407c03c010007c038019), (18,0x6b107e03901a80c00500244108079034818006002d), (24,0x1ac41c80e106a030014009104701fc0d806b02a80c005a028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5585048015604ee005580848015610ba0396801bc0b64006f0261001bc210c006f06df001bc0114006f0009001bc16e407810023814c8008e00020023816c8008e1526002385008008e0546002381e78008e0a36002385458008e0a96002385038008e071a002381c48008e0fc2002381ca8008e0602002380808008e00620023802a8008e0aaa002380888008e02260023808b8008e027e002380ac8008e0aae002381dd8008e01b20023828a8008e0e420023815f8008e05820023816a8008e1282002382418008e0ada002384518008e07820023801b8008e0b66002383bb8008e00460474802ac2a4c00ab0001002ac0b6400ab0299002ac0f3c00ab051b002ac2a2c00ab054b002ac1f8400ab0395002ac040400ab0031002ac14b400ab0a09002ac280400ab02a3002ac0bdc00ab00f7002ac1e5c00ab009b002ac249c00ab04a5002ac0154017b0397005ec04241539009b85458026e0a96009b83cb8026e01ea009b85498026e0546009b817b8026e0202009b81808026e05b2009b85008026e054a009b82f38026e0a7a009b80898026e022e009b809f8026e02b2009b855b8026e0aae009b82ea8026e0776009b82478026e0ba2009b85028026e05ba009b806c8026e1046009b820a8026e0716009b81d88026e057e009b801b8026e070e009b82508026e093e009b82fd8026e0cb20474802ac150400ab03cf002ac2a4c00ab02a3002ac0bdc00ab0a8b002ac152c00ab00ed002ac167400ab00f7002ac146c00ab0395002ac040400ab0299002ac1f8400ab0a09002ac280400ab098b002ac249c00ab04a5002ac16f400ab0a05002ac0e2c00ab0387002ac13e400ab05fd002ac17ec00ab0055004dc09dc01370905004dc13cc01370a4f004dc023c013704f5004dc27f401370237004dc0c6409ad00558502801560716005581c3801560f2a00558545801560a960055807b8015609f2005582a080156079e00558549801561402005581518015605ee005581dc8015601da0055828d80156072a00558080801560532005583f08015605b20055813080156141200558501801561086005580328015600d6005580a8801560aae00558431801561042005582798015613fa005580e782412006302a50018c0a8c00630a030018c0b7c006306110018c0ad4006302e10018c0b8c006300a10018c15e400630a050018c053c0063014d0018c0e2c0063049b0018c0e1c006305fd0018c17ec006309390018c0b540c190025854980096141200258334800960a5a0025839e8009604120025850080096054a0025815180096079e0025828d800961516002582a580096004a003180188015602620055842f801560a0e005581cb801560506005580828015602e60055802a8026e01fe009b85468026e013600bd8321802f6027e00bd8094802f6126200bd8324802f60f2600bd816a8275a00ab0a93002ac280400ab07af002ac2a2c00ab054b002ac05cc00ab0105002ac14b400ab0a09002ac1cf400ab0209002ac04c400ab0507002ac0a0c00ab0001002ac0b6400ab02a5002ac0a8c00ab0541002ac0f3c00ab03a3002ac0154017b00fd005ec0f64017b0599005ec0e7c017b0127005ec05b4017b013f005ec2a94017b0491005ec262c017b0377005ec09dc017b0083005ec02f4027b0a05009ec297c027b09fd009ec1354027b04f3009ec070c027b0267009ec1cb4078900558545801560a96005580b98015615260055850080156020a00558141801560a82005581e780156093a005583218015602d60055809f80156052e0055809380156025200558095801560ac2005584ae801560b32005582ce8015609e20055828a8015604ee0055814880156068a0055805c8015609a60055802a804f6027a014780a38054e05a6069880a3c27ec028f09b500a3c06fc0c25013d8504804f6054a013d8434804f60e0a09f48098c0a6402630a930098c28240263052d0098c0824026300010098c0b6402630a010098c09b4026303cf0098c146c02630a8b0098c152c026307e10098c0e54026305550098c0c04026301010098c045c0263013f0098c0564026303bb0098c123c026302870098c03640263029b0098c10340263037b0098c1c84026302830098c1cd4026302bf0098c0b3c026302d30098c190c026304830098c0a5c0263025b0098c109c0263082b0098c20cc026301d304fd400c6004a00318549800c6141200318334800c6053200318000800c605b200318296800c6140200318152800c60546003181e7800c60a3600318545800c60a96003182a0800c605be00318308800c606060031815a800c605c20031804f800c607720031803a800c6053a0031842f800c6072e003180b9800c600620131807e804c607b2013182cc804c6024e013180b6804c6027e0131809e804c6154a013184c5804c602120131805f804c605a60131815b804c609ba01318248804c6075e01318041804c609720131813981a8200630a8b0018c152c006301730018c2a4c006302a30018c0a940063009f0018c0b84006303030018c2804006305410018c0f3c0063049d0018c04fc006304810018c1664006302d30018401d60fc2007581ca801d60aaa00758080801d602b205788012c2a4c004b0a090012c19a4004b052d0012c1cf4004b02090012c0004004b0a010012c0a94004b02a30012c0f3c004b051b0012c2a2c004b054b0012c1504004b02f70012c03ec004b00f70012c03d4004b00ed0012c1e5c004b03b90012c0f64004b0025003ac217c00eb0507003ac0e5c00eb0283003ac00c400eb00750098c2574026301090098c0ddc026304fd0098c16b40263013f0098c1e4c0263093f0098c04a4026302bf0098c0b2406d10109813b804261412010985028042614be010981c58042609e601098482813e200eb0a8b003ac152c00eb00f7003ac03ec00eb0a93003ac0a8c00eb02f7003ac282400eb0a01003ac0a9400eb0165003ac05ac00eb098b003ac0ddc00eb0a05003ac0e2c00eb0a9f003ac216409f1) (ReplayFast.packedGroup 3 0xbd81c3802f609f200bd83ca802f60bfa00bd82fd802f6108600bd8032802f600d600bd8043802f602c600bd82ab802f610c600bd832a802f609e600bd81cb802f6120a00bd80e7802f603a600bd84fe802f60d7204f4804dc0f3c01370a8b004dc152c01370541004dc2a4c013702a3004dc03b4013703d9004dc03dc013700fb004dc009401370265004dc14b4013701b5004dc06b401370023004dc0004013702d9004dc282401370a01004dc0a940137051b004dc280c01370611004dc0ad4013702e1004dc0b8c013700a1004dc28140137038b004dc0e1c01370795004dc17f4013705fb004dc1964013702d5004dc015401370037004dc129401370111004dc043c0137045f004dc01040f51))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd82a5802f60a8200bd8549802f6054600bd8076802f607b200bd8500802f605ee00bd81dc802f60f2e00bd807b802f601f600bd8012802f604ca00bd8296802f6036a00bd80d6802f6004600bd8000802f605b200bd8130802f6141200bd8152802f60a3600bd8501802f6131600bd81bb802f6094a00bd82de802f6140a00bd802a802f60716) (ReplayFast.packedGroup 0 0x2f6013600bd81e7802f61516))))
def a3 : List (Nat × Nat) := [(17,0x6b107e039018009e04c024410807903000c005a020), (18,0x1ac41c80d4060028012208403c818006002d), (24,0xe2830013c09804001f40f206c02a80f004001d), (27,0x65d2e8155038a05e02e016007c038016808003e01d00c805001c004), (42,0x3b5997838a0fd07203841a80c0048821007e028), (58,0xed60fc07c01c40d005502780c005a01d), (77,0x35883901a80c004882100f2069030015406002d), (94,0x35885c01c80d40600244108079034818006002d), (132,0xcbc1c5072038418009104201fc07e028)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d9001fc0ee4007f03a3001fc0a34007f039f001fc00fc029b027700a6c2174029b039700a6c1ebc029b012700a6c053402a7038700a9c0e2c02a70a0500a9c0e4402a7037700a9c16b402a704fb00a9c044402a7016b00a9c04fc02a7065300a9c085c02a701f100a9c124402a7050100a9c10cc02a702ed00a9c0bcc02a7025b02df405361526014d850080536054a014d8151805361516014d82a5805360bfa014d82fd80536025e014d81bb805360b5a014d808780536027e07c48097c025c025f00930097c09dc025f0a050097c1efc025f09fd0097c13cc025f03310097c0c64025f02430097c070c0391003f8296800fe1526003f8500800fe054a003f8151800fe079e003f828d800fe1516003f82a5800fe007e012f81c3804be0716012f8502804be0722012f81bb804be09f6012f80b5804be0caa012f81cb804be049a012f811e8188a007f0001001fc0b64007f0261001fc2a4c007f0a01001fc0a8c007f0a03001fc17f4007f05fb001fc0b54007f05b3001fc04bc007f0111001fc043c007f0113001fc04c4007f0843001fc2184007f003f01c0404be1526012f8500804be0bf6012f82d9804be0a5a012f8504804be0e7a012f814c804be0002012f816c804be04c2012f8152804be0546012f81e7804be0a36012f8545804be0a96012f8501804be1316012f81bb804be0b7a012f8502804be1086012f80b1804be0caa012f81cb804be049a012f839a804be047a012f832d804be0c3e012f81fc804be0a02012f827a804be050e012f83d38164a01a300250068c099401a3052d0068c06d401a301ad0068c008c01a3009b0068c010401a300010068c0b6401a30a930068c280401a302a30068c2a2c01a3054b0068c127401a301110068c043c01a301130068c045c01a305570068c0344025f05bb0097c2814025f038b0097c0e1c025f014d009840346079e00d1828d80346152600d18504803460a5a00d1810480346004a00d1813280346036a00d180d680346004600d1804d80346025e00d181cb80346054600d180008034605b200d18545803460a9600d1850080346093a00d1808b803460aae00d1808a8034602d600d1808780346022200d180208034604da00d1850380346071a00d181c48034612ba00d1813b80346029a00d180688054e0ada015381e68054e1146015384ac8054e1432015384828054e07520153831d8054e05a6015382428054e0b4e015382448054e001205348068c2a4c01a30a010068c0a8c01a302a50068c2a2c01a3054b0068c0e1c01a3038b0068c281401a3065f0068c09dc01a303cf0068c146c01a303970068c127401a301210068c045c01a30a090068c150401a30a070068c0e3401a302b30068c053c01a303a90068c241401a303ab0068c292401a30a610068c04f401a305b70068c034402a705ad00a9c003402a700b500a9c035c08fd014f84738053e11d605ac80a6c0094029b026500a6c14b4029b01b500a6c06b4029b002300a6c0004029b02d900a6c0984029b0a9300a6c0a8c029b03cf00a6c146c029b0a0300a6c1e54029b05fd00a6c17ec029b02b300a6c0b54029b013700a6c0154029b014700a6c1194029b046300a6c2494029b07b900a6c002408c1014781598051e04c2014781528051e0546014782db8051e01a2014783d38051e09b605ac809ec0b54027b049d009ec04fc027b010f009ec190c027b0463009ec1664027b0297009ec0974027b02910382404e6071601398279804e6120a04f8809bc0acc026f02b7009bc25041275012f8549804be0546012f8000804be05b2012f8545804be0a96012f8500804be093a012f808b804be0aae012f8089804be0222012f8020804be0a5a012f8504804be0e7a012f82a0804be079e012f8126804be10ba012f813b804be0262012f81c3804be0716012f8502804be053e012f81c8804be0b76012f8141804be0772012f8272804be0892012f827d804be050e012f8006804be127e012f816381172008300010020c0b640083052d0020c2a4c00830a090020c2804008302a50020c0a8c008303cf0020c146c00830a8b0020c152c008305410020c280c008306110020c0c0c008302e10020c02840083009f0020c2814008303b90020c0e8c0083038b0020c0e1c008307950020c17f4008305fb0020c1964008302d50020c0104025f00fd0097c0f64025f039f0097c02fc025f07d10097c0da4025f05990097c0a84025f012f009bc0e5c026f04f5009bc1cd4026f023d0462402fe054600bf8171802fe056a00bf8130802fe027200bf809b802fe08be00bf849281ea2008302d50020c0a94008302a30020c0284008302e30020c0b84008302b50020c0b6400830a090020c2804008300bd0020c05cc008303970020c2174008302770020c00dc008300bf0020c202c008301110020c043c0083045f0020c01040f5100bd8236802f6027e07d0804dc00040137052d004dc2a4c01370a01004dc0a94013702a3004dc0f3c0137051b004dc2a2c0137054b004dc1504013702f7004dc03ec013700f7004dc03d4013700ed004dc1e5c013703b9004dc0f640137009b005ec02f4027b016b009ec045c027b0121009ec04f4028f039700a3c1ebc028f095d00a3c0424028f065f00a3c16b4028f000d00a3c02dc028f047f00a3c1054028f00d700a3c0bfc028f051500a3c04a40921013d8549804f60546013d8000804f605b2013d81e7804f61516013d82a5804f60a82013d8076804f607b2013d805e804f6022e013d82ab804f6027e013d808d804f60226013d804d804f605ee013d82ce804f61402013d81dc804f601ea013d807b804f601f6013d8012804f604ca013d8296804f6036a013d80d6804f60046013d8504804f60cd2013d8104804f6054a013d8503804f6071a013d842e804f604ee013d8098804f6070e013d81d4804f60716013d8502804f609fa013d82d6804f61562013d8443804f6127e013d81d6804f6102a013d815e804f60592013d84a681e4a026305fb0098c222c1075) (ReplayFast.packedGroup 3 0x27700a6c0b64029b02a300a6c17f4029b05fb00a6c16cc029b00d100a6c202c029b011300a6c045c029b05570098403460f2a00d182a080346151600d182a580346079e00d1854980346140200d181dc8034604ee00d1816c8034604c200d1815280346054600d18501803460b7a00d1832f80346108600d185028034600ca00d18035803460aae00d184318034609e600d180e78034603a600d184fe80346118e04f4801fc0094007f0265001fc14b4007f01b5001fc06b4007f0023001fc026c007f0041001fc2a4c007f0a09001fc0824007f0001001fc2804007f02a5001fc0a8c007f03cf001fc146c007f0a8b001fc152c007f0541001fc0344007f0293001fc040c007f00ff001fc03f4007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18b81308062e039e018b80e98062e13fe018b81d68062e0576018b82a68062e0ce2018b81e08062e0e0e018b8155801da02db027700b6c281c02db015300b6c0eac02db001300b6c157c0c11015381c58054e140e015380e78054e03a6015384ff8054e118e03ac80a6c1504029b0a8b00a6c152c029b03cf00a6c2a4c029b0a0100a6c0ee4029b) (ReplayFast.packedGroup 0 0x18b85038062e071a018b81c48062e0be2018b81c28062e142a018b81c58062e04ee))))
def a4 : List (Nat × Nat) := [(31,0x1ac41c80d4060024410808003c818006002d), (32,0x1ac41fa0e406a030013c09804201e40d006002a80c005a020), (77,0x1ac41c80d40600244108079034818006002d), (94,0x10007903881b80d806802a8114070030), (95,0x1974ba01c50bc8154078038010007c03a019), (104,0x1ac4ba00ff06002fc0d806402f014406002d010007c03a019), (151,0x19781fa0eb06001fc07e01f), (152,0x358974023c09e04c02100a804f01f008003a004), (155,0x2aa04b023811801800b405202000f8074032004), (156,0x31a039019e0be048821005c028), (158,0x3ab1c0c1c80be05b82a410007f03c81c40d8068032016009e0360180080032014), (163,0x358997cba01c508e02780f205901e008003a019), (166,0x35897401fe0c005f827813008403c81b00c805401800b404001d), (167,0x65f0960314100079038811406002d014808003a019), (169,0x5f907f830017e0af027807c03a019), (182,0x35897e423c0ff06002fc0a804f010007c03a019), (197,0xbf213608e04601fe0c005f82bc13c09801c00b404402000f0074032004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b851c8026e09f2009b80478026e10de04f28020c2a4c00830a030020c0a6400830a8b0020c152c00830a010020c2644008301590020c04fc008301170020c0dcc008303710020c0a2c008302d90020c0e3c008303010020c0eec0083048f0020c1754008300d90020c1a9c008309bb0020c1c840083087b0020c0afc0083012d0020c208c0a8d0039816c800e604c2003981e7800e60a360039801f800e6072a00398180800e607760039806c800e600720041839080106057e07888012c280c004b0a930012c1bec004b0a010012c1714004b0a050012c0e2c004b03870012c17ec004b05b30012c2884004b02a30012c0a94004b01df0012c1964004b01230012c0484004b01170012c1e54004b05410012c0f3c004b02a70012c0d3c004b0a8b0012c152c004b03510012c154c004b03730012c0dc4004b00f50012c1e5c004b09bb0012c0034004b00c50012c02dc004b04150012c0304004b047f0012c0164004b00d70012c0f04004b00ab028a4008e0532002385498008e1412002382968008e0412002380008008e04c2002385008008e054a002381e78008e0a36002385458008e0a96002382a08008e1406002380118009604a6002582e3800960efe0025844280096140a002581dc800960716002581c3800960f2a002582fd80096004a00418150801060fc2004180b9801061356004181cb8010614220041840e8010610ba0041813b8010610fa004180358010614f2004184318010609f200418279801060326004180e28168a004b052d0012c2a4c004b02a50012c2824004b02090012c008c004b08850012c171c004b0a050012c0e2c004b03870012c17ec004b07950012c0f3c004b0a030012c1dfc004b03a30012c1504004b0a8b0012c152c004b0a010012c0ee4004b04e10012c0a8c004b03f30012c1f2c004b02530012c1cf4004b00010012c0984004b051b0012c255c004b01130012c04fc004b00250020c0404008300fd0020c0e54008307970020c0e7c0083003f0020c20f4008302770020c04bc0083085d01cb400fe0412003f81e7800fe0a36003f8132800fe103a003f8283800fe106e003f849880e5a004b05410012c2a2c004b054b0012c0f3c004b0a930012c2804004b0a030012c008c004b077f0012c0ee4004b09570012c05ac004b01130012c1384004b02a50012c0a8c004b03f30012c1f2c004b052d0012c2824004b02090012c2214004b05c70012c2814004b038b0012c0e1c004b05fb0012c16cc004b02530012c1e54004b07770012c0004004b02610012c146c004b0025001fc00fc0083083d0020c09dc00830041004dc17f4013701b5004dc115c01370193004dc13cc013707e5004dc25640137008f004dc1e44013704bf004dc0e5c01370a0f004dc1ca401370283004dc091c01370643004dc0a5c0ec50041854980106140200418000801060a8200418545801060a96004181e780106140600418011801060efe004181dc8010612ae00418089801060b8e00418502801060716004181c3801060f2a0041829680106054a0041850480106041200418442801060bf60041812980106107a0041813b80106027e0041808b8010602d60041808780106022200418270801060546004181f9801060f960041828d80106026e0041827c801060082009b842e8026e072e009b83df8026e12b2009b81e3813ca008302990020c2a4c008303cf0020c146c008305e70020c2a2c00830a030020c0e54008306070020c0c0400830a530457400fe0a82003f8545800fe0a96003f81e7800fe1526003f8500800fe1406003f83bf800fe0772003f84ab800fe0232003f80b5800fe0b8e003f8502800fe0716003f81c3800fe0bf6003f83ca800fe09c2003f8152800fe0546003f81f9800fe0f96003f8129800fe1412003f828d800fe04ca003f840e800fe08ae003f80c9800fe09e6003f83f2800fe10c6003f84ac800fe011e003f83c8800fe097e003f813b800fe072e003f8507800fe0e52003f8141800fe048e003f8321800fe052e07628012c048c004b01210012c045c004b05410012c0f3c004b0a010012c1dfc004b03b90012c1384004b02a50012c0a8c004b03f30012c1f2c004b00f50012c1e5c004b08af0012c0034004b00c50012c02dc004b04150012c0304004b047f0012c0164004b00d70012c0efc004b00ab028a4008e0a5a002385498008e14120023839e8008e0532002381048008e00020023816c8008e1402002381518008e079e0023828d8008e1516002382a58008e0a82002380128008e04ca002380da8008e035a00238011800fe0136003f8020800fe007e00e181508038602e600e181cb803860e6a00e1842e8038604ee00e180d080386074600e180a680386052600e180818038601fa00e181ec80386073e00e1814680386047a00e1832d803860b6a00e181fc80386118a00e182808038613b200e184e780386050e00e184e98038601c201a780168069e056601a7822f8069e008e064080d0c0004034302d900d0c09840343052d00d0c2a4c03430a0100d0c0a94034302a300d0c16ec034302b900d0c028c03430a0500d0c0e2c0343038700d0c1e54034305fd00d0c04c4034302b300d0c0b540343004700d0c01140343006500d0c2504034303c100d0c16e40343028300d0c16dc0343044900d0c1e9c03430287022f405360a5a014d8549805361412014d842e8053604ee014d8020805360002014d850080536054a014d8151805361516014d82a5805360a82014d81e780536140e014d81c6805360712014d81dc805360746014d80a680686070e01a181c580686140a01a181c8806860cc201a1832f8068607ee01a1808880686021e01a1808980686023201a1808d80686034201a782b68069e114601a782d98069e0eee056880d0c2a4c0343038b00d0c28140343066100d0c150403430a8b00d0c152c034303cf00d0c2804034303b900d0c09dc0343053f00d0c281c034302d500d0c05b403430a1500d0c062c034303ab00d0c1fcc0a39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2580118009614060025814c800961516002582a5800961402002584c880096027e002580918009602d600258089800960b8a00258502800960716002581c3800960f2a002582a080096079e0025815380096069e002581a8800960aa60025815180096054a002580ef800960df6002585108009606e6002581b8800960a5a00258504800960e7a002580008009604c20025828d800960bf60025832c800960b6600258012800e6020600398080800e601fa003981ec800e61376003981ca800e60f2e00398053800e6018e0039801f800e60182003982b4800e60136003981cb800e6024e00398329800e609220039817881402004b0a030012c2a4c004b00230012c1bec004b0a010012c1714004b0a050012c0e2c004b03870012c17ec004b05b30012c2884004b02a30012c0a94004b01df0012c1964004b02990012c2a2c004b054b0012c2644004b01590012c04fc004b01170012c0454004b016b0012c044c004b07950012c1504004b03cf0012c0a9c004b034f0012c0d44004b05530012c0a2c004b052d0012c2824004b073d0012c0004004b02d90012c146c004b0025001cc00e401c305690070c010401c303950070c026c01c303970070c1efc01c309590070c13cc01c3086f0070c13e401c302d30070c0adc01c305a70070c121401c304890070c00240a69009b808b8026e021e009b80888026e140a009b81c58026e070e009b841b8026e049a009b82fe8026e117a009b809b8026e13fa) (ReplayFast.packedGroup 0 0x961526))))
def a5 : List (Nat × Nat) := [(17,0x6b1072035018009103c818006002d), (18,0xd620d4060027812208003c818006002d), (32,0x1ac41ca0c004001f40f206c03400c005a01d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51b001ac008c006b0399001ac0824006b0001001ac0b64006b0261001ac02ac006b0025001ac0e5c006b00c5001ac195c006b0165001ac155c006b0a41001ac0994006b081d001ac00d4014b04c50052c0844014b0287005240316140a00c581518031605ee00c5850480316151600c582a5803160a8200c581e78031604ee00c5804980316021200c583df8031614be00c584fe8031601e200c582798031612b600c580df81672014b05410052c0f3c014b06570052c29ac014b01630052c0594014b016f0052c11dc014b05570052c0eec014b042b0052c1424014b025d0052c0b74014b08630052c0b24014b01410052c2094014b00a50062c121c018b0259025b402ae140200ab81b8802ae06e6086a8020c28140083038b0020c0e1c008305fb0020c1e5400830a930020c16f4008302a30020c0bdc0083028f0020c14b400830a090020c1cf4008303cf0020c146c008300230020c0e64008302090020c0004008302d90020c0a9400830a030020c1bec008302b50020c0b84008302e30020c0284008300250020c0e5c008300410055c0e54015708650055c2324015702650055c17f4015700ab0062c024c018b07bf0062c245413f900ab8502802ae071600ab81c3802ae140600ab801b802ae0bbe00ab813a802ae13fa00ab846681412008302a30020c0b94008302e30020c280c008306fb0020c2814008305410020c2a2c0083054b0020c0f3c00830a010020c0bdc008303b90020c2824008303bb0020c05bc00830aa10020c132c008302770020c0424008307bf0020c297c008309fd0020c03c4008304f30020c256c008301bf02ce400960bf6002581e7800960a360025801180096073200258000800960a5a002585498009614120025815280096049e002583af800960fd20025853d80096036a00258068817f200470a930011c28240047052d0011c0824004702a50011c0f3c0047051b0011c2a2c0047054b0011c008c004b00250020c0a84008301730020c0f5c072d002580118009605020025854980096140200258296800960c0a002582e180096140a002581c580096070e002582fd800960b6600258501800960546002581528009603b2002580ed80096101e002583e6800960cb2002581e78009603ba002583d8800960746002582a0800961516002582a580096077200258512800961412002581048009600020025828d8009612c6002580b580096004a00418020802ae072a00ab8047802ae072e00ab80558031601fa00c581ec80316073e00c5809380316025e047a8055c0f3c0157051b0055c2a4c0157052d0055c2824015702090055c008c015700010055c0a8c015702a50055c0764015701db0055c280c01570a8b0055c152c01570a250055c18140157080f0055c1f3401570a010055c170c01570a050055c0e2c015703870055c1964015702810055c17ec015705b30055c1ec4015705410055c0ee4015709630055c0094015700410055c0e540157008f0055c0e5c015701170055c044c0157010f0055c0444015706690055c0b64015700ab0062c0314018f01b50063c20a4018f04f90063c0b4c0d3100c5829680316152600c58302803160b8600c5850280316071600c581c3803160bf600c5850180316054600c581528031603b200c580ed80316101e00c580ee803160f9a00c5851280316050200c5800080316140200c582fe80316026200c5809b80422015703870055c0b64015702610055c09940157081d0055c20a4015704f90055c0b4c0d31008f85048023e054a008f812680f5a00830a030020c2a4c008307b10020c2a2c0083054b0020c2804008305410020c0f3c008303b90020c258c008301590020c04fc008301170020c0b640083038f0020c0c04008301010020c0eec0083048f0020c1754008300d90020c1a9c008309bb0020c1c840083087b0020c0afc0083012d0020c208c0a8d002580918009602420025808b800960a82002581e78009614020025815180096054a002580ec8009603b6002583d8800960772002584078009605020025807a8009601da002583cb80096115a002581ec80096001a0025806280096016e0025820a8009608fe002580608009600b20025806b8009607820025805581452004702990011c2a4c00470a090011c14b4004702090011c0004004702610011c0a94004702a30011c09b4004703cf0011c146c00470a8b0011c152c0047073d0011c008c004b03710012c077c004b06690012c0094008302a10020c1f84008301730020c26ac008303970020c22f40083003f0020c06b4008306250020c112c008304230020c2464008306810020c0d14008301d70020c100c008303150419400fe1526003f82e2800fe13fa003f8502800fe0716003f81c3800fe0bfa003f83ca800fe0546003f8152800fe03be003f8501800fe0df6003f8510800fe04c2003f8500800fe0bf6003f832c800fe103a003f82d9800fe0056003f8463800fe09ea003f801f8010609f20041815b8010614f20041841f801060aba0041800a80f02007f035b001fc0d54007f026d001fc2a2c007f086f001fc0c94007f04f3001fc0ef4007f008f001fc099c135100258549800960046002582e280096140a002581c58009614120025815180096054a002580ef800960cd2002582a080096079e0025815380096069e00258500800961516002582a58009606a2002582a98009614060025837d8009606e2002581458009605320025829680096041200258000800960a36002584c88009602d60025808b80096027e00258012800fe035a003f801c800fe13fa003f854c800fe0136003f81cb800fe007e004181ca8010602020040804dc282401370a01004dc25740137008d004dc09dc0137075b027a400fe0e7a003f80d6800fe0412003f8283800fe0506003f814c800fe106e003f838a800fe0846003f827a800fe0a02003f81f5800fe152a0546801cc06b400730a09001cc2804007303cf001cc146c00730853001cc242c00730397001cc09dc12b9) (ReplayFast.packedGroup 3 0x2584648009604ca002582fe80096004a00a581cb80296014a00c780498031e0f7e00c7848a827f2014b038b0052c0e1c014b07950052c0b64014b02610052c0a8c014b08430052c011c014b00450052c0194014b01630052c155c014b01370052c198c014b047b0052c13e4014b04f50052c0a5c014b0325021840096079e0025828d800960046002581cc800960a5a002581288009611ba0024801ac2a2c006b054b001ac2a4c006b0a09001ac2804006b04a5001ac1504006b03cf001ac0a8c006b02f7001ac0ee4006b0469001ac1f74006b0a03001ac1564006b08af001ac0a94006b05ad001ac0104006b0a05001ac0e2c006b0387001ac17ec006b0795001ac16f4006b052d001ac1cf4006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2582a5800960fba002582a080096079e002581dc80096051e002582968009614120025839e800960a36002580118009607320025810480096000200258152800961406002582ac80096094a0025823480096115e002582d6800960b7a00258502800960716002581c3800960bf60025802080096006a002581ca8009610ca002581b28009604a2) (ReplayFast.packedGroup 0 0x961526002585008009605460025817b800961516))))
def a6 : List (Nat × Nat) := [(17,0x1ac418009103c818006002d), (18,0x35885c01a80c004f024410006c034818006002d), (28,0x6b10e285f81c20d405d827c12208404001e40c8054), (31,0xd620e506002e813c09804880c005a01d), (71,0x38a0ff07e83841aa0d0), (77,0xd626340e285f81a80a004f821010007f03c81900a803b), (85,0x1d58e0665d0e285c01ca08003e81c40c8030), (98,0x6b132f07141f20e4070830012208403f81a407e01f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52d0020c2a4c00830a090020c1cf4008303cf0020c146c008300230020c0e64008302090020c0004008302d90020c098400830a010020c0a94008302a30020c280c008305570020c010401af0395006bc219401af08c9006bc099401af00d70070c138401c303f30070c171c01c301df0070c0c3c01c303090070c284401c307cb0070c281401c3038b0070c0e1c01c307950070c17ec01c300a50070c1ddc01c301370070c16cc01c308890070c0e5c01c30a0b0070c04bc01c307cf0070c0cb401c3073b021e4035e0a5a00d781e78035e0a3600d780118035e073200d780208035e072a00d784648035e004a00d780b58035e0a8200d785458035e0a9600d785498035e140200d781518035e05ee00d781dc8035e051e00d785048035e0e7a00d781048035e000200d781528035e140600d780688035e072e00d7806b8038611be00e182e2803860df600e1801f80386053600e18502803860f5e00e1848a803860f9e0478806bc0f3c01af051b006bc2a4c01af052d006bc008c01af0399006bc0a3c01af0041006bc0e5401af00d1006bc0e5c01af0a09006bc082401af073d006bc219401af0265006bc232401af0251006bc0d9401af02a3006bc000401af02d9006bc009401af0117006bc155c01af016b006bc044c01af010f006bc044401af02f7006bc098401af02a5006bc2a2c01af054b006bc150401af0a07006bc0e3401af00d70070c184401c300e100a6c0e1c029b03a700a6c0cd4029b04fd00a6c1db4029b00ef00a6c03e4029b04ed00a6c1674029b03a900a6c1fb4134100e1829680386079e00e1828d80386004600e181cc80386119200e181288038606ca00e1854980386141200e1810480386000200e18500803860f2a00e182fd803860bfa00e18098803860a2600e1809b8038604ee00e1804980386012e00e1809c8038613fe00e1846680386122a00e1820480386065a09fa806bc0f3c01af051b006bc0e5c01af0a01006bc280c01af0a05006bc0e2c01af0387006bc17ec01af0659006bc17f401af087f006bc0314108500d1812880346141200d181528034611ba00d183b58034611ea00d1825a803460e6a00d184c480346066a00d1830e803460c4600d1811681c9a008300250020c05640083016b0020c044c00830a930020c0a8c008302f70020c0f3c0083051b0020c008c008303990020c28240083052d0020c0824008300010020c098400830a010020c0a9400830a8b0020c152c00830a030020c15e4008300410068c0c1401a304e10068c0fcc01a305c70068c077c01a30a050068c0e2c01a303870068c17ec01a300a50068c0e5c01a3094b0068c132c01a307bf0068c09dc01a30a5f0068c27f401a30a0d0068c0c6401a303c70068c24cc01a304f90068c0a440c5900a582fd80296054600a581528029603be00a58504802960e7a00a5850080296049e00a583af8029604ee00a5843e8029604ca00a5840e802960422040a8020c0004008300250020c0564008305790020c045c0083016b0020c043c008301110020c2a4c008302a30020c0bdc0083052d0020c28240083073d0020c2804008302a50020c0f3c0083051b0020c2a2c0083054b0020c0294008303970020c252c008300410068c171401a303710068c0dcc01a30a050068c297c01a30a0d0068c0e2c01a307cf0068c21bc01a304f90068c03e401a308e704dd4010604ee0041854980106140200418000801060af2004183d7801060a8200418545801060a96004181e78010605460041817b8010607720041828d801060046004181cc801061412004182968010604120041829f801060a7a0041850380106071a0041806880106070e004181c580106140a004181c880106018e004182628010604ca004180da80106008200d782658035e0dc600d7804b8035e13fe00d781d68035e075600d783968035e07a600d784ad8035e075200d780df8035e01e2059c8068c150401a30a8b0068c152c01a303cf0068c2a4c01a30a010068c0a8c01a302f70068c0ee401a3051b0068c008c01a303990068c282401a3052d0068c082401a300010068c0b6401a302a50068c17ec01a300c50068c0e4401a300c70068c131401a302650068c06d401a305fd0068c0acc01a305810068c16b401a300af0068c03bc01a300b10068c151c01a303f102c34031e0af200c7816c8031e050e00c781dd8031e085600c781648031e028600c7849f8031e0a0200c783a7813ea014b00010052c0094014b01590052c15e4014b0a930052c0a8c014b02d90052c045c014b05570052c044c014b03cf0052c146c014b00230052c0e64014b02610052c14b4014b0a090052c2804014b02a50052c093c014b00a50063c1714018f08550063c1fac018f0a050063c13d4018f003f0063c0e2c018f07550063c0e1c018f0a4f0063c2074026100a5829680296079e00a5828d80296004600a581cc80296049e00a5800080296004a00a580ac802960af200a5854980296054600a5816c80296022e00a582ab80296022600a5808780296022200a5850480296140200a58152802960ebe00a583f48029604ee00a5813280296036a00a5809880296070e00a581c580296140a00a58020802960b6600348020c2a4c008302a30020c0bdc008302d90020c0984008302a50020c2a2c0083054b0020c281c0083038d0020c0e24008306370020c278c008305810020c16b4008300af0020c03bc008300b10020c129c008305470020c0fc4008302bf0020c1744090d0035813b800d6140e003581c6800d60712003580b6800d61146003583bb815a2004b0a930012c0a8c004b02f70012c0a3c004b03cf0012c146c004b00230012c0e64004b052d0012c2804004b02a50012c2a2c004b054b0012c1504004b07dd0012c0094006b0101001ac03f4006b03d9001ac0e54006b062d001ac0a34006b00ef001ac0d94006b0251001ac16b4006b0a05001ac0e2c006b04f9001ac0cb4006b0647001ac1414006b09bb001ac1cbc006b0373001ac1a340e4d) (ReplayFast.packedGroup 3 0x4390020c1d1c008304ad0020c0d9c008305c50020c28840083035b0020c02ac008303230020c09dc008301d70020c2814008301190020c0cb4111d002582a0800961516002582a580096079e00258549800961402002581518009605ee002581dc80096051e0025828d800960046002581cc800960a5a00258152800961406002580128010602d6004180208035e020600d780808035e01fa00d781ec8035e072a00d783168035e05f200d780778035e06ca00d781288035e115e00d782d68035e01a200d785028035e072e00d781c58035e070e00d7827c8035e0bf600d783238035e10fe00d784dd8035e08f600d781b980422008300250020c045c008301130020c043c008301110020c0a3c0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2090020c1cf4008303cf0020c146c008300230020c0e64008300250020c06b4008307a50020c1314008308650020c0a94008308850020c0a8c008302f70020c0004008302610020c28040083026d0020c2a2c0083054b0020c150400830a070020c0e3400830a030020c093c008307150020c214c008307590020c24a4008307e90020c1d240083) (ReplayFast.packedGroup 0 0x20c2a4c00830a090020c14b40083))))
def a7 : List (Nat × Nat) := [(18,0xd620d40600278122080034818006002d), (26,0x1ac4bf211e07f83501800bf04c01780a804f010007c03a004), (32,0xd620ff06a0300122080034818006002d), (82,0x32e974038a11e07f83e41c20d40680278138085), (99,0x1ac4d1217c070837410007f03e81c40dc06c02780c005a01d), (104,0x1c507f83f41f20e8070835013c084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c70020c0e44008302a30020c0004008302d90020c00940083049d0020c045c008305570020c0564008301150020c05ac008301130020c043c008301110020c14b400830a090020c1cf40083051b0020c008c008303990020c0824008302610020c0a9400830a070020c0e34008303890020c0104019b02770066c1d7c019b03970066c1ebc019b00c70066c1314019b02650066c06d4019b00290066c0e1c019b01650066c2854019b06370066c278c019b05810066c273c019b05ad0066c1afc019b09e10066c0cb4019b09050066c0eac019b0a490066c2484019b0a610066c0c64019b05a10066c1674019b018b0066c0364019b05150066c03340343057700d0c04cc0343038300d0c0974034301bd03be4062e0856018b822f8062e0536018b80a18062e04be018b8263813da02cb038700b2c0e2c02cb027700b2c2a4c02cb05c700b2c0a8c02cb02d900b2c155c02cb0a0900b2c280402cb02a500b2c2a2c02cb054b00b2c14f402cb0a0700b2c0e3402cb04cb00b2c025c02cb009500b2c27fc02cb03ab00b2c0eb402cb090500b2c256c02cb03a900b2c099c02cb01bf00b2c239c02cb08d700b2c169c02cb042100b2c1c9c02cb05ad00b2c002402cb000300b2c0a440a3d0029816c800a60f2a002982fd800a60cb2002982fe800a60566002982c0800a60b5a002980b2800a601b20029828a800a60032002982bb800a608ea0029801480f02026700a70099c04cc099d016581598059607760165822f805960586016582818128a008305410020c2a2c0083054b0020c0f3c00830a930020c2804008300e10020c16ec008303b90020c1844008305c70020c0a8c008300010020c0b64008300250020c1274008301170020c155c008301590020c046c008301190020c05ac008301130020c043c008301110020c146c008300230020c0e640083052d0020c2824008302a50020c14fc0083004100b2c252c02cb038700b2c0e5c02cb024f00b2c1d7c02cb07e900b2c099402cb01b500b2c00d402cb0a1500b2c278c02cb014d00b2c27cc02cb071300b2c0b3402cb018b04dc40536142a014d82a0805361516014d82a580536079e014d8500805360772014d850480536140e014d841c8053603a6014d84f4805360756014d83f981a72006b05b3001a40386152600e1815180386000200e1816c80386151600e182a580386140200e1801280386093a00e1808b803860aae00e1808980386021e00e18088803860a5a00e18504803860e7a00e181e7803860a3600e1801180386073200e181048038604c200e1850180386140a00e181c580386070e00e183ca803860bf600e1807080536072a014d84328053606ca014d8128805361192014d8132805360bfa014d809b8053609f2014d832380536029a0165805280596107a016581cb805960126016583e780596122a09fc80a6c2814029b038b00a6c0e1c029b05fd00a6c1e54029b0a0100a6c17ec029b077700a6c0984029b02a500a6c0a8c029b03cf00a6c146c029b0a0300a6c0154029b033500a6c04c4029b084300a6c085c029b062100a6c21fc029b05ef04fe40386140a00e181c580386070e00e182fd803860f2a00e1854980386054600e180008038605b200e18545803860a9600e1850080386004a00e1824e80386022e00e182ab8038602d600e1808980386021e00e1808880386079e00e1828d80386004600e181cc80386141200e1829680386041200e1813080386054a00e182a080386140600e180708053609c2014d81f9805360efe014d8052805360772014d81cb8053612ce014d852f805360f9e014d8279805360326014d81e38053608ae014d827c8053604ca014d80da80536026e05fc8070c000401c30a8b0070c152c01c30a930070c280401c300250070c127401c301590070c15e401c303a10070c281401c3038b0070c0e1c01c305fb0070c1e5401c302a30070c0b6401c301170070c155c01c301150070c05ac01c301130070c0f3c01c3051b0070c008c01c303990070c14b401c30a090070c010401c302770070c1d7c01c303970070c132c01c30a5f0070c042401c307cf0070c27f401c304f30070c0adc01c305a70070c256c01c300090070c099c01c301bf0070c0e7401c304890070c1c9c01c302c30070c19f401c303bb0070c036409ed004182fd801061402004182d9801060f2a004183bb8010614120041839e801060412004181e7801060a36004182b48010604ca0041853d80106098a0041812780106050e004181cb801060c5209428012c14b4004b0a930012c2824004b073d0012c0f3c004b051b0012c008c004b03990012c0824004b02a50012c0094008301ad0020c2214008304c50020c1e94008300410070c171401c303730070c0384029b027703a340106079e0041828d801060082014d81cb805361516014d82a5805360046014d8296805361526014d8504805360412014d839e80536004a014d80d68053610ca014d8080805360732014d8262805360a82014d8500805360546014d817b805360772014d800080536054a014d80a6805960722016581bb8059602b200c680a6c0f3c029b051b00a6c0104029b039700a6c14b4029b002500a6c06b4029b0a9300a6c2824029b020900a6c0a94029b0a0500a6c0384029b027700a6c297c029b085b00a6c1cb409e500e1850280386071600e181c3803860f2a00e181e7803860a3600e1802080386072e00e1829680386152600e18504803860e7a00e1801180386073200e1810480386004a00e180d680386098a00e1814380386151600e182a58038610ca00e18080803860a8200e1850080386054600e1817b80386077200e180008038605b200e1813080386140600e1806b803860f5e00e184a58038614d600e180b28038602d600e180b7803860aae00e183ee803860c9e00e1823480386018e00e18284803860b7a00e181cd8038613fa00e1828e8038606da00e1844680386121a09d0806bc282401af0a01006bc15e401af0aa1006bc05640949) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2090020c0004008302d90020c098400830a010020c0a8c00830a8b0020c152c00830a070020c0e34008303890020c1274008301110020c043c008301130020c05ac008301150020c045c008305570020c0384008305c70020c18440083004100b2c0e5402cb086500b2c094402cb08c900b2c099402cb00cd00b2c0e5c02cb016500d8c0e1c036301a100d8c069c03630a1500d8c18dc036309e300d8c06c4037b08cd00dec1394037b044900dec273c037b028700dec003408b901b1813b806c6070e01b181c5806c6140e01b181c6806c6124201b184ff806c6120a01b184a380ea2034f038b00d3c281c034f009300d3c0254034f09ff00d3c2454075901a181c580686140201a18308806860f5e01a182a080686151601a182a580686079e01a182dd80686077201a18503806860cc601a1834180686075a01a1848a827fa02cb052d00b2c0f3c02cb051b00b2c008c02cb039900b2c232402cb0a9300b2c282402cb020900b2c000402cb0a0100b2c281c02cb079500b2c17ec02cb013100b2c17f402cb051300b2c024c02cb009700b2c09dc02cb013700b2c04e402cb09ff00b2c245402cb04ff00b2c241413f500cd8128803360b8e00cd8504803360e7a00cd8152803360ed600cd847a8033601a200cd839a803360c1600cd84c38033609ca00cd84c4803360472061c8020c2a4c008300e10020c1844008303a10020c150400830a8b0020c152c008303cf0020c2804008305bb0020c0ee40083) (ReplayFast.packedGroup 1 0x20c00940083052d0020c2a4c00830a090020c1cf4008303cf0020c146c008300230020c0e640083))))
def a8 : List (Nat × Nat) := [(18,0x6b106a0300122080034818006002d), (20,0x1ac4cbe5d00be047823811806a031413c09804202000fa06c02f015009e045016808003a004), (26,0xd625f908f03fc1a80c005f82600a804f010007c03a004), (32,0x1ac41c80d40600278122080036018006002d), (102,0x65f0e283fc1fa0f907203841a809e), (107,0x381997438a08003f81f40e206e03601a40b805501f00f006001d), (153,0x17103f819c0bc05802b813c092016), (166,0x6b12fc871425c10007f83901a80c005f82dc13c06401f00c003c004), (197,0x1b6c2f811c070833c19a08003f81f40d805c01e008003a014), (208,0xd6265f2fc87142fc0fd07c83841bc0d006002000fe03e), (211,0xbf20fd07c83841bc0d006001fc07e01f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x583005cc004c017303ad005cc02c4017308a3005cc0e9401730777005cc25bc01730755005cc27fc0173002b005cc1ae4017302bb005cc151c01730695005cc0be4017302fb0539402c6056600b18472802c60b0205ac8009c0e2c002702770009c1cd400270a070009c20e4002701d30009c187c002709ff0009c0eac0027029b0009c00ac002700130058c014c147d00ad82a0802b6079e00ad81dc802b60cbe00ad82fd802b60cb200ad8098802b60bfa00ad82d9802b6008e00ad8061802b6022600ad8159802b60b0200ad82c1802b60b5a00ad8057802b601de00ad8056802c6016200b983e1802e60a8e00b98060802e6017205148030c2a4c00c30a090030c0f3c00c3051b0030c009400c30a8b0030c152c00c301710030c0e5c00c300230030c0e6400c3052d0030c1d7c00c302770030c040400c302a10030c1cf400c302090030c000400c302d90030c098400c30a010030c0a8c00c3026d0030c150400c30a030030c281400c3038b0030c0e1c00c307950030c17ec00c300410030c03f400c301b50030c17f400c302b30030c06f400c305b30030c0184037f077700dfc15a4037f01bf00f1c011c03c7004500f1c019403c7006b00f1c29e403c7077f00f1c0ae403c7057500f1c13e403c7066900f1c120c03c7094100f1c096c03c701c900f1c13d403c707b700f1c095c03c7053500f1c106403c7089b00f1c071409e501c9850280726107201c980e9807260a6209fc8030c281400c302d90030c155c00c300630030c0184039309a700e4c2064039309fd00e4c20e409e901bf82a0806fe151601bf82a5806fe079e01bf8549806fe140201bf81dc806fe0b6601bf8502806fe071601bf81c3806fe0f2a01bf813b806fe141201bf8136806fe0eee01bf82b4806fe01fe01bf8035806fe09ea01bf8418806fe0eaa01bf8463827f2037b0a0500dec0e2c037b038700dec17f4037b05fb00dec1e54037b027700dec2a4c037b0a0900dec2804037b02a500dec0a8c037b026d00dec2a2c037b054b00dec1504037b03cf00dec0b84037b00a100dec027c037b077700dec0ee4037b00ff00dec13d4037b04ef00dec1c04037b004500dec01a4037b071d00dec20c4037b075504fe403fe140a00ff813b803fe0e6a00ff841c803fe03a600ff830f803fe13fa00ff8279803fe0a6200ff814d803fe00560a3e807ec0e2c01fb0387007ec17ec01fb0a09007ec1d7c01fb0277007ec082401fb0a01007ec0a9401fb07e9007ec094c01fb077f007ec029401fb0457007ec0ee401fb006b007ec064c01fb086302794010604ca0041840e801060422040a8012c14b4004b0a930012c2824004b073d0012c0f3c004b051b0012c008c004b03990012c0824004b00010012c0b64004b0a010012c0a94004b026d0012c2a2c004b054b0012c1504004b00250020c010401fb01ad007ec064401fb0865007ec131401fb0101007ec155401fb0287007ec045c01fb0159007ec18a401fb03bb007ec10ac01fb03b9007ec0b0c01fb02c9007ec0a6c01fb0699007ec24fc01fb0789007ec121c01fb0823007ec096c01fb026b007ec151c01fb082b007ec20cc01fb028d007ec273401fb0373007ec07f401fb01f9007ec1cb401fb043b0393401060a5a004185498010614120041839e80106079e0041828d801060046004181cc801060412004180008010614020041815280106140600418020803f60b8a00fd837d803f606aa00fd8502803f6074200fd81c5803f6070e00fd82fd803f60b6600fd807e803fe072a00ff8432803fe04a200ff8464803fe11ba00ff846f803fe04ca00ff801f803fe072e00ff814d803fe048a00ff8466803fe122a00ff827b803fe0e1200ff83df803fe09ea00ff8016803fe052e00ff838080eca01fb0a03007ec2a4c01fb0041007ec1bec01fb0a01007ec171401fb0a05007ec0e2c01fb0387007ec17ec01fb05b3007ec1e5401fb0541007ec0f3c01fb02a7007ec0d3c01fb0a8b007ec152c01fb0351007ec154c01fb0a21007ec0dcc01fb0371007ec0a2c01fb0025007ec146c01fb0023007ec0e6401fb0001007ec0b6401fb052d007ec0a9401fb0101007ec155401fb0113007ec05ac01fb0117007ec038401fb0397007ec250c01fb0a5f007ec1f3c01fb04f3007ec0ca401fb086f007ec172401fb04f9007ec0a5c01fb02b7007ec239c01fb05a7007ec124401fb0823007ec26ec01fb0009007ec1ff401fb0589007ec0134078100e1850180386152600e1837d80386140200e182e280386140a00e181c580386070e00e182fd803860b6600e1851080386054600e181528038603be00e1832c80386079e00e1828d80386004600e181cc80386000200e18130803860a5a00e1850480386049e00e1842a803860fd600e1827a80386103a00e1801f803860bfa00e1830d803860eaa04f28020c00940083052d0020c2a4c00830a090020c1cf4008303cf0020c146c008300230020c0e64008302090020c2804008302a30020c2a2c0083054b0020c1504008300410070c0a4c01c301030070c040401c300ff0070c03f401c303d90070c0e5401c308650070c0ee401c303a30070c0e7c01c302510070c099401c300e100dec06f4037f039100dfc13ec037f068d03b6406f6079e01bd828d806f6072e01bd8296806f6004601bd81cc806f6119201bd8549806f6141201bd8104806f6000201bd816c806f604c201bd8500806f6151601bd82a5806f6140601bd8502806f6071601bd81c3806f60f2a01bd82fd806f60bfa01bd843f806f6025e01bd8159806f602ca01bd80d8806f6108601bd82de806f608d601bd8088806f602d601bd823c806f60a5601bd824c814520363004700d8c058c0363047900d8c14ac03630499028a40596056601658502805960716016581c380596140201658152805960546016585018059605c201658171805960142016583bb80596006e016582ef80596059a016584fe80596122a04f48070c094401c307350070c247401c3023d0070c1cc407f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x63f0027c0eac009f02970027c08b4009f022f0027c25a4009f059d0027c13c4009f007d0027c013c0113001f02e5401b60716006d813b801b61526006d8504801b60e6a006d8545801b60a96006d8503801b61072006d80e9801b6029a006d830f801b613fe006d81d5801b600da00898044803f6053600fd8029803f60a7600fd815e801fa01730387005cc0e2c01730541005cc2a2c0173054b005cc0f3c01730a93005cc2804017305bb005cc0ee4017302a3005cc0a940173065f005cc198401730611005cc09dc01730a09005cc09b401730a07005cc0e3401730389005cc14fc017305f3005cc179c0173053d005cc00d4017305b3005cc011c01730045005cc01ac01730087005cc044c0173) (ReplayFast.packedGroup 2 0x89850a80226152600898504802260cd20089814e802260a5a0089810480226000200898136802261516008982c0802260a4e008982a680226139e008982808022609ee008981ce8022606da008983a78022603de008980c4802260f56008981fe810ca009f03ad0027c1d7c009f02770027c1cd4009f05e70027c1504009f03cf0027c25d4009f))))
def a9 : List (Nat × Nat) := [(9,0x2fc84001fe0e406f035019e0c005f82dc0dc04f01800b403e01d), (18,0x3588350180091040018006002d), (32,0x5d008003e41c20de0680278138021), (39,0x6b131b17e4aa810007f83e41c80e106a033c1760b603701900a804f01800b4032004), (48,0x1ac4cbc0e406a030013c09103e818006002d), (54,0xd625f908003fc1c80de06a030017e0b704f01f40c803c01800b403c004), (68,0x36d9ac42380ee072037818009e04882100fa06002a00ec05a02000f0064028004), (86,0x1ac4cbe5d0062827813008403e81c40c8054027811407c030016808003a004), (88,0x32f84702300c503e811406e02d010007c03a019), (92,0xd6265f2e884001fe0f907203781a80c005f82600fa030016808003e01d), (112,0x1ac423c0ff072835018009e048818006002d), (127,0x32f04001fe0e406f035019e0c005f82dc15806e018007c03a00e), (178,0x65e2aa07141fa0f907083781a00c002f015407c02d010007c03a019), (216,0xd6211f04001fc0dc06702f015009e03e01e008003a014), (228,0x19782000ff072035019e0c005f82dc15802b)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52d0016c2a4c005b0a090016c0824005b073d0016c013c005b08650016c0994005b03990016c0e54005b08c90016c0094005b02a10016c0004005b02610016c2804005b0a8b0016c152c005b05e70016c1504005b053f0016c281c005b038d0016c0e24005b00610016c0e5c005b01050016c01b4005b05c70016c1844005b06690016c0e84005b00b90016c0384005b002d0034c285400d305f10034c18dc00d309e30034c0e1400d300fd0034c27a400d3044d0034c29bc00d30a090034c082400d305c70034c19a400d300b90034c0e1c00d303ad0034c0b3400d306610034c16ec00d303650034c280400d3038d0034c012c00d306470034c241400d3060b0034c0eac00d304e50034c25a400d309450034c0a0c00d3006900b2c19c408c5004b815d8012e04da004b81d48012e0c76004b841f8012e0782004b83388012e0a86004b80258253a01fb0a01007ec0a8c01fb02a5007ec197c01fb05bb007ec0e4401fb0365007ec282401fb08cd007ec13b401fb04e5007ec112401fb04f7007ec182c01fb04fb007ec0a1c01fb03a7007ec040c01fb000d007ec02d401fb0471007ec048408fd002d8549800b60a5a002d8504800b60412002d81e7800b60a36002d8011800b60732002d839e800b6004a002d8150800b6009e002d81ca800b610ca002d8132800b600da002d82e3800b60cd2002d805c800b6140e002d8070800b6070e002d81d6800b60716002d8500800b60002002d8464800b600c2002d81cb800b60c22002d83d7800b60742002d82dd800b60746002d8151800b6054a002d8545800b60a96002d832f800b60cc2002d81c8800b6020a002d8136800b60bce002d82a0800b60a7a002d81c6800b60712002d80d3800b6005a00fd8226803f613fe00fd8463803f6114600fd83bb803f60a2600fd8035803f6010e00fd8089803f612de00fd835c803f6084a00fd8482803f60c5a03a88016c0d94005b02d90016c2334005b04ed0016c02b4005b04e50016c1124005b04f70016c2764005b02870016c00b401fb00b502b140386152600e1829680386141200e1810480386079e00e1828d80386004600e181cc803860e7a00e1801280386054200e1802780386072a00e184328038604ca00e18036803860b8e00e1833480386017200e1830880386074200e181c880386000200e184648038600c200e181cb8038606ca00e18545803860a9600e18503803860bf600e18070803f604ee00fd804b803f6012a00fd8537803f609fe00fd8466803f609da00fd8482803f609ca00fd8224803f609ee00fd84fd803f609f600fd8143803f6005a06bc8070c14b401c303cf0070c146c01c300230070c0e6401c3004f0070c0e5401c308c90070c17f401c305fb0070c1e5401c30a930070c282401c302090070c1cf401c300250070c0a8401c308650070c099401c3006d0070c171c01c306690070c02e401c30a010070c000401c300610070c0e5c01c306110070c1ebc01c303a10070c16ec01c303a30070c0a8c01c302a50070c2a2c01c3054b0070c197c01c306610070c0e4401c301050070c0b6401c305410070c281c01c301310070c01ac01c301130070c29e401c308630070c109401c3028f0070c038401fb00fd00b2c113402cb09ff00b2c231c02cb04ff00b2c241413f500fd8466803f6015a00fd8282803f6065a09fa8070c232401c305fd0070c17ec01c302090070c13d401c301390070c02b4089900b981b2802e6141200b98194802e6115600b98397802e6041e00b98305802e60d1a00b980f7802e60e4e00b98119802e60b6200b98218802e606ba02068036c0f3c00db051b0036c2a4c00db052d0036c000400db08c90036c018400db03970036c282400db073d0036c082400db02d90036c280400db0a030036c281400db038b0036c0e1c00db07950036c17ec00db05fd0036c21fc00db00630036c059400db03a10036c01b4017304f5005cc02b4017308c704fe402b6056600ad81b2802b6119a00ad8276802b6089200ad827b802b6050e00ad8016802b608be00ad80238190200db0a930036c14b400db00010036c282400db02090036c1cf400db0a050036c0e2c00db03870036c1e5400db08c90036c17f400db01650036c0acc00db0a010036c09b400db08ab0036c245400db02830036c082c00db09fd0036c13c400db002b0036c006400db036f0036c1bd400db00870036c0b4400db03d10036c13e400db026b0036c14c400db01c50036c0f1c00db072d05194018e140a006381c58018e070e006382fd8018e0f9e006380498018e122a09fc8030c282400c3073d0030c280400c300cd0030c1cd400c30a050030c261400c309870030c0e2c00c304f50030c27f400c303870030c17ec00c308c702fe4013e004a004f81508013e079e004f828d8013e0046004f81cc8013e0002004f82968013e1526004f85048013e1402004f81528013e054e004f85458013e0a96004f82f38013e0a82004f829e8013e02e2004f81cb8013e009e006181a78018606a200618145801860b8a006185108018601c2006183f58018610aa006182a980186140a0061803580186007e006181c58018609ea006183aa80186070e0061827980186149e07868027c0f3c009f051b0027c0094009f0a8b0027c152c009f01710027c0e5c009f01010027c0a84009f052d0027c2a4c009f0a090027c1cf4009f00230027c0e64009f00010027c0b64009f02610027c2804009f02a50027c0a8c009f05410027c281c009f038d0027c0e24009f07350027c1d7c009f02770027c0184009f05bb0027c171c009f06110027c1984009f065f0027c0ee4009f07e90027c0e84009f02650027c06d4009f00ad0027c0e1c009f038b0027c02e4009f0a150027c18dc009f09e30027c01b4009f03ad0027c0b34009f004f0031c27fc00c702bb0031c022400c7003d0031c018c01fb0079007ec044401fb0583007ec0a3c01fb04a7007ec16b401fb04fd007ec003401fb020f007ec1b0401fb0709007ec0a5c09cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6050001c170c00070a050001c0e2c000703870001c17ec000705410001c2a2c0007054b0001c2804000702a30001c0a94000701db0001c280c000701d90001c1ec4000703b90001c203c000701dd0001c1f3400070a250001c0a04000700010001c0b64000702a10001c0944000708710001c0e540007016b0001c0454000701170001c0404000709430001c132c000702770001c28c4000700c50001c297c000701090001c27f400070a0d0001c239c000705a70001c256c000708ad0001c0024000702670001c0f04000700030210400b61412002d8152800b6049e03d68012c0f3c004b051b0012c008c004b03990012c2a4c004b0a090012c14b4004b02090012c0004004b02610012c2804004b02a50012c1cf4004b00250016c0a84005b002d001fc06b4007f0191001fc2214007f0929001fc1894007f04c5001fc1d5c007f020b001fc1f9c007f062f001fc100c007f06e5001fc0c44095d002d8012800b60542002d8296800b61526002d8504800b60e7a002d81e7800b60a36002d8011800b60732002d8104800b60002002d8500800b6054a002d8151800b61406002d8027800b6072a002d8432800b61192002d8132800b6005a003f82e2800fe1442003f837d800fe03be003f846e800fe007e00698502801a6072e00698466801a6122a006981c5801a60f9e006981bc801a6070e00698098801a6065a006983ca801a60bf6006982fe801a614f204f88016c0f3c005b051b0016c008c005b) (ReplayFast.packedGroup 1 0x1c0f3c0007051b0001c2a4c0007052d0001c2824000702090001c008c000703990001c00940007002d0001c0e5c0007))))
def a10 : List (Nat × Nat) := [(1,0x1ac42020c0048818006002d), (18,0x1ac41a80c0048818006002d), (22,0x38a0ff07c83841aa0d0), (37,0x17e8ba257e2aa02d815003e01d80dc06002d0100074032004), (48,0xe284001fe0fd07c83901c20d4060027813001d), (49,0xcbc0fd07c83841bc0d006002780fe03f), (54,0x6b132f04001fa0f9072035018009e048818005a020), (86,0x36d84001fa0f907083781a00bb02f00f8078037010007c03a019), (92,0x197c38a10007e83e41c80e106f034016e08e), (126,0x3ab1c0cdb665f2fd174438a10007e83e41c80e106f034017607103700c005a01d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a30027c2a2c009f054b0027c179c009f0a070027c0e34009f03890027c01a4009f008b0027c1714009f05c70027c1844009f065f0027c1e64009f00e10027c0314009f03970027c05cc009f099b0027c1ebc009f004f0096c0434025b01230096c270c025b0a1504cf40316140e00c581c680316071200c58549803160a5a00c580008031604c200c580018031600d200c58045803160b8a00c582e38031601c200c581e7803160b7600c581d1803160a8200c58545803160a9600c5850080316077200c5815180316054a00c5832f80316072200c5828d80316073200c58062804b61386012d850a804b6146e012d8086804b61316012d807d804b607ee07e08062c281c018b038d0062c0e24018b0a930062c14b4018b00010062c0984018b00030062c01a4018b008b0062c1714018b05c70062c0384018b0a090062c0a94018b07990062c0f3c018b05bb0062c0e8c018b05410062c2a2c018b054b0062c2804018b03b90062c0a8c018b065f0062c0e44018b051b0062c0e64018b073d0062c0b64018b00c50096c0e1c025b012d00b2c03ec02cb07e100b2c2b0402cb03f700b2c240402cb0a3d00b2c044402cb011700b2c13ec02cb028700b2c040c02cb000d00b2c1c9402cb02c7026c404b60a82012d8545804b60a96012d81e7804b61526012d8500804b60b76012d81dc804b60cc2012d8308804b60b8e012d82e2804b60722012d8296804b61412012d839e804b60006012d8000804b6054a012d8151804b6140e012d81c6804b60712012d829f804b60be6012d828d804b60a7a012d81bb804b60226012d808b804b6027e012d80ac804b6004a012d81ca804b610ba012d813b804b60026012d801a804b6075a012d8480804b60dba012d827d804b60dce012d80078247a01c30a090070c1cf401c302650070c28b40c6500c5830880316140200c582d980316054600c58152803160cbe00c582e280316079e00c5828d80316073200c58504803160f2a00c582ff80316007e00c5802480316021a00c5853e80316131600c5813b803160d6e07e08045c01a4011703cf0045c146c011703990045c14b401170a930045c28240117073d0045c000c011700010045c098401170a010045c0a94011702a70045c2a2c0117054b0045c150401170a030045c281401170a1f0045c008c0117038b0045c1c0c0117000b0045c1f84011701730045c0e1c011703970045c1e54011705fb0045c003c011700490045c119c011700430045c0434011700c50045c0d3c011703510045c0dc4011703730045c1bec011708bd0045c154c011705b30045c27f401170a870045c1c44011708890045c022c01c304f30070c274c01c3022b045240316000600c5850f80316152600c5850080316140a00c581c580316070e00c582fd80316001e00c5800080316001600c5850180316151600c5838180316009200c5823380316008600c5801380316007600c583ca80316079e00c5828d803160a9600c580118031602e600c581cb803160a5a00c58504803160e7a00c5816c8031604c200c5815280316054600c581368031610ba00c585568031604ee00c5807f8031610fa00c5827a803160f3200c581678031610a200c5845c80316147a00c5830480316050e00c5815a8136200d303cf0034c146c00d303990034c14b400d30a930034c282400d3073d0034c000c00d300010034c098400d30a010034c0a9400d302a30034c2a2c00d3054b0034c281c00d3038d0034c0e2400d302a10034c008c00d305c50034c16ec00d305c70034c184400d306610034c0ddc00d307990034c043400d301170034c04fc00d301590034c009400d303950034c093400d3021f0034c0e5c00d3004f0034c270c00d30a150034c0d3400d302650034c18cc00d3040d0034c143c00d309310034c03d409f9004f81e78013e0a36004f81cc8013e1526004f83088013e1516004f82a58013e0546004f81528013e1402004f82e28013e0b76004f81bb8013e02d6004f81cb8013e12ba004f813b8013e022e004f80868013e0b8e004f81c88013e05b2004f85048013e04da004f85038013e12b2004f80498013e012a004f801f8013e070e004f81c58013e075a004f81d58013e13fe004f83338013e0e5a004f83b08013e0632004f821b8013e064a004f85218013e066a004f827d8013e001a07d8801fc1e54007f05ff001fc0124146d0025816c8009606020025808080096156e002582ea80096077600258247800960b5a0025806c800960a2a002583908009610f60025815f80096025a002584118151a00470a930011c2804004702a30011c2a2c0047054b0011c280c00470a050011c287c0047038b0011c1c0c0047000b0011c0e1c0047098b0011c1e54004705fb0011c04340047004902904000e0002000381308000e0a5a000385498000e1412000385008000e054a000381518000e079e0003828d8000e1406000381048000e0046000381cc8000e004a000381408000e144a000383e68000e0b86000383028000e03b2000380ed8000e140a000384078000e0716000381c38000e0bf6000380168000e0006003f843a800fe0bfa003f840e800fe007e004f847e8013e1462004f827c8013e14f20130801fc0004007f0a93001fc0094007f05c3001fc2814007f038b001fc0e1c007f0a01001fc14b4007f02a5001fc2824007f0003001fc21d4007f05fd001fc0acc007f0261001fc1814007f081d001fc0f3c007f051b001fc0824007f0023001fc0e64007f002d001fc0e5c007f0281001fc17ec007f05b3001fc1504007f0a8b001fc152c007f02a3001fc076c007f0a03001fc0764007f07b1001fc0ee4007f080f001fc1f34007f0669001fc0cec007f01dd001fc2894007f02d9001fc0ca4007f03f5001fc16bc007f0525001fc1c8c007f0227001fc09a4007f0297001fc1674007f0109001fc04c4007f006b001fc058c007f01b1001fc218c007f0495001fc05c4007f0a0d001fc0a6c007f0395001fc0714007f01b7001fc0f2407f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9984ca802660222009980b580266021a0099808b80266027e009980ac802660a4200998132802660bd60099803480266072a0099812680266043e009981cb802660a1e009980458026612ba0099813b80266116e0099827a802660bc20099804680266121a09fc8045c2824011702a50045c0a8c01170a030045c0ad4011702e10045c0b8c0117009d0045c0264011706b50045c1234011708af0045c27740117025f0045c19b40c5d00698005801a605b200698180801a60202006981dd801a60b160069820a801a601b20069815f801a60ba2006983cb81c82009f03cf0027c146c009f03990027c14b4009f0a930027c2824009f073d0027c000c009f00010027c0984009f0a010027c0a94009f) (ReplayFast.packedGroup 2 0x998502802660716009981c3802660f2a009980008026600060099850f80266001600998501802661526009985008026615160099838180266009e009981e7802660a36009981cc802660a5a00998504802660e7a0099816c8026604c200998151802660a9600998150802661316))))
def a11 : List (Nat × Nat) := [(1,0xd620c0048818006002d), (17,0xd6265e060027812008003c80c005a01d), (18,0x358997c2f8178096031410007d03c81c40c805402280c005a01d), (31,0x6b132f974038a11004800c003e01d), (39,0x35883e01a80c004f018006002d), (52,0x35885f02f012c04001f40f207101800b403a011), (69,0x7142f011c06f03201800a004f82000fe07902a80f003a00c), (76,0x6b132f04041f00d4060018006002d), (112,0x174838a10007203841a809e04e0240108021)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d008cc04640313009d00c4c0624070d00c58545803160a9600c58549803160a5a00c5800080316009e00c5804580316025a00c580b28031604ca00c582e3803160b8a00c5854080316141200c58336803160a8200c581e780316140200c582dd80316077200c58330803160c2200c5828d80316073200c5839e80316000600c5816c80316054a00c5815180316140e00c581c680316071200c5829f803160be600c5829e8031606ee00c5808880316021e00c580b580316021a00c5808b80316023200c5809f8031602b200c5804e80316004a00c581c380316072a00c580c480316072e00c584ae80316018a0191813b806460dce01918509806460016019181598064605aa0191847c8064608ba0191812f8064605de0191820d806460b6e0191812e8118a0313038d00c4c0e240313053f00c4c17cc031305e700c4c14f40313085d00c4c075c031301d500c4c09dc031303ab00c4c0eb403130781034d405961412016582e3805960cda016582e280596054a016583cc80596079e0165828d8059607320165839e80596089601658205805960f0a0165813b80596026a016583f0805960ede0165810b8182a026b0a09009ac1714026b02a5009ac171c026b0799009ac1844026b05bb009ac1cf4026b0a01009ac0a8c026b03cf009ac146c026b0377009ac05ac026b0117009ac04fc026b0159009ac2574026b0025009ac0e5c026b0395009ac1a3c026b076f0305404b6009e012d8549804b61412012d8045804b60b8e012d8336804b60c22012d82dd804b60b8a012d81e7804b60a36012d81cc804b60a5a012d839e804b60006012d8000804b605b2012d8130804b61402012d8152804b60546012d8503804b6071a012d81c4804b60a7e012d82f9804b61516012d82a5804b60a7a012d8150804b606ee012d8088804b6021e012d80b5804b6022e012d809f804b602b2012d8012804b6072a012d8126804b6072e012d84ae804b604ee012d804c804b6024e012d8062804b60dce012d8509804b60016012d8159804b605aa012d847c804b608ba012d812f804b605de012d820d804b60b6e012d812e8118a024f01ab03b440316152600c58545803160a9600c5815180316054a00c58500803160b8a00c582dd8031606ee00c5808680316146e00c5804e80316070e00c581c5803160c2200c580b58031612ba00c5813b803160f5e00c581e7803160a3600c580ac80316022e00c5809f80316004a00c581ca80316021e00c5808880316074200c582a080316077200c5816c8031604c200c5850380316071a00c581c480316137a00c5837b80316029e00c584df80316010600c584ff80316018a012781d68049e0256012782488049e09320127828a8049e0b6e057a8062c0c9401650083816a8020e1402008383088020e0f5e008381518020e054a008382e28020e0b76008381bb8020e02d6008380878020e0222008382a08020e079e008381dc8020e0cc200838041803160a9a00c5824880316078200c5809380316025200c582dc803160a8e00c5831580316026a0a948059c0f9c016703db0059c0c640167064d0059c1ca4016704f70059c065c016704990059c1e84016702970248402760f2a009d851b817fa01330a09004cc19b401330265004cc1dec0133075b004cc1dc4013309a1004cc0e1c013305eb02ff4022e009e008b81e78022e0a36008b81cc8022e0a5a008b85498022e1412008b839e8022e0006008b80008022e05b2008b81308022e1402008b81518022e1516008b82a58022e0bce008b85018022e140a008b850f8022e0716008b83818022e0016008b81c38022e0f2a008b804c8022e013a008b81cb8022e02e6008b84cd8022e132a008b80888022e02d6008b80868022e027e008b82908022e04ca008b82f58022e0fc6008b8045802ce12ba00b3813b802ce116e00b3827a802ce0bc200b38046802ce121a09fc804ec0264013b0a05004ec0e2c013b0387004ec1e54013b0001004ec000c013b0a1f004ec002c013b0a03004ec2a4c013b0a01004ec2a2c013b0703004ec013c013b03cf004ec146c013b0399004ec14b4013b0a09004ec0a94013b02a3004ec0a9c013b054b004ec1504013b009d0059c14840167005f0059c019c016700b30062c0434018b098b0062c03ec018b07e10062c0f94018b00c50096c0d3c025b03510096c0a2c025b03710096c0dcc025b0a210096c077c025b05530096c151c025b05230096c1c44025b09bb0096c245c025b09d90096c06ac025b07690096c227c025b0a89027940316140a00c581c580316070e00c5800180316143e00c580008031605b200c5829680316152600c5850480316140200c5813680316151600c582a5803160bce00c582a0803160a7a00c581e7803160e6a00c584238031610ba00c584888031613fa00c5813b8031603ae00c5827a8031609e600c5829880316076e00c583008031615220786804ec0264013b0a05004ec0e2c013b0387004ec1e54013b0a03004ec2a4c013b0a01004ec2a2c013b0003004ec287c013b0703004ec013c013b03cf004ec146c013b0399004ec14b4013b0a09004ec1cf4013b0001004ec0984013b02a5004ec0a8c013b026d004ec152c013b0265004ec17ac013b07e3004ec20bc013b080f004ec148c013b009d0062c03ec018b07e10062c0314025b01df0096c22f4025b089f0096c1c54025b09fd0096c10d4025b04f30096c1f94025b04f50096c243c025b02cf036b40316140a00c5850480316054a00c58545803160e6a00c5854080316108e00c5842e80316122200c5818780316061200c584fe8031603ae00c5827a80316086a00c58279803160fca00c58167803160bda06d6804ec1cf4013b082f004ec002c013b03cf004ec146c013b0399004ec09b4013b054b004ec262c013b010d004ec045c013b013f004ec0564013b047d004ec01a4013b0257004ec0e54013b08d3004ec1ca4013b0731004ec08fc013b044b004ec0fe4013b0203004ec0d5c013b065b004ec0d4c07f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f50062c0184018b075f0062c1d94018b02770062c21f40669008b82fd8022e001e008b80058022e0092008b82338022e00be008b80218022e0076008b83ca8022e05b2008b80808022e0b16008b82ab8022e057e008b81638022e1162008b826c8022e08c2008b83f58022e01b6008b82818022e0ebe008b82d98022e04ee05188027c000c009f00010027c14b4009f0a930027c2824009f0a010027c0a94009f02a30027c0f3c009f051b0027c2a2c009f054b0027c1504009f0a070027c0e64009f004f0045c022c018b03910062c1714018b05bb0062c1984018b065f0062c0e8c018b03b90062c04b4018b01650062c0994018b00c5007dc03ec023307e1008cc05cc02330397008cc0fdc0233) (ReplayFast.packedGroup 2 0x18b00030062c287c018b0a930062c2804018b0a050062c0e2c018b03870062c17ec018b000f0062c0004018b000b0062c280c018b0a8b0062c1c0c018b00490062c119c018b00430062c14b4018b004f0062c2aa4018b02610062c2824018b02a50062c0a8c018b03cf0062c146c018b054b0062c022c018b03950062c2374018b))))
def a12 : List (Nat × Nat) := [(39,0x1ac41f00d4060018006002d), (65,0x358997caa81c504001fc0f207101f80ec06002d0100074032014), (69,0x1ac4ba010007f83e41c20d4067831413c07d038814009e04501800b403a011), (76,0x1c50bf03781a80c005f027c13809004202000fe021), (78,0x6b132f974038a11004800c004001d), (89,0x6db0e285f82380fd06a02f81760b805b827c12008003f81b80bc03c0100074028010), (98,0x6b132f03fc1a80c004f018006002d), (147,0x3841a80cf05f027c132084), (154,0xd6265f0e284001c20d405002000f207101f00c005a01d), (178,0x6b132f87142000f8070835014009f03880c005a01d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54b0029c040400a70a930029c012400a705c70029c0a9400a70a090029c013c00a705c50029c14b400a7006b0029c1fa400a702650029c003c00a70a010029c24a400a705410029c0f3c00a705bb0029c0ee400a702a30029c197c00a706610029c184400a700030029c000400a7075f0029c211c00a702770029c075c00a701d50029c014c00cf000b0033c004400cf003b0033c009c00cf005f0033c019c00fb010d003ec162c00fb0583003ec0afc00fb02c7003ec161400fb05ad003ec129c00fb00ef003ec27bc00fb089d04d940046140200118151800460a42001182338004600220a1a8029c150400a70a8b0029c152c00a703cf0029c2a4c00a70a010029c0ee400a70a070029c0e3400a703890029c14fc00a705f30029c179c00a7053d0029c289c00a709bd0029c271c00a709c50029c0f8c00a702bb0029c1e0400a70053003ec24bc00fb0945003ec147400fb08b3003ec0b3400fb06bb003ec01f4012f03c3003b401ae1526006b8024801ae0c22006b81d0801ae0cc2006b82e3801ae0b76006b82e2801ae001e006b8027801ae0a5a006b8504801ae0e7a006b8001801ae0002006b816c801ae04c2006b8500801ae054a006b8151801ae079e006b828d801ae1516006b82a5801ae140e006b81c6801ae0712006b8150801ae04a2006b8127801ae1552006b81bb801ae072a006b81cb801ae144e006b8088801ae021e006b80b5801ae022e006b80ac801ae0202006b84a5801ae04ee006b804c801ae024e006b84de801ae0dee006b82c0801ae0b5a006b84e0801ae0316006b806c801ae0a2a006b82bb801ae0782006b8004801ae108a04148024c003c0093004f0024c000c009300010024c0b64009302610024c14b400930a930024c282400930a010024c0a94009302a30024c0f3c0093051b0024c2a2c0093054b0024c15040093053d0024c280c00930a050024c287c0093038b0024c1c0c00930aa90024c002c009303870024c24a4009307950024c17ac00930a450024c17f40093003b0024c009c0093005f0024c0acc009308f90024c1174009302870024c0b8c009302ef0024c0e84009305150024c13dc0093001d0024c0a4c009301030024c0404009303d90024c0e540093028d0024c0d94009303f90024c114c009302410024c27f4009307270024c1a94009303710024c0dcc00930a210024c0f040093057704dd400760bfa001d8130800760bd6001d80058007605b2001d82c580076082a001d815f80076108a001d840280076003a06968007c013c001f052d0007c2a4c001f0a090007c1cf4001f00030007c0004001f02610007c2804001f02a50007c0a8c001f03cf0007c146c001f0a8b0007c152c001f05410007c281c001f038d0007c0e24001f000f0024c0e44009305c50024c16ec009305c70024c18440093065f0024c0ee4009307990024c0e84009300490035c025c00d707e90035c101c00d701990035c0cbc00d705110035c0a1c00d7006b005ac0e5c016b00c5005ac0e54016b0765005ac1414016b0213005ac13ec016b028f005ac13dc016b0103005ac0034016b00b50078c11c401e30121023f40316151600c582a58031602e200c48035c2a4c00d70a090035c003c00d705c50035c0a9400d7052d0035c171c00d707990035c000c00d7004f0035c281c00d7038d0035c0e2400d70a8b0035c152c00d700010035c012400d700970035c1cf400d702610035c1fa400d704070035c144400d702870035c0cbc00d701990035c150400d703cf0035c280400d705bb0035c0ee400d702a30035c197c00d706610035c184400d702d90035c146c00d700cd0035c1d7c00d703950035c040400d7006b0078c002c01e3008b0078c036c01e305830078c044401e301170078c117401e302c702c54036e065e00db82dd8036e0b8a00db85048036e051e00db82168036e045a00db81178036e046200db82ce8036e0e9e00db80788036e0c1600db81d48036e030600db83488252200d702770035c150400d70a8b0035c152c00d703cf0035c2a4c00d70a010035c0ee400d702d90035c282400d7026d0035c179c00d7053d0035c281c00d705ff0035c289c00d709c30035c0e1c00d707770035c16cc00d700130035c15a400d703e30035c011c00d7006b006dc01ec01b70087006dc044c01b7096f006dc160c01b70755006dc0a3c01b709c7006dc10b401b7002b006dc177c01b702bb006dc0a5c01b70081006dc0b0401b704e7029940316151600c582a580316020200c5814380316152600c58308803160b7600c582e280316000600c580008031605b200c5829680316140200c5815280316054600c581bb80316022200c5808b8031602b200c581dd80316085600c5816580316059200c5824c803160b0200c582c5803160a0200c583a782702012f0a93004bc1984012f0611004bc171c012f05bb004bc1714012f0a09004bc2804012f02a5004bc0a8c012f026d004bc0f3c012f051b004bc2a2c012f054b004bc281c012f02a1004bc0944012f024f004bc2aa4012f0377004bc0e54012f0397004bc17fc012f0a27004bc270c012f0113004bc05ac012f094b004bc144c012f04cb004bc0e1c012f0277004bc025c018b03e30062c271c018b03ab0062c1be4018b095b0062c0704086d00498504801260b8a00498152801260b8e004983cc801260a82004981e7801261402004982dd801260772004981c88012605320049839e8012604c200498151801260a36004981328012601c20049843280126098a0049815080126049e004980808012606ee004981cb8012602b200c68007c013c001f00030007c0004001f052d0007c2a4c001f0a010007c0f3c001f051b0007c2a2c001f0a030007c2814001f0a1f0007c0e2c001f07030007c2aa4001f000b0007c0e1c001f07950007c17ec001f000f0024c0124018b04670062c010c018b00c5006dc0e5c01b705f7006dc183c01b708ef006dc27f401b708cd006dc13b401b70729006dc1fec01b707bf006dc28bc09e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5c50033c1fa400cf073d0033c1d7c00cf08f50033c068c00cf060b0033c1db400cf023f02ee4014e1526005380248014e0b8e005381528014e1412005380278014e0b8a005382968014e00d6005383f48014e04ca005380078014e1402005384948014e0f32005381518014e1516005382a58014e0cbe005383308014e0c220053839e8014e0006005380008014e05b2005381308014e079e0053828d8014e140e005381c68014e0712005381ca8014e0202005380298019e072e006782fb8019e0d8e006780628019e144e006784de8019e0dee006780888019e021e0067808b8019e0892006782c08019e0416006782d68019e09e2006782bb8019e0782006780048019e108a04148029c2a2c00a7) (ReplayFast.packedGroup 2 0x7d8046801f6059a007d82a0801f6079e007d8500801f60b76007d81dc801f60c22007d82e2801f61412007d8151801f6074e007d8305801f609fa007d83b6801f6094e007d8077801f6050a007d80af801f60a8e007d828a801f6029205368033c171c00cf02a50033c282400cf))))
def a13 : List (Nat × Nat) := [(7,0x1ac41a80c004f018006002d), (8,0x1c5088030015c050018008002200c), (14,0x5d02aa04b023811804c01b00ae0300168074024011), (36,0x1ac4cbc0d4060018006002d), (41,0x1ac41f80d4060018006002d), (51,0x65f0e284001fe0fd07c83841a809f), (53,0x1ac42020d4060018006002d), (62,0xd6265f2fd174438a0fd07c83841bc0d003f81c40d203b01b8080032014), (109,0x756381997cbf45d10e284001fe0f907083741b00d004f02640e2069)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5530007c13d4001f05fd0007c0b3c001f02b30007c294c001f05e90007c26ec001f06a70007c1b440775000b85048002e0412000b81528002e0326000b82d18002e140a000b81c58002e070e000b85008002e10b2000b84398002e1206000b80da8002e13fa000b827a8002e118e05fc8002c0994000b08110002c241c1039000380008000e05b2000382968000e1526000385048000e1402000381528000e0546000381368000e079e0003828d8000e1516000382a58000e0a82000385018000e0006000580028002e0502000b85128002e0b86000b80ee8002e03b2000b80ed8002e067a000b819d8002e140a000b850f8002e11c2000b84078002e0f62000b81c58002e0016000f82918003e0772000f81c38003e001e002385548008e0bb6002381328008e12da002380218008e02ba0023802f8008e021a002380118009e072a002784268009e063a002781988009e07ea002782d78009e0a4a002784fe8009e051e002781138009e0e460027814b8009e08e2002782ce8009e0526002780818009e07f2002784568009e05360027811e8009e06c6002780538009e072e002782668009e0f5e002784778009e092a002781338009e0bf60027813b8009e0122002783a882742004702a30011c0a94004701db0011c0764004701010011c160c004705a70011c0a3c00470a0b0011c0cb407e9000f85498003e000a000f82e18003e140a000f81c58003e070e000f81e78003e0546000f81528003e03ba000f80ed8003e1406000f80ec8003e0f62000f81d18003e0a82000f85458003e0a96000f85008003e0772000f85128003e101e000f80018003e143e000f82918003e0002000f80058003e11c2000f819d8003e067a000f82968003e1412000f81368003e0a36000f82f38003e0732000f80038003e001e002382ed8008e109a002381328008e0662002384b68008e13fa0023802f8008e021a0023844a8008e1336002384058008e073e002381cb8008e05260023811e80fe2001f0a030007c2a2c001f054b0007c2a4c001f00010007c0014001f00030007c170c001f0a1f0007c001c001f03cf0007c146c001f03990007c2814001f038b0007c0e1c001f05410007c2804001f02a30007c0a94001f01db0007c0764001f07b10007c0ee4001f0a250007c203c001f05230007c002c001f08e10007c0774001f03390007c1f34001f02810007c0984001f052d0007c2824001f026d0007c0a84001f08710007c0934001f00230007c05ac001f010d0007c0e5c001f02210007c1484001f047d0007c1ebc001f02650007c17ac001f02570007c141c001f08270007c1a24001f02030007c13d4001f032b0007c1f94001f06870007c10dc001f027703624001e079e0007828d8001e0732000782a08001e1402000781518001e054a000780ed8001e03b2000783d88001e0772000783f08001e072a0007842b8001e022e0007809f8001e02b200688002c0004000b052d0002c2a4c000b0a090002c2804000b02a50002c0a8c000b03cf0002c146c000b0a8b0002c152c000b004f0002c003c000b00490002c1714000b05c70002c1844000b065f0002c01ac000b09290002c1fa4000b02650002c014c000b03650002c019c000b03970002c1ebc000b008d0002c002c000b00270002c0434000b01230002c267c000b045b0002c284c000b00050003c001c00770a1d001dc191c09f9002780008009e011a002780058009e1526002782968009e001e002785048009e0092002782e38009e0cda002780278009e0e7a002780358009e0b8a002781528009e0f32002780298009e0172002783f48009e04ca002785008009e1252002782a08009e1516002782a58009e079e002782dd8009e0772002781d18009e05460027832f8009e0cc2002783088009e07220027816c8009e06ee002782128009e020e0027803e8009e146e002782918009e004e003b801d8025e00be0097813b8025e0b160097820a8025e058e009782b28025e08ba0097812f8025e05de009781578025e08a2009782808025e07820097812a812ba00fb03cf003ec146c00fb0a93003ec14b400fb004f003ec003c00fb0049003ec01ac00fb0053003ec019c00fb0397003ec282400fb05c7003ec19b400fb073d003ec171400fb02a5003ec1e6400fb00b9003ec1fa400fb0265003ec280400fb0929003ec184400fb03a1003ec150400fb0a8b003ec152c00fb05bb003ec0ee400fb0001003ec281c00fb038d003ec1e5400fb0a13003ec0e1c00fb00fd003ec0acc00fb038b003ec0eb400fb007d04ff4009e0002002780468009e0016002781e78009e0a36002785498009e0a5a002780278009e001e002780248009e00d6002780298009e00ce002781cb8009e1412002782e38009e0cda0027839e8009e0b8a002781528009e0f320027805c8009e0fd2002781328009e1402002784948009e0c22002781d08009e0a82002785458009e0a96002782dd8009e0772002783308009e05b20027851b8009e0076002780138025e02ba0097802f8025e0b160097820a8025e057e009781638025e08ba009782308025e050e0097812f8025e05de009781578025e08920097828a8025e09ee009781e08025e073a009781418025e03ee009782dc8025e0852009784fb8025e053605368046c0f3c011b051b0046c2a4c011b052d0046c013c011b000f0046c0124011b006b0046c014c011b00670046c0e5c011b0a090046c171c011b066d0046c1cf4011b05c50046c0a94011b07990046c02e4011b07e90046c0994011b0a010046c24a4011b06110046c0e84011b05410046c2a2c011b054b0046c16ec011b03b90046c0e8c011b02a30046c197c011b06610046c0e44011b00030046c0004011b02610046c281c011b038d0046c0e24011b05ff0046c289c011b09bd0046c1bdc011b03e30046c03f4011b02cd0046c271c011b008d004bc0aec012f007d004bc1094012f0111004bc043c012f011b004bc0474012f054d004bc12a4012f03c1004bc1de40b71) (ReplayFast.packedGroup 4 0x16079e0005828d80016072a00058545800160a96000583f0800160732000580018001600ba000580388001600de000580398001604e2000580008001605b200058130800160a5a000585498001614120005850080016054a0005815180016140a0005850f80016071600058279800160412000581c38001609f2000580c9800160b46000580028003e072e000f82218003e020a000f80118003e04ca000f80da8003e035a000f80078009e0bfa002780188009e0272002780848009e05aa002783d78009e133a0027852c8009e02be002780b18009e039600278428813d200470a090011c08240047073d0011c0a94004708690011c112c0047040b0011c236c004708110011c0dc40047041d0011c0cdc08450005854980016141200058296800161516000582a58001600060005803980016143e000581048001604e2000581528001600de000585028001609e6000580c9800160b46000580388001607160005827c80016070e000580008001604c2000580028008e001e0023809c8008e0016002380eb817ea001f0a8b0007c152c001f00030007c01c4001f0a050007c0e2c001f04f90007c0e1c001f006f0007c13cc001f00730007c287c001f03010007c0174001f02710007c0004001f02d90007c2a4c001f0a010007c0a94001f02a30007c0f3c001f02a70007c1504001f0a030007c0e3c001f034f0007c0d44001f03710007c0dcc001f08130007c21dc001f))
def a14 : List (Nat × Nat) := [(1,0x6b1060018006002d), (2,0x35899781f80f806a03000c002d), (3,0x1ac4cba1c507e03e01aa07101800b403a011), (5,0x65e0e283fc1c80e106a03001600af054824403e01d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b0006c152c001b00030006c01c4001b006f0006c01cc001b02710006c0004001b02d90006c0984001b052d0006c2a4c001b0a090006c2804001b02a50006c09b4001b053f0006c280c001b0a050006c287c001b038b0006c13cc001b02090006c0e1c001b04f90006c064c001b05f50006c003400470023001dc26ac007703cd001dc0b5400770053001dc0d5c00770371001dc0dcc007706fb001dc0d6400770813001dc0e840077003b0035c13d400d701ad0035c1c0400d705fb0035c16cc00d7005f0035c22f400d704ed0035c115400d703970035c13dc00d7029b0035c05cc00d7012b0035c1f3c00d707a701d94017e118e09fc8029c14fc00a70a050029c0e2c00a703870029c17d400a703cd0029c0b5400a70a930029c282400a7052d0029c2a2c00a7054b0029c000c00a700730029c287c00a702090029c09c400a702a50029c01bc00a704f30029c064c00a705a30029c01c400a704f90029c000400a70a010029c0f3c00a7051b0029c280c00a701390029c216400a700550029c06b400a705fb0029c002c00a703970029c21fc00a701050029c05cc00a700490029c013c00a707ad0029c11ec00a704f50029c04a400a701cb0029c145400a706cb04fe4013e140a004f81c58013e070e004f82fd8013e1526004f85008013e0546004f80b08013e02be004f80b18013e10a2004f80988013e09ea004f84d38013e039609fc8024c17ec009302b30024c1e5400930a010024c0a94009302a30024c0b84009302e30024c028400930659001b4008e04da002385498008e054a002385048008e0a5a002380008008e04c2002380018008e04e2002380028008e1516002382a58008e00e60023850f8008e00de002385028008e09e6002381c58008e070e002380388008e09f2002380068008e0412002380c98008e0b46002383ca8008e079e0023828d8008e07320023816c8008e1402002385018008e0542002381268008e072e002380828008e0046004981458012606e2004981b98012614420049837d8012610260049843b801260f5e0049827a80126059e0049801d80126035a004982fd801260f9e004982898012602c60650801dc14fc007705f5001dc0f34007702b3001dc0824007705a3001dc1cf4007703cf001dc146c00770399001dc098400770507001dc19dc00770411001dc19fc00770423001dc096c007703ff001dc095c00770345001dc1404007704c1001dc119400770403001dc00f4007707a702754008e1526002385008008e1516002382a58008e079e0023828d8008e0a5a002381268008e072e002380828008e043e002381508008e1412002380018008e00e60023850f8008e0412002381388008e054a002380378008e140a002382798008e0326002382d18008e0a7e002381c58008e070e002382fa8008e00e20023827c8008e0e7a0023802e8008e00020023816c8008e04c2002381518008e04da002385018008e10b20023802a8008e036a002380d68008e079a002382fd8008e05660023816a8008e10fe00238011800ee0216003b82de800ee1086003b8023800ee0276003b80b1800ee0fa2003b823d800ee08f2003b8094800ee093205148011c14fc004705f50011c0f34004702d50011c0414004702a10011c064c004705a30011c008c007700f3001dc027c007700a3001dc11bc0077011300984008e020a002381508008e0046003b8237800ee02d6003b809f800ee0fa2095c8011c21640047072d0011c064c004705410011c0f3c0047028f0011c03b4004707970011c1674004702910011c06ec004704170011c0dfc004706ed0011c1a4c0047079b0011c0c5c004701950011c0f2c0047066b0011c09240865000d8104800360326000d82d1800360e7a000d8132800360a0e000d833b800361022000d846d800360b52000d840e8003607fe000d8211800360982000d81a28100a000b052d0002c2a4c000b0a090002c1cf4000b03cf0002c146c000b03990002c2a2c000b054b0002c000c000b005d0002c01c4000b006f0002c01cc000b02710002c0004000b0a010002c0a94000b02a30002c1504000b07e10002c0e54000b00050006c1714001b05bb0006c171c001b065f0006c0ee4001b07990006c00ec001b03970006c110c001b000d0011c0994004700270011c0124004709c50011c1cb40045004982e3801260b8a004985048012600860049852b801261366004984ed8012604ee09048006c0ee4001b065f0006c0c04001b02d90006c112c001b040b0006c0a1c001b02830006c0eec001b01590006c0554001b015b0006c11bc001b05990006c03d4001b05ad0006c0034009300b7023f400ee1526003b8504800ee0b8a003b8152800ee0a5a003b82e3800ee0f32003b82a0800ee1516003b82a5800ee079e003b8500800ee0b76003b81dc800ee0546003b832f800ee0a36003b81ca800ee0e7a003b8001800ee00ba003b8038800ee04e2003b8000800ee0e1e003b8011800ee001e003b8013800ee0086003b84ed800ee0076004980d68216200870a090021c1714008702a50021c171c008707990021c06d40f05003b82a0800ee1516003b82a5800ee079e003b8549800ee1402003b82dd800ee0772003b8151800ee054a003b832f800ee0cc2003b8308800ee0b8e003b82e2800ee00ba003b8038800ee00de003b8138800ee1412003b8136800ee140e003b81c6800ee0712003b84f1800ee0bfa003b8451800ee1366003b84ed800ee0eee003b81c3800ee0366003b8439800ee1092003b8515800ee0226046e8013c0c04004f0a530013c16b4004f00f50013c0ed4004f013f02374008e1526002385008008e0546002381528008e1516002382a58008e0cbe002383088008e0b8e002382dd8008e0b8a002380388008e00de002380398008e04e2002385048008e04da002382a08008e079e002384e28008e137e002383338008e0366002383a08008e04ee01e88007c0994001f02710007c2824001f02a50007c29b4001f08590007c1e0c11d1) (ReplayFast.packedGroup 3 0x599003ec097400fb0297003ec0a440e09006b807a801ae01da006b827e801ae0b3a006b80c08205200a706550029c058c0261003b82a0800ee079e003b81dc800ee0366003b8482800ee08de003b813b800ee02d606548011c150400470a8b0011c152c004703cf0011c2a4c00470a010011c16ec004703b90011c0a8c004702a50011c197c004706110011c171c004705c50011c0174004700710011c01bc004700730011c09c400470a090011c09b4004709c50011c26fc004706670011c1cb4004701b30011c1d040047046f0011c09dc0047016b032a4003e04ca000f81388003e1412000f81528003e1516000f80078008e10b20023839681baa001b00050006c0f3c001b051b0006c0e64001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b9003ec0a8c00fb065f003ec198400fb0611003ec017400fb006f003ec0b6400fb0261003ec281c00fb0859003ec089400fb01ad003ec00ec00fb09b9003ec0eac00fb09b3003ec288c00fb0387003ec0b5400fb0053003ec09dc00fb0095003ec27d400fb006b003ec11bc00fb0111003ec043c00fb013f003ec051c00fb0463003ec107c00fb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5c5003ec171c00fb0a09003ec0a9400fb052d003ec1e6400fb073d003ec0a8400fb0023003ec003c00fb0271003ec010c00fb0541003ec0f3c00fb0a01003ec16ec00fb) (ReplayFast.packedGroup 0 0x3ec09b400fb0a93003ec000400fb0003003ec2a2c00fb054b003ec01c400fb))))))
def a15 : List (Nat × Nat) := [(2,0x1ac41f80f806a03000c002d), (6,0x1ac4cbc0f806a03000c002d), (7,0xe283901a80d006002b012208401880a004201d), (17,0x358997c1bc0d4068030012008003f81e406202d), (19,0xcbe0c504001f40f207103701b00a0045016808003a019), (29,0xd6265f07203781a80d006782c015e0ac054824410808003f81e40e206c03201500a004f), (33,0x197c38a0e106a02c0132091), (36,0xd6265d2e8071413c08402f015407c038016808003a019), (39,0x1ac4cbc17f06002fc15e09e04c02100a803e01c00b404001d), (41,0x6b12e803901a809e04c021010007f03c81900a804f01f008003a004), (47,0x32f030017404f01b807c03a019), (53,0x756381997c1c80d8068033c15209103c81c40d2064), (62,0xd6265f08083501800a903f81e40c002d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8082800361406000d843f80036036a000d82fe800360412000d80c9800360b46000d809c8003604ee000d813680036001e000d802e8003605b2000d81518003602e2000d8006800ee0046003b8051800ee0cae003b80b0800ee02be003b84d3800ee1032003b84fe800ee039604f48011c2a2c0047054b0011c05c400470a010011c041400470a050011c0e2c004703870011c17f4004702b30011c17ec004702770011c1e54004702a30011c04c400470a410011c0544004701630011c06c4004702f50011c1acc004706d50011c27f4004706c90011c072c09e9000d82fd8003604c2000d850080036054a000d8151800360142000d82bc800360cb2000d80a88210a000b0a8b0002c152c000b00030002c01c4000b006f0002c01cc000b02710002c0004000b052d0002c2a4c000b0a090002c0a94000b02a30002c0f3c000b051b0002c0e64000b00050006c1f34001b05c30006c0ce4001b01dd0006c0764001b01db0006c0cec001b0a050006c287c001b06a90006c2834001b0a0b0006c04e4001b00090006c0e5c001b000d0011c06d41051000d8545800360a96000d80b9800360502000d8549800361402000d82e180036140a000d81c580036070e000d82fd800360b66000d813b800360a82000d81e7800360546000d81528003603b2000d85018003603b6000d83d8800360772000d80ee800360f9a000d85128003604c2000d82fe80036103a000d816a80036114e000d80278003609ea000d823c8003608f6000d80e580036025209b08004c0a940013033b0004c170c00130a1f0004c2824001303390004c1aa400130a050004c0e2c001303870004c17ec001302a30004c0774001307cd0004c280400130a290004c21cc001308490004c06d4001309fd0004c13d4001308c702fe40016079e0005828d80016073200058001800160a5a0005854980016141200058152800161516000582a5800160e7a0005800280026001a000982e2800260b8e00098308800260cc2000983cc8002600fa000980048008e0076002381cb8008e02e60022801dc2a2c0077054b001dc000c00770071001dc01cc007709bf001dc2a4c00770a09001dc01bc007709c5001dc199c00770271001dc1cb400770741001dc09dc00770a27001dc14bc007702a5001dc14b400770799001dc1cf400770001001dc0b6400770261001dc280400770a07001dc0e3400770389001dc14fc007705f3001dc226400770975001dc075c007703e3001dc271c007700e1001dc270c007706dd001dc0aec007708c7001dc00ac00770777001dc16cc00770087001dc0204007703a5001dc016c00770a3d001dc0a1c0b35000981e7800260a36000981cc80026000a000980068002600fa00098549800261412000982e280026054a00098296800260b8e000983cc800260a8200098545800260a9600098500800260b76000981dc8002605460009832f800260cc2000983088002600060009802e8002600e2000980378002604e2000980008002605b2000981308002604da000985038002600860009833480026001e0009804b800260012003b81cb800ee02e6003b801d802360dd6008d81d58023609e6008d84d9802361446008d842c80236070e008d816a80236035a008d8029802360bf6008d813b80236012a008d80498023613ea008d84ff80236011a009182378024602220091808780246027e009180a38024608c6009182cc80246083e0091812e8024605220091814b81c12011b03190046c03d4011b00ed0046c01ac011b04fd0046c1674011b0a7f0046c0d7c09ad003b8545800ee0a96003b80b9800ee04da003b8549800ee0002003b8001800ee00e2003b82e2800ee0b8e003b8504800ee054a003b8296800ee0f32003b8007800ee04e2003b8021800ee1402003b8151800ee0cbe003b8330800ee0c22003b82dd800ee0e7a003b802e800ee140e003b81c6800ee0076008d827c802360752008d804680246035a009180298024613c20091813b80246012a0091837c80eb20013026d0004c2a4c001300010004c000c00130a8b0004c152c001300710004c1714001305c70004c2824001302a50004c14b4001307990004c003c001306690004c09c4001300430004c01f4001305410004c0f3c00130a010004c16ec001303b90004c0a8c0013065f0004c1984001306110004c1cf40013006f0004c0b64001302610004c281c00130a030004c1c3c0013085d0004c217c001302770004c06b4001302070004c027c001309b90004c0eac001309b30004c288c00130a1b0004c1ddc001305b30004c0e1c001302d50004c15a4001300910004c011c001300450004c1eec001301470004c18ac001304630004c1194001307a70004c1ee40013000902754027e12ea009f849b8027e13b6009f827c8027e02a609e0804bc2824012f05c5004bc0a94012f05c7004bc1e64012f073d004bc025c013f01eb004fc0784013f073102244025e1412009782e28025e054a009782e38025e0f320097839e8025e0c16009784418025e068604e48048c1984012306110048c171c012302d90048c2804012307950048c17f4012305fb0048c1964012301310048c0acc012302d50048c16cc012300470048c030c012301470048c0304012300370048c1fc4012302eb0315401f61526007d8504801f60b8a007d8152801f60a5a007d82e3801f60f32007d8330801f60c22007d82dd801f60e7a007d8545801f60a96007d8001801f600e2007d8138801f60002007d8500801f604da007d81e7801f60a36007d8503801f6071a007d8150801f6049a007d81cb801f60046007d8021801f6001e007d803e802460dd60091827c8024607520091804680246035a009184f08024600a60091813b80246012a0091837c80eb2011b05c50046c2824011b072d0046c171c011b06690046c09c4011b00430046c0a94011b07990046c1984011b06110046c16ec011b073d0046c2804011b05070046c19cc011b05a90046c09dc011b060b0046c1bc400a5) (ReplayFast.packedGroup 4 0x1b85028006e0716001b81c38006e1526001b81528006e1516001b82a58006e0006001b80378006e09e6001b80398006e143e001b80388006e09f2001b80068006e10ee001b82fe8006e04e2001b84098006e09ea001b83ca8006e1412001b82968006e0412001b80c98006e0b46001b85108006e06aa001b80028006e065a001b81ad8006e0986001b81c18006e0036003b82e4800ee052e003b82b5800ee04ce003b8000800ee04c2003b8256800ee0a82003b81e7800ee054e003b81a7800ee1402003b81a8800ee0aa6003b8501800ee0df6003b81b3800ee04da003b828d800ee072a003b801d801b6009e006d81cb801b60962006d83d7801b602e2006d81a4801b614d2006d835881f3a009f024f03aa400ee0872003b83a480c8a001b0a930006c2824001b052d0006c2a2c001b054b0006c000c001b00730006c287c001b02090006c09c4001b02a50006c01bc001b0a050006c13cc001b01930006c168c001b00710006c0e2c001b04f90006c0014001b00010006c09b4001b03cf0006c146c001b000f0006c2164001b01ad0006c003400770395001dc094400d9000d8549800361402000d8545800360a96000d81e7800360a36000d8296800360002000d80018003604e2000d803780036140a000d82798003600e6000d850f8003600e2000d81c58003609f2000d81c3800361412000d81528003610b2000d80d6800360bf6000d800580036072e))
def a16 : List (Nat × Nat) := [(2,0x6b107c03000c002d), (4,0x1c507f83841aa0c005802bc03a010), (6,0x1ac4cbc0e406a03000c002d), (13,0x1ac4cbc0fc06a03000c002d), (17,0xd6265e0e283501800bf057827813008403f81f40bc05401e008003a004), (39,0x3fc1f20e106a033c1760af), (75,0x65f0e284001fa0f8070835018e098)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780388011e0b8a004782e38011e1412004781528011e0f32004780078011e0e7a004783308011e0c22004780028011e05b2004785008011e0546004781278011e0e1e004783af8011e04ee0047800d8011e008e00798022801e6010e00798058801e613ea00798484801e60c3e007984f5801e6053600798015801e607da0079802d80dd2007b0a93001ec14b4007b0001001ec0984007b0003001ec0034007b0077001ec171c007b0a09001ec19a4007b0271001ec170c007b0043001ec1cf4007b05c5001ec0a94007b0799001ec0014007b0299001ec2a2c007b054b001ec01c4007b03cf001ec146c007b072d001ec00f400f30395003cc219400f30365003cc094400f300b9003cc033400f30079003ec113400fb08cd003ec0cc400fb037f003ec13b400fb04e5003ec25f400fb0729003ec182c00fb0727003ec078400fb061503ed401e6141200798396801e60cd200798500801e6120a007983ae801e613b6007984f0801e613f600798463827c200ef0271003bc170c00ef0043003bc282400ef06f1003bc22340c15003d801e801de152600778006801de0b8a00778504801de0e5a007782e3801de0cd200778001801de04e20077803b801e604ee0079837c801e60eba0a6e803bc2a2c00ef054b003bc0f3c00ef051b003bc00f400ef0397003bc05c400ef0a93003bc280400ef000d003bc184400ef07af003bc171400ef0a09003bc1cb400ef026d003bc000400ef0003003bc01c400ef05c3003bc171c00ef02a5003bc14b400ef0799003bc003c00ef0271003bc010c00ef073d003bc0e8400ef0541003bc16ec00ef03b9003bc0a8c00ef065f003bc198400ef005d003bc098400ef0a07003bc0e3400ef0389003bc01b400ef0161003bc057c00ef0163003bc05ac00ef001b003bc11bc00ef0387003bc0ea400ef0905003bc01dc00f3056d003cc18dc00f30089003cc160400f309e9003cc16b400f301cb003cc129c00f302cd01d6401de152600778504801de001a007782e2801de054a007782e1801de000600778138801de140e007781c6801de1516007782a5801de00e200778500801de0002007782e3801de0c2200778330801de0a5a00778021801de0b76007782a0801de079e007781dc801de0a360077801e801de072e007783d7801de00da007780b1801de0036007781d4801de10b2007781c3801de00ba00778151801de0cbe007780b8801de02d600778237801de02be007780b0801de0e5a00778136801de0f3200778007801de000a0077852a801de056600778058801de0b02007781d6801de0b5a007780db801de01de0077834281672007b0a93001ec0034007b05c5001ec2824007b072d001ec09b4007b0001001ec000c007b0a8b001ec152c007b0071001ec170c007b05c7001ec0a94007b052d001ec1e64007b000f001ec09c4007b0043001ec1cf4007b0005001ec0174007b02d9001ec281c007b024f001ec1d7c007b0923001ec2264007b0873001ec09dc007b007d001ec0e1c007b038b001ec0eb4007b09ff001ec00f400ef00910046400f6140e003d803e800f6070e003d81d6800f60716003d84ff800f60576003d8136800f61526003d8000800f60006003d8545800f60a96003d8038800f6001a003d82e2800f60b86003d82e3800f61412003d8152800f60a5a003d83cc800f6001e003d8138800f60086003d839e800f60c22003d81d0800f60cc2003d8130800f60a7e003d81c6800f60712003d850a800f60be2003d82b6800f60c6e003d8044800f6070a003d8166800f6007a0077803c801de010a00778017801de078200778338801de0e0e00778155801da005f002f034a402460a5a0091854980246141200918006802460b860091839e802460b8a0091800280246049e0091844c80246140e00918396802461246009182e3802460006009181388024610e6009183af8024604ee0091803e80246070e009181d6802460716009184ff8024605760091813680246000200918545802460a960091803880246054a009183cc80246001e00918021802460cc2009183088024605b20091850080246071a009181c4802460b66009180a980246006a00918015802461146009180438024609d200918040802460eee009180a58024600b606ce8046c09dc011b05410046c2a2c011b054b0046c0f3c011b0a010046c16ec011b03b90046c0a8c011b02a50046c197c011b05c30046c1984011b06110046c00d4011b002b0046c021c011b01130046c1514011b04e90046c11bc011b00dd0046c1c5c011b00ef02d6401f604da007d8549801f60002007d8001801f61516007d82a5801f600e2007d8006801f60b8a007d82e1801f60b8e007d8504801f6054a007d8296801f60f32007d8007801f604e2007d8021801f60cc2007d8308801f61402007d8151801f60f2a007d82fe801f60bf6007d800d801f60566007d8023801f6008a007d82c0801f60162007d82d6801f613da007d82a6801f60a4e007d81e0801f60aee05148006c0014001b0a8b0006c152c001b00030006c01c4001b006f0006c01cc001b02710006c0004001b052d0006c2a4c001b0a090006c2804001b02a50006c0a8c001b03cf0006c146c001b0a030006c2814001b0a1f0006c0e2c001b04f30006c0824001b03870006c13e4001b01930006c0cb4001b05a30006c003400fb0281003ec0ce400fb01dd003ec076400fb01db003ec0cec00fb0605003ec002400fb0139003ec1cb400fb07b1003ec203c00fb068b003ec17ec00fb0397003ec09dc00fb087f003ec00ec00fb001b003ec058c00fb006d003ec0e5400fb0251003ec141400fb08fd003ec1c8c00fb01b7003ec28cc00fb03c9003ec0d8c07f1006d80b88195a007701b504144006e04c2001b840e804c2001b00050006c2a2c001b054b0006c000c001b00710006c2814001b038b0006c13e4001b032d0006c01bc001b04f30006c09c4001b052d0006c2a4c001b02a50006c003400370813000dc006c00770251001dc23740b3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2710014c010c005305410014c0f3c005305bb0014c0ee4005302a30014c197c005306610014c00140053005d0014c146c005300470014c0e5c005301710014c2904005302770014c1abc005300930014c27d4005309ff0014c0c64005305a10014c1674005307270014c01e40053046f0014c044c0051007982e1801e60b8e00798504801e6054a00798147801e601de0079833c801e609fa0079833e801e60302007981ee801e603c207288014c04440053010f0014c05640051004785038011e1516004782a58011e0006004780378011e007a004781d58011e070e004785498011e0a5a004781388011e001a004782e18011e0086004784d98011e0002004781308011e00ee004784dc8011e04da) (ReplayFast.packedGroup 2 0x530a070014c2a2c0053054b0014c000c0053006f0014c00f4005303ab0014c0e1c00530a930014c0034005306110014c28040053052d0014c0004005302610014c01dc005309b90014c16cc00530a1b0014c13cc0053026d0014c1bac005300710014c1714005305c30014c171c00530a090014c0a94005307990014c003c0053))))
def a17 : List (Nat × Nat) := [(6,0x6b132f03000c002d), (13,0x1ac4ba011e04f026010805402780f803a004), (20,0xd620c004881f40c002d), (23,0x9d02e807c03b01900b403a00b), (29,0x1c20d506282a4132091), (30,0xd620c005782440c002d), (54,0xd6217e03f81f40e206e03201780a803e), (59,0x197c38a0e104f8270122031)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd80e28003604e2000d8549800361412000d8152800360f3e000d8396800360326000d8500800361516000d82a5800360002000d8064800360546000d81e7800360a36000d82a0800361406000d81ca8003602ee000d816d800360202000d8001800360716000d8502800360b76000d8308800360cc2000d81bb800360772000d82a880036024a000d809f8003602b2000d85238003604ca000d8006800ae008a002b8532800ae0732002b80158011e0602004781cb8011e0b0e004781dd8011e01c605988022c0994008b01590022c047c008b01170022c0404008b02db0022c05dc008b00c90022c285c008b09cb0022c180c008b08d70022c096c008b02ad0022c103c008b03c10022c095c008b017f0022c2754008b00f90022c02a4008b06990022c124c008b02c30022c038c0775002b8549800ae1412002b839c800ae0716002b8502800ae0002002b8500800ae0c22002b82a8800ae1516002b82a5800ae079e002b828d800ae072a002b80bb800ae0192002b8152800ae0546002b8138800ae0b76002b81bb800ae024a002b8523800ae04ca002b80ac800ae0236002b8080800ae05b6002b80e2800ae0326002b8144800ae140e002b81cc800ae088e002b8180800ae000a002b84ba800ae1132002b81dd800ae13c2002b84ff800ae075a002b847b81ef2001b00010006c2a4c001b0a010006c1844001b05510006c2a2c001b054b0006c0f3c001b051b0006c0e54001b01770006c0324001b02a50006c0a8c001b02710006c16ec001b03770006c0494001b0a470006c0994001b01590006c045c001b05410006c0ee4001b06610006c0404001b02db0006c0714001b0a090006c1e7c001b01930006c281c001b038d0006c0e24001b081b0006c0ea4001b06030006c235c001b025b0006c0ab4001b040f0006c00a4001b027b0006c0034005705ad0015c0e5c0057058f0015c2694005702c30015c05040057062d034c400a609fa002981ea800a60d7e0029812a800a6114603c08006c1ce4001b072d0006c064c001b02890006c2a2c001b027b0006c221c001b05ad0006c074c001b080d0006c0a6c13490005807b8001605a606988001c0f3c0007051b0001c0e54000701010001c0b6c00070a090001c0a940007079f0001c0a2400070a010001c0a8c000703870001c13e4000705f90001c17ec000708410001c000c000b01af0002c2994000b03990002c219c000b00f70002c0b4c0d31000383ca8000e02020003816d8000e02ee000380648000e0a82000381e78000e1036000382fe8000e05a2000382ca8000e151e000380928000e0ba6000382458000e019607bc8000c2a4c00030a090000c2804000302a50000c0a8c0003026d0000c0f3c0003051b0000c2a2c0003054b0000c15040003052d0000c0004000702d90001c000c000b02710002c01cc000b006f0002c01c4000b005d0002c0014001b000d0014c1714005305bb0014c171c005306110014c170c0053065f0014c0ee4005307990014c1cf4005300290015c2714005709bf0015c199c0057072d0015c1d04005702770015c00ac008b084b0022c075c008b07730022c0f8c008b03970022c271c008b09370022c1ebc008b02bb0022c1cfc008b003d0022c0e54008b01710022c01b4008b01450022c059c008b016f0022c0f7c008b06170022c01fc008b05ad0022c015c008b00ef031e400f6065a003d82e1800f60b8a003d81b2800f604a2003d83d1800f60c8e003d82d8800f60e52003d8305800f60d1a07268015c2a2c0057054b0015c000c005700710015c01cc005700290015c26fc00570a930015c28240057000d0015c171c0057006f0015c2714005706670015c1714005702710015c1cb4005707410015c17fc005703870015c14b4005705c30015c1cf4005702a50015c1e6400570a010015c0a8c0057065f0015c1984005706110015c16ec005700050015c0a640057005d0015c0004005702d90015c0984005703cf0015c146c005709c30015c00f4005702110015c00ac008b03970022c0114008f03950023c2194008f02510023c09941505004581e7801160a36004581cb801160b660045813b80116065a00458513801160a8200458545801160a96004581dc8011602e200458036801161482004580b58011602de004581328011608de0045826280116051e00458143801160a12004581dd801160856004584e380116052a004580a1801160396004581bf80116085e0045828080116037604b08015c2a4c0057052d0015c000400570a8b0015c152c005700030015c01cc005700050015c0034005705c50015c16ec005705c70015c1844005706610015c170c005700290015c01bc005709c50015c01c4005709bf0015c2824005706670015c09c40057072d0015c1d040057003d0015c289c00570a010015c270c005707770015c16cc005702770015c17fc005703870015c1cf4005702a50015c1e64005702d90015c098400570a070015c0e34005703890015c093c005708990015c21cc005705110015c0384005703e30015c28ac005709c70015c0a1c005700870015c0aec0057002b0022c1b3c008b005b0040400f61386003d813b800f60bfe003d81c3800f6144e003d8504800f60e7a003d8152800f60f32003d814c800f604c2003d8500800f6079e003d828d800f6140e003d81c6800f60712003d8203800f60ade003d8319800f610ca003d83f4800f602a6003d8150800f6148203968014c14b400530a930014c28240053000d0014c170c0053073d0014c1714005302a50014c171c005307990014c1984005306110014c001400530a8b0014c152c005300030014c01c40053006f0014c09c4005300010014c098400530a010014c09b4005303cf0014c146c00530a070014c010c0053000f0014c19a4005300770014c00f4005309b90014c1bac005309b30014c286c005300290022c0e54008b03650022c0944008b00b90022c0334008b06470022c13fc008b03970022c13f4008b05130022c011411c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2710023c2a4c008f0a010023c2a2c008f054b0023c0004008f00c90023c0a24008f0a090023c0a94008f02a30023c0f3c008f051b0023c280c008f0a050023c0e2c008f03870023c13e4008f05f90023c17ec008f081b0023c17f4008f08410023c00ac008f03650023c0114008f03970023c0414008f01750023c24f4008f016b0023c0494008f07d50023c11e4008f07bf0023c024c008f098104fe4011606ca00458199801160e5a0045839c80116049600458355801160e520045848e801160e4e004583f7801160ff2004583ba80116066a004580fd8011603f204408015c206c00570a010015c0324005702890015c0a8c005703cf0015c146c005703990015c05e40057098b0015c049410d9) (ReplayFast.packedGroup 2 0x5780bc8015e0722005785008015e0192005781448015e1412005781528015e04ca005785268015e081e0057812d8015e031a005783c78015e0c160057827d8015e092e005780818015e0bca0057826f8015e058a0057813e8015e090200578071811fa008f000d0023c0714008f))))
def a18 : List (Nat × Nat) := [(0,0x35883000c002d), (1,0xd6265d2fc07141f80ee072035015009e048823810807103080c005a01c), (2,0xb8834014009104701e40e206c01e00c005a029), (6,0x35883f01c80d406002c415e09e048821005a01c), (20,0x358997cba40c8054026011208404001f40e206e01680a4014004), (21,0x1ac4cba5d00e283e013c098038818406002d), (30,0x197c38a0fd07c838418e0a9), (34,0x7f83f41f20e4070035019e0c50578274122084), (35,0x6b132f03901a80c005882bc13c098048821005a01c), (43,0x32f87142f014c07703781a00c0053027813009104702200f207103701a00c203801800b4048021)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5780ba8015e00ae007d8032801f60bf2007d84f2801f61396007d81c3801f6127a007d81c5801f602d6007d8502801f60b76007d8308801f600de007d84ef801f6116a007d84fc801f6012a095e8032c06bc14c9005785458015e0a96005780008015e079e0057828d8015e00f2005781cb8015e02ea005780238015e001a005780e28015e04e2005785498015e1412005781528015e0f3e005780c98015e1402005780648015e0512005781518015e04da005785038015e071a005781cc8015e088a005784c58015e00ca005780b58015e022a005780928015e027e0057802b801f6140a007d8308801f61346007d8132801f600fa007f81d4801fe0c76007f807b801fe05a6007f8242801fe0ae6007f812b801fe09e2007f81a0801fe068e065c803ec281400fb02a5003ec17e400fb05fb003ec1a8c00fb006f003ec0cd400fb09af04ff401e6008e00798006801e6152600798504801e60e5a00798152801e6079e0079828d801e60e7200798032801e6073200798197801e60496007983b5801e61132007983a1801e60d860079819a801e60e52007981178153a00cb00470032c003400cb01c50032c09c400cb0a930032c282400cb02a50032c1e7c00cb01930032c280400cb0a8b0032c152c00cb00010032c032400cb02a30032c09b400cb05410032c0f3c00cb0a070032c0e3400cb01790032c262c00cb01150032c045c00cb01230032c049400cb013f0032c015c00cb0a050032c16ec00cb06110032c198400cb03b90032c016c00cb05510032c099400cb0065003cc0e1c00f303a9003cc18ec00f300f7003cc0b4c00f30485003cc122400f30257003cc0aac00f3040f003cc01cc00f30a17003cc279400f30777003cc0e0c00f303c1003cc0c1c00f303ff003cc09fc00f305ad003cc24d400f307c7003cc0ac40dc100738207801ce01ee007380bc801ce054a00738351801ce0d9a007383c7801ce0c16007381d6801ce106a007381428202200cb03cf0032c16ec00cb03a30032c198400cb03910032c282400cb02a50032c1e7c00cb01930032c150400cb07950032c17e400cb06a30032c182c00cb04fb0032c05fc00cb01030032c103c00cb025b0032c061c00cb078f0032c105400cb039d0032c20d400cb01e50032c016400cb073f0032c07d4073d005780bc8015e0716005781c38015e09f2005783ca8015e0bf20057815b8015e01ee005781698015e035e005783518015e090a005782448015e066a0057812b8015e0552005781558015e0d9a005781c18015e09ea0057841a8015e050a08088023c0034008f01c50023c09c4008f0a930023c2824008f02a50023c1e7c008f0a010023c2a2c008f054b0023c0004008f00c90023c0a8c008f03cf0023c146c008f0a070023c0e34008f03890023c011c00af05bb002bc184400af0661002bc015c00cb03650032c019400e703970039c05d400e703770039c044c00e7016b0039c049400e70073003cc258400f305fd003cc228c00f309e3003cc0e1c00f30513003cc01bc00f3038b003cc27dc00f3098104ff401ce1516007382a5801ce152600738151801ce054a00738500801ce0b7600738000801ce02ea007381bb801ce024a0073808b801ce022a007380b5801ce06ca00738308801ce0742007382a8801ce0a82007381e7801ce077200738064801ce051200738136801ce140e007381c6801ce071200738132801ce103600738526801ce070e007381d4801ce0c7600738199801ce071600738039801e600f2007d82b6801f611aa007d82e9801f60b5a007d8069801f60206007d805d801f60bca007d8280801f609ee007d820a801f605ae007d833a801f60f16007d81a5801f604d6007d84ff801f6063601c6803cc000400f3081b003cc0e1c00f3038b003cc2a2c00f3054b003cc05d400f30a93003cc184400f305bb003cc0a2400f30a09003cc280400f3006f003cc27fc00f308b5003cc294400f3009504af401ce00020073840d801ce070e007381c5801ce051200738526801ce1516007382a5801ce152600738151801ce054a00738500801ce0b76007380ba801ce06ee00738092801ce022a007380b5801ce0c22007381d0801ce0aa2007382a0801ce079e007381dc801ce019200738136801ce140e007381c6801ce071200738039801e60ada0079846a801e60ba6007982d6801e6050e00798069801e604fe0079805d801e60bca0079827b801e605ae007984ff801e6048a007980cf801e6131a00798214801e606c203fa8039c000400e7081b0039c0e1c00e7038b0039c0a2400e70a4d0039c2a2c00e7054b0039c05d400e70a930039c184400e705bb0039c282400e70a010039c01bc00e709ff0039c230400e70a510039c025412bd006f8500801be012606828032c011c00cb00570032c2a4c00cb06610032c184400cb000d0032c071400cb02710032c000400cb02890032c282400cb0a010032c0a9400cb026d0032c2a2c00cb054b0032c150400cb03cf0032c281c00cb038d0032c0e2400cb07390032c011400cb024b0032c1dac00cb05f90032c285c00cb09e50032c272c00cb06310032c279c00cb09750032c226400cb02770032c0e1c00cb063b0032c1ddc00cb02d10032c277c00cb09f90032c28ac00cb02d70032c014400cb00650037c29dc12f1005782a08015e1516005782a58015e079e005785498015e1402005782dd8015e0772005783088015e038a005781388015e1412005781528015e0f3e005783968015e0326005780008015e0192005781448015e0546005781368015e0a36005785038015e071a005785018015e0732005780158015e02f2005784c58015e07520057831d8015e022a005780908015e024a0057809f8015e01ee005781698015e0c4e005782428015e04ce0057812b8015e00b6005781328015e149a0057802b801be081e006f839c801be040a006f80c6801be0f1e006f81cb801be0c16006f824b801be0ae6006f8369813c200b70179002dc154400b706d9002dc24ac0b59) (ReplayFast.packedGroup 3 0x179002bc032400af098b002bc049400b5001581e7800560a36001581cc8005602f20015850480056054a001583cf800560326001581378005614020015806480056051200158151800560716001581c3800560f2a001582fc800560bf6001582fe80056005600158436800560fae0015842080056019e0015816a8005600e2001580728005601ce001580c78005613260015809c8005609f20015820c800560cb20015813b8005602f60015823980056002a03828023c0994008f07d70526400361526000d850480036054a000d83cf800360e5a000d8500800361516000d82a5800360002000d8064800360546000d81e7800360a36000d80e280036001a004780238015e00f2005781cb8015e020a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x798144801e6008e0079800a801e6140a007982a0801e6079e00798500801e60b76007981dc801e60a36007981cc801e6054600798308801e600ae0079802e801e611e60079827e801e60192007980bc801e608de00798038801e60f3e007980c9801e604da00798424801e60e7200798443801e603660079820c801e60822007980c78272a00af) (ReplayFast.packedGroup 0 0x798501801e61516007982a5801e6152600798000801e6001a00798152801e61412))))
def a19 : List (Nat × Nat) := [(6,0x1ac41c80d406002c415e09e048821005a01c), (10,0xd6265d31a07141f00e406a02c015e09e04c024410807103080b404001c), (35,0x3901c00d406783141800b004f0260122021), (43,0x6b132f83140f207103201840a804f02280c005a020), (45,0x6b132f858018a07903881900c20540278114060020), (50,0x3e41dc0e406a034019e0c504e8264122084), (55,0x197c38a17e04001fc07601f), (57,0x358997cc6c5f90e285e01fa0d4068028013a099048823811008403c81c40c2029), (60,0xd6217007f83e01c80d406002bc13c098048821005a01c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8781cb8021e1516008782a58021e1526008780008021e001a008781528021e1412008781448021e008e0087800a8021e00fa0087803f8021e0102008785008021e0c22008782a88021e0a82008782dd8021e0772008783cf8021e0e5a008780c98021e0192008781518021e140e008781c68021e06ee0087849e8021e00ba008782378021e010e008981d48022610b20089848280226087e008980c78022604ee0089820c8022603020089827e8022601de00898057802260b3a00898245802260376008980b48022606fe00898341827fa010f03cf0043c146c010f00850043c0e5c010f0a8b0043c152c010f0a930043c0004010f000d0043c0a94010f0a090043c0a24010f00470043c0054010f007d0043c01fc010f00810043c1984010f06110043c1e7c010f072d0043c064c010f0a010043c0324010f02a30043c1e54010f05f90043c17ec010f05fd0043c1f5c010f09610043c063c010f00e70043c05a4010f04190043c144c010f006f0043c27fc010f08b50043c0dfc010f09fb0043c06ec010f03cb0043c265c0e4d00858545802160a96008585498021600020085800680216054a008585048021605120085802380216002a0085803e8021600fe0085804080216140200858308802160aa2008582a080216079e008582dd802160772008583308021601920085815180216140e008581c68021610e60085842480216008a008584ff802160bf20085850b8021613ca0085821f8021613f20085842c8021612e6008581d4802160226093c8040c1504010303cf0040c2804010305bb0040c0ee4010306610040c184401030a090040c0a940103079f0040c1cb4010301930040c0324010302890040c0a8c0103051b0040c0e2c010303870040c1e54010305f90040c17ec010305fd0040c1f5c010300450040c063c010303970040c1064010309610040c039c010301250040c144c0103093d0040c13d4010304f90040c06dc01030a330040c0f2c0103017b0040c1a140e65007f8000801fe1526007f8500801fe0c22007f82a8801fe0a82007f8545801fe0a96007f81e7801fe0b76007f81dc801fe0cc2007f8152801fe1412007f8144801fe008e007f83cf801fe0e5a007f8064801fe0546007f828d801fe140e007f81c6801fe072a007f8523801fe01ce007f80b4801fe024a007f80ab801fe127a007f803f802060102008581cb8021614c60085813b80216120a00858339802160df2008581d48021613b60085852e827ea01030a8b0040c152c010303cf0040c146c010303950040c0404010303a10040c000401030a930040c2804010305510040c0a9401030a090040c0a24010300470040c1e7c010301930040c09b401030a070040c0e34010308730040c1ce4010309ff0040c15f4010305010040c1454010304f70040c0064010303a90040c2164010309370040c10fc0103018f0040c1cfc010304190040c0c4c010301ed0040c0df4010303cb0040c173c010302150219400660bf6001982fe800660cb20019800c8157200ff0661003fc184400ff026f003fc282400ff0a01003fc0e2c00ff0139003fc0e1c00ff0277003fc1e5400ff05fb003fc298c00ff06dd003fc212409e9007d800a801f6001a007d8000801f60512007d8549801f61412007d8152801f6079e007d828d801f61516007d82a5801f6140a007d81c5801f6070e007d82fc801f600fa007f80ba801fe02ee007f81cb801fe008a0394803ec2a4c00fb0001003ec0a2400fb0a03003ec280400fb0a05003ec0e2c00fb0387003ec17ec00fb0841003ec17f400fb02a5003ec282400fb0047003ec2a2c00fb054b003ec032400fb02a3003ec0f3c00fb051b003ec01f400ff016b003fc049400ff048b003fc0dac00ff05a5003fc032c00ff07bd003fc145400ff0395003fc0bb400ff0045003fc0e5c00ff0105003fc11e400ff0277003fc1be40f7d007d8549801f61412007d80c9801f6054a007d83cf801f60fae007d80c7801f60832007d812b801f6140a007d81c5801f60002007d8144801f6008e007d8396801f604de007d8500801f60546007d81e7801f60a36007d8545801f60a96007d82a0801f600f2007d8038801f600ba007d809c801f609f2007d813b801f6065a007d81e5801f60cde007d813f801f603e6007d803e801fe072a007f8199801fe043a007f8219801fe0452007f8393801fe0e46007f80dd801fe082e007f8200801fe062e007f818f8152200fb0a93003ec000400fb0289003ec280c00fb0a01003ec281400fb038b003ec0e1c00fb05fb003ec210400fb05fd003ec2a2c00fb054b003ec032400fb02a3003ec0f3c00fb051b003ec0b6c00fb0539003ec01f400ff0397003fc041400ff046f003fc0bdc00ff0943003fc05a400ff036b003fc03540e3d007d8549801f60002007d8144801f61406007d8500801f6140a007d81c5801f6070e007d82fd801f61082007d82fe801f61516007d82a5801f60192007d8504801f610e6007d8424801f613fa007d827a801f60e02007d8286801f60a02007d8403801f60dde007d80728122a00f300c9003cc146c00f306f3003cc213c00f30a8f003cc13e400f30293003cc040400f303cb003cc19bc00f30395003cc087400f301f3021940056152600158152800561412001580008005605120015800680056008e00158500800560546001581e7800560a3600158545800560a9600158501800560732001580bc80056002a00798502801e60c22007982a8801e600f2007d8092801f61256007d82e0816b200f30a8b003cc152c00f30a93003cc0a8c00f302a5003cc280400f30001003cc282400f30289003cc003400f30047003cc0f3c00f3051b003cc0e6400f30a03003cc005400f30a05003cc16ec00f30611003cc015c00f3005d003cc01c400f30551003cc150400f303b9003cc05e400f3072d003cc064c00f308f3003cc16b400f3092b003cc05a400f30079003ec0e5c00fb0a4b003ec09dc00fb0905003ec1be400fb075d003ec268409f1) (ReplayFast.packedGroup 4 0x4305410010c2a2c0043054b0010c0f3c00430a930010c2804004305f90010c0e1c0043038b0010c2814004305bb0010c0ee4004306610010c184400430a170010c0004004300c90010c2824004302a50010c0a8c00430a070010c0e34004303770010c24f40043005d0010c0ea40043046f0010c24140043028f0010c09dc004306ed0010c099c004301b70010c06ec004301b90010c27e40043059d0010c0e0c004306dd0010c0be4004300210028c01ec0b95001580068005615260015850480056054a001583cf800560326001580008005605120015850080056079e0015828d800561516001582a580056140e001581c680056002a0051803e801460cc20051803f8014602ea005180bb80146072e005181ca8014610e60051842480146008a005183b5801460bf20051850b8014613ca005184f380146087e005184ef8014604ee0051842c801460822005184aa801460752005184438014600a20081846a8275200ff0a93003fc01f400ff0661003fc184400ff0015003fc0a9400ff0a09003fc000400ff0289003fc003400ff0047003fc280400ff0a8b003fc152c00ff00c9003fc0a8c00ff03cf003fc146c00ff0a07003fc0e3400ff0389003fc01fc010303650040c0204010b00850043c0e5c010f00870044c044c0113016b0044c0494011309610044c228c011309e30044c144c0113006f0044c27dc0113098104ff4021e079e0087828d8021e010a))
def a20 : List (Nat × Nat) := [(10,0x1ac41c80d406002bc13c098048821005a01c), (12,0x358974023c09e04c02100bc05702780ec040004), (16,0x1ac42e00e406002c015e09c0488220108080016808003e01c), (60,0x3ab1c0cbf017007203501a00cf062827412208c04482000e2061027811406002d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b81c3801ee0f2a007b8000801ee1402007b8501801ee07e6007b8152801ee0546007b8270801ee0f96007b82a8801ee0a82007b8545801ee0a96007b81e7801ee0efe007b81dc801ee04a6007b8504801ee0e5a007b80c9801ee0192007b82fd801ee0eee007b803f801ee00f6008183e98020604ca008180d78020600660081807380206024a0081849e8020609f2008181e38020609ea00818380802060dd2008182398020613fa0081813b8020606fe0081825e802060376008180e181c9a00ff0253003fc2a4c00ff0a01003fc171c00ff0a05003fc0e2c00ff0387003fc1e5400ff05fb003fc1ddc00ff0a03003fc0fcc00ff02a5003fc0a8c00ff04e1003fc1f2c00ff03a1003fc0f3c00ff077f003fc0e8c00ff0a09003fc1cb400ff0001003fc146c00ff0a8b003fc152c00ff0541003fc0a8400ff0179003fc05d400ff0177003fc0e6400ff0397003fc0e5400ff0755003fc1ce400ff0899003fc0d9400ff0a0f003fc28e400ff0a67003fc1aac00ff081b003fc1ca400ff04f7003fc247400ff0a7101cf401ee1526007b82e3801ee140a007b81c5801ee038a007b827c801ee056e007b8138801ee0002007b8500801ee1406007b81f9801ee054a007b8151801ee09c2007b83e5801ee0aa2007b82a0801ee1516007b82a5801ee079e007b83bf801ee0772007b8504801ee0326007b8064801ee0512007b828d801ee127a007b80b5801ee022a007b8092801ee0066007b80d7801ee08ae007b8100801ee00f6007f81cb801fe00fe008183b38020614ce008183e7802060db60398803fc171c00ff0a05003fc0e2c00ff0387003fc17ec00ff03f3003fc138400ff0a01003fc0a9400ff03cf003fc146c00ff0a8b003fc152c00ff08ed003fc283c00ff0333003fc132c0729007b80d7801ee061a007b8184801ee0616007b803d801fe11e2007f827a801fe063a007f826e801fe11da007f8416801fe08b2007f82ce801fe12ea007f80e7801fe0dfa007f83f3801fe046a0762803dc06bc00f7072d003dc233c00f706ff003dc074c00f707c9003dc224c00f70231003dc083400f7023b003dc1dac00f7064b003dc224400f70983003dc12cc089d00338549800ce0b8e00338502800ce0716003381c3800ce000200338500800ce1406003381f9800ce054a00338151800ce09c2003383e5800ce0aa200338545800ce0a9600338064800ce14220033840d800ce0ba600338255800ce091600338457800ce01960033806981452001b0a930006c2824001b072d0006c0004001b02a50006c09b4001b03cf0006c146c001b0a8b0006c152c001b079f0006c0034006702630019c1cac006700510019c00cc00f7084b003dc1dcc00f7005d003dc0e1c00f7007d003dc0e5c00f709a1003dc05ac00f7007b003fc06a40f05007d83b9801f61096007d8396801f603ae007d831c801f6120a007d833d801f60f36007d83ce81cfa00f70541003dc2a2c00f7054b003dc0f3c00f70a93003dc280400f7000d003dc098c00f70033003dc017400f70387003dc0e2c00f70a05003dc16ec00f703b9003dc184400f70a09003dc1dcc00f709ff003dc146c00f70001003dc1cb400f70051003dc0a9400f7079f003dc032400f70289003dc0a8c00f705e7003dc281c00f7038d003dc0ddc00f7093d003dc1bc400f70a6d003dc0ea400f70335003dc241400f70619003dc09dc00f701d7003dc22a400f709e7003dc0e5c00f7016904b0401761412005d8152801760bf2005d852d81f5a00670a8b0019c152c006703cf0019c146c006700010019c2a4c00670a090019c1cb40067000d0019c014400670a010019c0324006702a50019c0a8c006702710019c071400670033002ec06a400bb090d002ec1da400bb0277002ec075c00bb01d1002ec0e5c00bb0105002ec037c00bb005d003dc281400f709ff003dc16ec00f70377003dc05ac0d05005d83cf801760716005d836d80176070e005d81cc8017600ca05f88028c0a8400a301790028c05d400a303990028c248c072d003380e2800ce04e200338006800ce04c600338549800ce141200338152800ce0f3e00338396800ce140200338545800ce0a9600338000800ce019200338151800ce079e0033828d800ce00420033842d800ce04ca003380d2800ce14b6003384f3800ce070e003381c5800ce140a003382dd800ce0c22003381bb800ce0aa20033802b800ce024a003381cc800ce148e003384b0800ce072a003383b580e5a00430a930010c2804004302a50010c0a8c004303cf0010c146c00430a8b0010c152c004302770010c075c004301cd0010c0744004303970010c0054004305bb0010c1844004303770010c05ac004306830010c257c13d900158549800561402001580008005601be00158545800560a96001580828005601920015815180056079e001585028005613fa001581c58005609ea0015816b80056070e0015827c800560f2a001582fe80056127a001581688005602d6001582ca82542001b0a930006c2824001b02a50006c1e7c001b01930006c0004001b03cf0006c146c001b0a8b0006c152c001b000d000ac0054004307830010c1f7c004302650010c0614004309e50010c0084006702a10019c05e4006701750019c05dc006703990019c0e5c006703950019c0cbc006708490019c1b0c0067074b0019c1ca40067022f02f14008615260021850080086142e002182fc80086070e002181c580086140a00218330800860eee0021830880086000200218144800861406002184208008614120021839680086032600218545800860a960021806480086004200338089800ce02d600338092800ce0916003380198014604ee0051837c801460eba0a2a8019c2a4c00670a010019c285c006705f90019c0e1c0067038b0019c2814006706610019c1ddc006706110019c0004006702890019c280c006708410019c28240067072d0019c0a94006702a30019c281c006709710019c175c006704730019c277c006700330028c0ba40a29) (ReplayFast.packedGroup 3 0x7b8064801ee127a007b808a801ee024a007b846a801ee0ba6007b8245801ee115a007b8065801ee01a605148006c2a4c001b0a090006c1cb4001b01930006c2804001b0a8b0006c152c001b00010006c0324001b02a50006c0a8c001b03cf0006c146c001b05410006c280c001b000d003dc138400f703f3003dc171c00f7077f003dc281400f703b9003dc0e2c00f70387003dc17e400f7007b003fc098c00ff072b003fc014400ff01a5003fc138c00ff005d003fc21a400ff0a0f003fc09c400ff04f9003fc0adc00ff093d003fc045400ff0117003fc156c00ff0547003fc137400ff04f5003fc074400ff062f003fc101400ff019d003fc065c0e51007b8549801ee0b8e007b8502801ee0716))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2a5003fc076400ff01db003fc203c00ff07cd003fc289400ff0281003fc280400ff0a8b003fc152c00ff0001003fc032400ff0a09003fc0f3c00ff051b003fc212400ff0a35003fc0e5c00ff0a0f003fc25ac00ff00e704aa401ee0a82007b81e7801ee1402007b8151801ee054a007b80ec801ee03b6007b83d8801ee0772007b81f7801ee0502) (ReplayFast.packedGroup 0 0x3fc2a4c00ff0a03003fc0a8c00ff))))
def a21 : List (Nat × Nat) := [(6,0x35883901a80c0057824405a01c), (10,0x1ac4cbc0c005d02d815009804001fc07c02d), (16,0x1ac41c80c005f82bc15009f04c020006002d), (25,0x358858018009e04c021410002d), (40,0x76b07703901a80af04f82040e2061), (46,0x2e807141c80d4058024403c01c), (61,0x1ac4cba1c506a82000e206101680a4040019), (62,0x3fc1c80de068033c1600af056027c122084), (63,0x6b107203541800b705802bc10003e016808003e019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4f90043c0e2c010f0a050043c16ec010f06110043c1984010f03770043c006c010f02710043c09dc0ce5008582a080216079e008581688021612ca093c802cc0a8c00b30645002cc174c00b30a750377400360002000d854980036054a000d81518003604da000d8545800360a96000d850180036001a005983e6801660b860059819c8016603b2005980ed80166067e0059819d80166140a005981c580166070e005982fc8016601020059802c80216034a0085835680216141e008580428021e0bfa008784718021e0336008780c38113a010b02d70042c1504010b03cf0042c2804010b02a30042c0a94010b01d90042c076c010b07b10042c0ee4010b038b0042c0fbc010b07cd0042c0a04010b0a090042c1cb4010b00c90042c0e3c010b03930042c0214010f084b0043c13d4010f001f0043c19cc010f020103624007e0576001f81668007e0512001f81e78007e0a36001f82a08007e04ee001f80eb8007e072e001f84a88007e02ce001f80b48007e0ba6001f828b8007e0a2a001f800f8230a010b05410042c0f3c010b0a010042c0a8c010b02a50042c0764010b01db0042c1ec4010b03b90042c0fbc010b00c90042c09c4010b01c50042c13e4010b02b70042c24f4010b01150042c0494010b08d50042c174c010b08ad0042c02ec0bc90081815280206067a008181e7802060a36008182a5802060542008180bb80206072a008181998213200b30a93002cc003400b305c3002cc281400b3038b002cc0e1c00b305f9002cc150400b30a8b002cc152c00b303cf002cc280400b302a3002cc0a9400b301d9002cc280c00b301db002cc1ec400b303b9002cc203c00b3033b002cc0cfc00b30339002cc1f3400b30a25002cc000400b300c9002cc01fc00b301af002cc236400b304f9002cc0adc00b30071002cc24f400b30115002cc045c00b3004d002cc13d400b304dd002cc0f6400b30547002cc156c00b309fd002cc1ed400b304bb002cc096c00b3039d002cc01640829004d8545801360a96004d8549801360b86004d8502801360716004d8152801360672004d819f80136035e004d846c8013609f2004d803880136056e004d82a080136079e004d8500801360546004d80ec801361406004d80ed801360f62004d81dc80136101e004d83e680136144a004d8000801360192004d828d80136119e004d840f801360dfe004d819380136141e004d81c18013604ae004d847d801360ab6004d8199801360c5a004d82a380136072a004d80268176200ff0a93003fc170c00ff0a05003fc0e2c00ff0387003fc17ec00ff0a03003fc0a8c00ff02a5003fc076400ff01db003fc203c00ff0001003fc280400ff03ef003fc1f3400ff0a25003fc0a0400ff026f003fc2a2c00ff054b003fc032400ff0a09003fc17f400ff081b003fc01ec00ff0139003fc13e400ff0277003fc071400ff007f0040c13d4010306dd0040c039c010305d30040c12ac0103048b0040c22b4010300cb0040c034c0a29) (ReplayFast.packedGroup 4 0x44c152c011300c90044c2824011302a50044c0a8c011303cf0044c146c011306450044c2284011309130044c22040113092d0044c0ba4011302e70044c16b401130a050044c0224011b09fd0046c225c011b01630046c1324011b03970046c21240d8500898504802260e5a00898500802260546008981e7802260a36008981ed8022611760089845a8022606fe008981cb8022609ea0089813380226020a0a688043c0034010f02610043c2a4c010f0a010043c2a2c010f054b0043c0004010f00c90043c0a24010f0a090043c0a94010f0a070043c0e34010f03890043c280c010f06310043c10fc010f08690043c01c4010f05fb0043c17f4010f00870044c2104011305cd0044c1384011300330044c22bc011309cd0044c03a411a900718000801c6152600718500801c6054a00718151801c604da00718545801c60a96007182a0801c6079e00718503801c6071a007181c3801c607520071831d801c607160071803880226140a008982dd8022606ee008981dc80226024a0089849f80226125a05ac8043c2a4c010f0a090043c0a94010f079f0043c0004010f02890043c0034010f02610043c10fc010f08690043c0b64010f072d0043c2804010f0a8b0043c152c010f00c90043c0a8c010f0a030043c1e54010f05fb0043c17f4010f08410043c1734010f00590043c039c010f01250043c03a4010f00eb0043c0214010f))
def a22 : List (Nat × Nat) := [(6,0x1ac41c80c0057824405a01c), (15,0x3589abc1c80bf05d02d815e09f04001b80c806102f01500a004f01e00ec06e019), (38,0x6b109603541800b704e826412202d), (44,0x358997438a16006a02000c205e028013003a019), (56,0x6b12e883901800a804000b404001d), (63,0xd620e406a830015e09e04c024410002d), (64,0x6b10e283c01c80d50560274102061), (66,0x6b12aa05c025812804001c40a004501e00b4052019), (67,0xd620e406a030015e09e04c024410002d), (68,0x1ac438a16007803901c00db06002c015e099047021010006102f015c0a804f01f008003e01d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1377 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1377 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1377 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1377 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1377 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1377 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1377 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1377 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1377 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1377 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1377 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1377 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1377 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1377 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1377 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1377 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1377 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1377 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1377 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1377 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1377 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1377 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1377 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1377 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1377 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1377 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1377 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1377 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1377 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1377 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1377 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1377 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1377 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1377 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1377 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1377 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1377 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1377 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1377 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1377 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1377 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1377 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1377 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1377 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1377 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1377 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1377 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1377 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1377 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1377 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1377 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1377 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1377 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1377 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1377 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1377 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1377 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1377 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1377 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1377 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1377 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1377 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1377 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1377 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1377 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1377 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1377 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1377 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1377 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1377 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1377 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1377 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1377 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1377 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1377 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1377 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1377 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1377 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1377 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1377 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1377 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1377 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1377 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1377 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1377 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1377 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1377 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1377 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1377 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1377 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1377 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1377 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1377 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1377 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1377 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1377 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1377 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1377 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1377 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1377 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1377 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1377 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1377 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1377 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1377 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1377 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1377 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1377 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1377 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1377 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1377 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1377 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1377 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1377 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1377 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1377 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1377 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1377 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1377 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1377 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1377 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1377 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1377 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1377 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1377 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1377 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1377 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1377 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1377 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1377 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1377 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1377 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1377 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1377 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1377 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1377 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1377 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1377 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1377 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1377 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1377 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1377 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1377 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1377 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1377 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1377 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 44, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1377 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9388) : outRef i%2≠0 → outRef i/2<1377 ∧ newAt (outRef i/2)=i := by
  by_cases he0_73 : i<4672
  · by_cases he0_36 : i<2304
    · by_cases he0_18 : i<1152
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
        · by_cases he9_13 : i<832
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
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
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
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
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
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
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
        · by_cases he27_31 : i<1984
          · by_cases he27_29 : i<1856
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
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · by_cases he34_35 : i<2240
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
          · by_cases he36_38 : i<2432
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
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
          · by_cases he40_42 : i<2688
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · by_cases he43_44 : i<2816
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
        · by_cases he45_49 : i<3136
          · by_cases he45_47 : i<3008
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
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
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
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
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
        · by_cases he63_68 : i<4352
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
  · by_cases he73_110 : i<7040
    · by_cases he73_91 : i<5824
      · by_cases he73_82 : i<5248
        · by_cases he73_77 : i<4928
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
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
          · by_cases he77_79 : i<5056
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
        · by_cases he82_86 : i<5504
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
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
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
      · by_cases he91_100 : i<6400
        · by_cases he91_95 : i<6080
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
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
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
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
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
    · by_cases he110_128 : i<8192
      · by_cases he110_119 : i<7616
        · by_cases he110_114 : i<7296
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
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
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
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
        · by_cases he119_123 : i<7872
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
      · by_cases he128_137 : i<8768
        · by_cases he128_132 : i<8448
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
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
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
        · by_cases he137_142 : i<9088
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9388 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9388 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9388 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9388 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9388 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9388 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9388 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9388 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9388 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9388 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9388 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9388 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9388 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9388 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9388 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9388 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9388 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9388 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9388 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9388 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9388 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 33, newAt (1344+i.val)<9388 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1377) : newAt i<9388 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
    · by_cases he16_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
