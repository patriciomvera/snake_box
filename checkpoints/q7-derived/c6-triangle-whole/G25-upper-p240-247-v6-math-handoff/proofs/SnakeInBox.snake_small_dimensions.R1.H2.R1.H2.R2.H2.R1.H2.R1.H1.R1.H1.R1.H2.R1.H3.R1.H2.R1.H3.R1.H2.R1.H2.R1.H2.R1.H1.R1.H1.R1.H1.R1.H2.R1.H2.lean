import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x326497e360098732457e35f717c81fb17e25f1c66019b059e16d4b2b16285bc2ce05912f6c5af2c3d7da5f457c65f017a72a717a6304c24c0924b840920b82091cb815e94a9f057415a2a5c4e75e906845e8c7f61fe823a1fe07f708dc68c054415007802a20a9c2a40a8c20c07ac134 else (if page < 2 then 0x5ff97f55fbd7ea5f857d95f3d7b160117e95ec102441ece353904f8a390cf8b40758035fb57e85ebd0623694db23dc8db53dcd00b5ff57f25fb17e75f7d7d65f317ae4040c2130bcc1f30b4f1a30b0b5d2da0ee13b7cb623b790065eb48d43c357e55f297ac5f909802628c9425f098d else 0x9481f704417625e5175859e178a57e15ff56ed70657097045d594d153414d9536147251c546f5be94795d2d497524964c5748d65504d40f59295744bed2fa4ae95cf4ad9266486d21a55b92174a9d48f4a9920b481d20549652f84bc92904a3d1f147b904b413104d41e5808601d805)) else (if page < 5 then (if page < 4 then 0x10d442b109c425105c405101040310044000ff43fb0fe83f90fbc3ee0fb43ec0fac3ea0fa03e30f7c3d70f5109d423d07c41e9064418105240bd02540790144030ff93e88f923e30f813dd0f5b3ce0f1c3bc4ee33a5cd2f3468cb430c4b8f2da8aa729dca2026a48e2201069617842b5 else 0x1c347081c1c7011c006fe1bc86f11bc06ef1bb86ed1bb06eb1ba86e81b9c6e61b906e31b846e01b786dd1b706db1b686d71b546c91b206c71b186c51b0c6c01ab46ac1aac6aa1aa46a71a986a51a906a31a846a01a6c47e11f447c11e047711d847511d046c11a8460113044a10ec43a) else (if page < 6 then 0x2e74b9a2bd4af42bbcadf2b5caca2ad8ab524f093b24d491f2478917245890d243090124008f221ac86a21a0864218c86221848602168857214084f212c84a210c842210484020fc83720d883020a88292098811204072a1c987251c8c7211c8071f1c7871d1c687191c607171c50712 else 0x2e350193a850072008f873a788d030688c9384c8cc3058b5835f0b5029d864929d0a733750a7234acd2929bd83f3ef4fb93ee0fb23ec4fb03ebcef73bd8ef53bccec13b00dde3534d4634ccc64318cc61317cc5e3150c48311cc3c30ecbc52f10bc12f00bbf2ef8bbd2ed4bb42eb4bac))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x412901700f4ece41bd078425508d60ed83660bd82e60b582a60a5828609d82660958246085819605580e603580b6029809421801c479ce795e6d5775e2177e5df149c5d8170d5d7d4155d316e55d2974d5cf173a4f953f14fd5559592d649554d3ec4ab12a94a692994a4d28e47d505e else 0x58d16315a252365b5d6d9560935757890b242f50b430ad83936c154d1174e65378c7e71c38b671f90fe160cc8791ccc0174b4c5c4395098f4035831179928349eca263c9ce60397cd223484d0a3424f9635d4c782f3cb04407d02738346454174fcc3d087320ed0ff03e10f833d48f04) else (if page < 10 then 0x4c0b7708215b857e921638e12114a6c7051c195cb594569647691185ce08cb22d4a613a00dca3e54e5d395437a2920a5e0a281c4070cdc605cce7a39f430f0c543353c90ce0338c38e09795f159fd4de549d6035dc56c34d552845a28f8d5db54205bb8f7752917155cbd62e0a61524 else 0x43c935e4118fe00a4183429890031734aa21220f403f281da170954530a896b183d45715ed8374a78c9c016805d3ce54354a1505960e94c2160cfdb3cfcf463e9cc413108bd035d8c793838ecf3c18bd12c18fcb383cd7731e8ed03d0cf825320b0a0518a563e8c27203d0a4536f425c)) else (if page < 13 then (if page < 12 then 0x2a2466306002810a44b9008940563478e150a50aa94a7c0cb3f8cf760b8828e02581fd09845b615d8b391458e5b3e942261650cdf36a4e424ab8afb4838d9c40f840810783f51b406b523e94425170ecc40e8d513548bb12b745e336e4c300e9802c295ce2d03c82272994db343bce08 else 0x18806301245e715d051725bcd185620d1708d92722cf058138e417a37dd45549c085f474d0a22aad74839a4e6749b8b6629e0fa64b28a6b04f0a1b05b4a473649048593c88e2dd12802f0805f35844891cd095021e8a2a28ac8e4238d244480905b0ebce902d194c42c645cc4f88dc3) else (if page < 14 then 0x5bc55974b613d951ed64851b155d41510535d557345de00f160f49704a8101251c120a343d5e6116cc355c58dae41155e50ddd38860c802101205e50ce825a3304a8e09f8d2019b42640350db80980e1632682623574a60294857d47f4f0f05114da30a154a4d5936c50bd0373edd4d4 else 0x2dbd23436d0cb53348df408f122c50a943a48411a84f5c06907582a00a74e1200cc18d3494ce23ef001d36a945f57f95b641410c2017158635786733a3ce955a6905a2cd12d00a6828943994224124df3017905c2900fc205d8cfa578123559f0b724038dff019866b01850cd35ed67b)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x43b912915e06b026a098451dce7b0e945800bc8e033f1d43f50d8abc52610f10330e4a26087f135f83962f8430500a439a0bcc7e13d4457e19e912b0a7c7e84f4c58f22cd65c53e8241295058d2da4df6438cdaf26205b24dcd06108a53d81a5d2125ac40524b6807b60890445611237 else 0x5df45d24bfd1994c0577f56595ed4eed5f2545151211083a831f8e7c0d8097a54bcb99115c3e13e90eb53ad10ca414427f4330c225adc04002b809d41385844f8433b54a4c9543f50c93434e3f4abcfe64f582430c585a413d452d4270597298c08d4da0d9b38ac339349d45b2d5c59a) else (if page < 18 then 0x4fdd6f85d043b15c917195cf571358753490ee45d432bccae58216074ef9609595d7305db9305545d45652e57745cb17314f2d7764e9d622588d51d4dd54675e5d61e5e7d79a585166854157775b7969c5e7944d53e14f34e614e7540126c46595a34ed95b256dd60c59696995bfd6e3 else 0x56912381aa06991af4eec09401643ba024f043d2214690ee95cfd7804720ff23a74f2b3e74cac402901b32b4f123c1d6e154e15365b2153507d80e4000538e0ef43b626817995e7553454c11b859055315b294cd4f11644590963e54c96405a517755e613415bc80e55c70ed2463d73b)) else (if page < 21 then (if page < 20 then 0x5ae91904fd8c29206c6b1452548143a97535dcd1a35ca97364650d873620d811cacfbe4fe50703fa8bf736dd4374b38feb3c8d39e54713904f154bd5b49031391577943a14295cdd77b10192eb543168e48ec9905c995185c0d61a43b0e1e4f996f34ba55062bc471c3175450566d468 else 0x5e1160531103f354ec99b3d3c1064dacebd2b052d232e116e01c54d651b8a7d567551f45d56164598fa836306b61a706d13af8e731af85082e9cebc03c026b16605933d3006c3fb92f138801783d35393094d1c54718e784831369219560658e51cb469518b5478ffc5cf91ce460cf15) else (if page < 22 then 0x59b010c5e091895a151b94f710a444c939d510ccab0358f5f15416d144655c55570b13303d0835bb15524d5031458713c12829698363cf64541d52c0b802e343c143c4f6d4284f3d51b4728ffb3fdccd84e7d7835d14f343d78ffa04511c95d1110019ec36e5bac39c177d7463d80116 else 0x25352a24b94fac2b14cf720596d4428d174389c0da0c003524fe95632b1182b5980f334fa8bf60e6c7ef45613725388c9700a81a448513150e3d50d543cfae50e151554412d93cd4cea5bdce7143ad37e0318e6e3ffd2cd48344f9361517213b950e46d11924a5d6285b4c1155ce4072))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x1bd3714c1d10b50d143e45550cf51fd66e5cb83d81b357355ab96af4f251c33fd8f324519153455d2cc49c43d5464d17845f923c52d91703fe085e03f8112268c65a03a868f3d393c2421d03c3ed10c34c3136a52191162884a712e9834346f40db057c5a93d713c65b194d33ff4cc4 else 0x526cf56176cf5a175d6ed356ce04521c81852bd23d43a4e9401cc06b3ea8ff4358906d4210fc03d751c74618dc146c51f8557d75407782a84b254c92e58b9336d97075afc2d93a38fa12618bce4e3119f58911034c786ce4c653374581615458d15b1b314f4459110a5a8912e585c1dc) else (if page < 26 then 0x4e8539b43951685860cb703800df19a05da2174e18528947c44d0b4c04443be176144449b4cd43e7ccb13298fc6477138b5958cf402c870f33f49981f640680e484a14d693e846dd4413ead14a5994d7d4fed44006f0cc826888832b0c0dc3a0ce8a3404d0250c543345a51174e19125 else 0x45214e54db86ae01e113f43191881f6cc7c38702e745454453ac4eb23a9835d153d1231cbc5d9461d4d558494cc51d46d644ed17c453d6a034e11820ded171586c9114d3d7423d054832ccc96451640ac22144fc3a945120d6c0bb5678cf245bcb26006c0de39a8ca926849a53640340)) else (if page < 29 then (if page < 28 then 0x4e51026151912a33a0cff448081a4e0513728693403048fe4031cc0d0c0cd7f0db4e14446c569035c0b0435c5a6449c3044515128441113815c915942250d82c3850d0e600ba0bd0551020163b154d0fb157004416f4e76449142e4530e6f341c55733743ba33ed1af142d1224579135 else 0x58942e8321502d44cd13a45f4d862e44c745444b3f14650a601e94480cfc524261535053f944b46ad5190f443e02e9088b4e08aad2e8c3e20fc43e62ad03e50f783dd2aec3e40f9c9534cb0020447d126038d11e08280580238989594112c42e4c9e437cd0e50acce943650c1452d139) else (if page < 30 then 0x58654475810413110cbed331c97f09b0ca33284ca235046fa1bdc6f91b4cca50f6c6f81168bd40c60bd30f5851f540c5ba44d904f0c656a10c6966d50608c131f4c7b0dfcbd50ab546925ece962b48c4313bc6f453d8e6d350870c1bd86f51c10b9813c53512cf84e50df0079544cce6 else 0x18400eac8315148cee1becbd916ccbf826545ae308cbda50e469843e943216ac5ac42306fc50ed11d2c943fc322c3ad0eb05bb4c0cac64c75461137d1a6330d46d2f5d47e30d035f1aec44b1144455527d37f2fb93262fbd45d2f490f7460043210cc3f2)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5fed7fb39c11425fed7fb43052de5fecc7f33390d55fed7fb47644df5fed09f50c17fb2ebd7fb5fed7fb5fed7fb43d97fb25980001a34d3c31a4e6331a05780e446971b748251b5c3ab1a446d450754330e483da33c06e00e8c6e445a87010144d69016482035ac6ff1b8d4351b846df else (if page < 2 then 0x5fecd3d5fed7fb1b897fb5fed7fb32157fb5fed4e45fed41143957fb5fec95e5fed12b43fc8425fec464435910116b40e05fec38a3985412359d32c55fca9b254912d43846db303459939757fb168068c0f590fb2084b0740ac8542ee0e6433a82fe0d5935757717fb33b84485fed7fb else 0x50197fb5fed7fb5fed7fb5fecccd5fed7fb5fed7fb5fed7fb5fed7fb44c17fb5fed7fb3dcd7fb5fed7fb5fed7fb5fec0e15fec9555fed7fb0e9d7fb5fec3125fed7fb5fed7fb5fed7fb5fed7fb5fec6d839bd7fb5fed7fb5fed7fb5fed7fb5fed7fb5fecc0f1584c7e5fed7fb5fec892)) else (if page < 5 then (if page < 4 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb50417fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed3245fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb) else (if page < 6 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fec8335fed7fb5fed7fb5fed7fb5fed7fb5fed7fb06f059f5fed7fb5fec38b5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb2f9404f5fed7fb5fed7fb5fed7fb))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fec3352c297fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb) else (if page < 10 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed2fa5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5a717fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb50a97fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb03ad7fb5fed7fb)) else (if page < 13 then (if page < 12 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed4035fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb1f590e25fed7fb5fec0db5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb) else (if page < 14 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed4085fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb) else (if page < 18 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb)) else (if page < 21 then (if page < 20 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb) else (if page < 22 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb) else (if page < 26 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed2575fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb)) else (if page < 29 then (if page < 28 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb else 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed10a5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb4c957fb5fed7fb5fed7fb) else (if page < 30 then 0x5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb2e1d7fb5fed7fb else 0x17fb5fed7fb46117fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb5fed7fb)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x7f01f80ec05ff80ec05e01ffe03f01d80dff01d80dc03ff80ec06e02f9d84be7612d9d847e740ba03d00f807803b019006a6e12f9b847e6c0b601f00e006e032013005a6c0b603b00f8070037019005b880c4052011e20310168047880c405a029c405a029008f101880bc023c406202f014e202f0148047880c405e02dc405e02d008e202f01680a65e12d9784a65e11f9784765e111fc05e02b013cb4223c40da031016eb01d80ac017ac05a02b005eb01d80b4057d80b405600bd602f01680aef01680ac017d80bc05a02b948447380dc05e027dc05e027003de029013801f701780a404f0807c03a0118f8446100f806c02f1d088c201f00e806ed80ec03e01bec03e01b005db00f8074037d807c03a01bf807403600bae03700f805eb807c02e007dc03e017003c20110068026100e804401b3405a011006cd00e804401b6807402200db402200d005c9014804401348044012007,0xab70a890a5c0a2e0a0109d409be09a80992092e09180902089e083a080c07de07b007830755072706fa06cc069f0672065c06460630061a060405d705c1059305650537050904dc04ae04810454043e041003e303b60389035c03460319030302d602a8027b024d022001f401c60198016b013e011100e300b50088005b002d0000) else (if page < 2 then (0x5fc29f7f09ddfc26f7f097dfc25b7f094dfc23f7f088df42e37d097df42230207d03d81b6040fe07d03dff03d816c077fc0f606b01dff03d81ac0b7fc0fa07b01dff03e81ec0b7fc0fa07b035de42e37909bde425f79088c081fc0f2077fe07702b80dff81dc0ce037fe077033815ff81e40ee037fe07903b815ff81e40ee067b8853ee213bb884dee212fb884b6e2129b8847ee21118103881b40d3f40da04d016fd03881b405bb40d604d016fd03681ac05bf40da06b026f103681ac05bc40d2049014f903881a4053e40e2069024f9034819c093c40d2067014f1034819c093e40e2069033d84223f40ba04d00efd02e816c09b4f097d3c23f4f088d2425ffc07e02f00fff01f80dc03ffc07e037017fe037017807ff80fc07601f,0x8e308cd08b708a1088b0875085f08490833081d080707f107c2079307650737070906db06ad067f06690653063d062705f805ca059c056e0540051204e404ce04b804a2048c04760460044a0434040503d703a9037b034d031f02f102c3029502670239020b01dd01af0199016b013d0127011100fb00e500b70089005b002e0000) else (0x45802e240130a005ff07d83ac1b7fe0fd07d83afe41ea0e906cfc83dc1ce0b7ff07c83dc1cfe20ed06682b7c41da0eb056f883a41920a9f907883a4193e20e907382a7c41d20e7064c041c20dd06cfe837419a09de106e833413bfa0dd06d8277841ba0db04efc8364192099e106c8324133b20d70648267e41b20d7064f083641ae099f907083641aff60bf05d826efc1760ab04dfd82fc1760b3bf05d82cc157ec0be05c02dc16409601b7b82fc16e097bf05b829c12fee0bf05b82cefc16e0b3053f682b414a08db1056829411bd60bb055822fac1760ad055d782b415608be90548294113ce0b7053821edc15e0a7043f382bc1520a7af054829c10f7609f04d822f6c17609d04ded827413608bd705b825c10fae09904b821e7c132097043d8824411a089cd056827411b9a09d04882373413a08d045d6827411a08ba904c822410f52091044821e040fa079038c081fc0f20718103f81f40e30207f03e81e6fe17dbf85e6fe171,0xb4f0b3a0b250b100ae10ab20a830a540a2509f609c709980969093a090b08db08ac087d084e081f07f007c1079207630734070506d606a70678064905f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a502760247021801e901ba018b015c012d00fe00cf00a000710042002c00160000))) else (if page < 5 then (if page < 4 then (0xae056024005c02c0087002a01200600140042b815009001700a0021580a804800b0050010e004f02400c001e0087f027012007e00e0043f013809003e0070021f009c04801e0038010f004e02400e001c00870027012006000e0042e813809001d00700215c09c04800b8038010ac04e024005801c00854027012002800e0043f013009003e0060021f009804801e00300109804801cc030010f004c02400e001800870026012006000c00433013009002600600215c09804800b8030010ac04c024005801800854026012002800c00427813009000f0060021380980480070030010808207f40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f281977c0bfba05ddb02dec81675c0afaa055d1028e681372c09792049bf01fd980cec40635e02fad016d580aea40534e027a5012d080867c03f3a01d9b00dcb805e440231a00d,0xa4809ff09b6096d092408db08920849080007b7076e072506dc0693064a060105b8057c053304ea04a10458040f03c6037d0334031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1fc0ba04c01f8074018f005d02600e003a00c7002e813006001d0063c016c09803800d8031c00b604c018006c018c805b026009003600c7f02b813007e0170063f015c09803e00b8031f00ae04c01e005c018ae04c01cc05c018f005702600e002e00c7002b813006001700633015c09802600b8031740ae04c00e805c018b6057026006c02e00c7f02b013007e0160063f015809803e00b0031f00ac04c01e0058018f005602600e002c00c7002b01300600160062d815809801b00b00315c0ac04c00b8058018fe05402600fc02800c7802a013007001400638015009803000a0031980a804c0130050018c8054026009002800c5702a013002e0140062b015009801600a0031f009e04c01e003c018f004f02600e001e00c70027813006000f00633013c09802600780319009e04c012003c018ba04f026007401e00c56027813002c00f0063f813809803f0070031f809c04c01f0038018f804e02600f001c00c4e02600e601c00c78027013007000e00638013809803000700319809c04c0130038018ba04e026007401c00c5b027013003600e0062b813809801700700315809c04c00b0038018a804e026005001c00c4f027013001e00e0063f81e009003f01c0021f80f004801f00e0010f807802400f00700087f038012007e0300043f01c009003e0180021f00e004801e00c0010e004801cc0c0010f007002400e00600087c03201200780240043c01900900380120021c00ba0480180074010f005702400e002e0087002b81200600170043c015809003800b0021c00ac0480180058010,0x121911d01187113e10f510ac1063101a0fd10f880f4c0f030eba0e710e280ddf0d960d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a2a09e10998094f090608bd0874082b07e207990750070706cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284024801ff01b6016d012400db009200490000)) else (if page < 6 then (0xf005702b00e002e0167002b815806001700b3f81c00a803f0180051f80e005401f00c0028f007002a00e00600147002e815006001d00a38016c0a803000d8051c00ae054018005c028f005602a00e002c0147002b015006001600a3f81c009e03f018003df80e004f01f00c001ef007002780e006000f7802e813c07001d007b8017409e03000e803de00b604f01c006c01ee005b02780c003600f7802b813c070017007b8015c09e03000b803de00ac04f01c005801ee005602780c002c00f7002a013c060014007bf81e009c03f01c0039f80f004e01f00e001cf004e01cc0e001cfe07002700fc06000e7e038013807c0300073e01c009c03c0180039c009c0398180039e00e004e01c00c001cf006602700e004c00e7803201380700240073c017409c03800e8039c00ba04e018007401cf005b02700e003600e7002d813806001b0073f815c09c03f00b8039f80ae04e01f005c01cf805702700f002e00e7802b813807001700738015c09c03000b8039e00ac04e01c005801ce005602700c002c00e5702b013802e0160073c015009c03800a0039c00a804e018005001cae054027005c02800e78027813807000f00738013c09c0300078039fc0f804c01f80f0018fe07802600fc07000c7e03c013007c0380063c01300730380063f81c009803f0180031f80e004c01f00c0018f807002600f006000c7002600e606000c7803801300700300063f819809803f0130031f80cc04c01f0098018f806602600f004c00c7803301300700260063f819009803f0120031c00c804c0180090018,0x120c11c3117a113110e8109f1056100d0fc40f7b0f320ee90ea00e570e0e0dc50d7c0d330cea0ca10c580c0f0bc60b7d0b340af80aaf0a660a1d09e10998094f090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352031602cd0284023b01ff01b6016d012400db009200490000) else (0x1b40d602bf606d035e9033811fb81a40cfec0b601bf605d02dd902b811fe80f403bf407a02df405a01dfa03d01dfa03b00efa03b016f901c80a7c80e406fc80dc053d404b28057d012f2025f407398097d019f6037019da029012f6a3abff03f01c007e03e0183f81f00e003f01e00c1f80f807001f00f0060fe07803800fc0700307e03c01c007c0380183e01e00e003c01c00c1e00e003981c00c1fc0e006601f80c004cfc07003300f80600267c03801980780300133c01c00cc0380180099f80e006401f00c0048f807003200f006002478038017407003000ebc01c00b6038018006dc00cc05b0180098036e005d02d80c003a01b7f038015c07e03000bbf01c00ae03e018005df00e005701e00c002ee005701cc0c002ef007002b80e006001770033015c06002600bbc01740ae03800e805dc00ba057018007402ef005b02b80e00360177002d815c06001b00bbf01e00ac03e01c0059f00f005601e00e002cfe07002b00fc0600167e038015807c03000b3e01c00ac03c0180059c00ac0398180059e00e005601c00c002cf005d02b00e003a0167002e815806001d00b3c016c0ac03800d8059c00b6056018006c02c,0xd990d780d570d360d150cf40cd30cb20c910c700c500c2f0c0f0bef0bce0bad0b8d0b790b660b530b400b2d0b1a0b070ae70ac70aaf0a660a1d09d4098b094208f908bd0874082b07e207990750070706be0675062c05e3059a0551050804cc0483043a03f103a8035f031602cd0284023b01f201a9016d012400db009200490000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1d58e820f003875639683a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078ed60fe03f76b07e01f39f1c5f811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315fe2c10c7f21e5e98325d28647920bf72217ddf42d3ed20fe07e01f80f955010c0840030013981ac0c8063821afc07f03d01d80dc05e01f7e83e41ebd20e7053f5839fac1cbce0e5dd06d826fec1ba0dbdd06d832f7c1ba0dbd906b825fdc1b20d7d906b831f7c1b20d7db06bed83575c1abe80bc05c02c8148094a504ade8256f414b720b3bb05b82ceb41520a59d04c82572c13608bab04d822eac11e08b9b047822f2c11a08b9b046822e2c10ff40f2075,0x845081307e107a207700731070c06e706c206aa0692067a0662064a0632061a060205ea05d205ba05a2058a0572055b0544052d051604ff04e804a9046a042e03d703b50393037e036903540332031002ee02cc02aa028802660244022f021a020501bc01a70192017d016801460124010200e000be009c007a0058003600210000) else (0x2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8d805c02801320940444001fe0f6077037817d0007f83e81dc0de05f7c03a41cc0e406402a3c01c00d10660320121f80ed07503901980acac04e024011a08a0426602b01380900468213301580900468228109d58e0607d036819805bd00e077804001e40e807103380dfc41d60bb05802b41496c09001b0042000fe07d03701b00bc05b02680fb801980c805d01800753a05d01e807c03b015006b301900ba04c00e8031d58e060e403c81a80d20299d02e807c03b01c80a8035d00dda06a0330193811ac6d30270039698130018aa800a0030013701780a004e82681197004001c40dc06b02680c00237c04001f40e806c02e00f2fc08003f81f40dc05e01d807fab1c0c1c807903881a80d3bb0d5ffc0f207203881b80d006402f01500a003e01d80c0044012ea06d033019608ada05d027813608a9081c80d4066032008a180fcc1a0050f307460bc01e7943a105e00f3a21bb82e016403801974037505c02c8070032dd869a0b00186e834b05800c24b11641bc05ec6c5f905b00db1b17e415c02ebf45d105600b2fd174415002898449707703b00dc06c98449907701bb2f18d417403abf05a609400a4c307a01d3811bb41c0060db46af06b03500ac054b5057f04c0062d2047003b961c0c1c8064e046d906d016b761b0c1b405adb06af06a0153581a1c19804c,0x10320fe80f9e0f540f0b0ec10e770e2e0de50d9c0d530d0a0cc10c750c5d0c060bbd0b8e0b1e0ad50a7e0a3509dc09850946092e090908e408b20869080507ae074a06f106d9061c05e005a4055a052804f704c6047b043003ff03ce039c036a0338030602d402880256022401f301ce019c0150011e00fa00c80096006400320000)) else (if page < 10 then (0x25e046013005801c008003cbc0f406e03601ac09402abf812805401a00700300170007c83d01b00c9054c001e20ee074034015bd00b805802a4148087be01fc0fa07902e00eedc1600a9052026410f760a004e825012208bd505b026006c018e505b026006c018ea05d02b81580abf807b83981ac0b6fe07d83a81b40bad605b027812e086d404e026012a084fc07c03d41c80d49d02e80fe05b01f00ec06401d96013407602f01680a403b2c03881b007602f0168092fc07f03d01d80e205e01f5e010007903b01d00b0038bf02000fe07a03b01b80bd7c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00e9401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900117804001e40e806802c00e220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e0160074780bc03e010007c03400eb802000e206e03601a00a17004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400e88014006002000880380190007e83d01d60bb056c001f20f607a0324171fc0bf05d02d815c09e8003841bc0dc0680283f81e00ef075039815d0107f03f01f00f00704001fa0f40760370179e00b105702b0150090ca055026811c08c045c001f20f607403601717c04001f40f406c02e4001fe0fa07b03b81bdf00d906b0350190098f807003641ac0d40645e010007903b01a00b1f80dd06d035019809cfc07003741b40d40664001e20ee07603a01a1e20ee07603a01a00b09601b006002d0150032000e106f03601a00a0,0x138a133312dc1285123b11f111a8115e111510cc1090105410180fdc0fa00f640f280eec0e880e310dda0d830d2c0cd50c7e0c270bd00b790b220acb0a740a1d09c6096f091808c1086a081307bc0765070e06b70660060905bf0575052c04e20499044f040503bc0373032902df0295024c020301b90170012700dd0094004a0000) else (0x6e03301780ac050027412809004270833417809d04a02475883c00e1ac40d40660326e03600f806002f01680a804c00ceae6b19601f40e203b01780b4049d58e0607d03881b40cdfc0f005702b00fc031008e362e882b8150037013d7e04800436d1abc1c20d904c81580a9ac41c0060aa802900880280137004001c40dc06702480c00239a0bc05802b41540a4e806ed03e81b40cc02d9b019c0ae03e01c00dc06402600fd54009fc83241600a905202665806c02680f006002d01200479f1bb6ec15a0a004e82501177e04001fc0fa06e02f00ec05fd58e0655409701b80c803e01800bc05200e002756381955025c06e03200f806002f0168038009abc1c006002d01580a9b60cd05d828013a099bb050027412808c045f0235781cfb51c0fb01c20d0066832815a09d9401a00920300148098023da8d5e07203501980c9bb00b405602a6b106b81680a9d001c006a03301900c17e416c0ae01b00bb1b02d815c0360175d305600b2fd82d806d7ec15c02ec6e0ba01d65f06401235703300997e015802cbf00a80146db07001832e02e80758d016c036c680ae01768606401235883581a805602a6d907003680c005a8003f41e80db05d82765804d01e00bc05a02a014ca00d006701800a40220079401c40ce03701800a4049f00e003c01a80cc0640304700b803c00f807402800c9600f006002d015004400b2802480e00600290130092f008003c81d80e804901c440092030010004401c00c,0x10df106f102610010fcf0f600f480ef10ea50e4f0e030dde0d850d600d210cbd0c740c280bb70b9f0b560af20ada0a910a2d099308f908ad0864081b07f607de0788073106e506b30681063505f605b70592056d0548052304fe04d904b4048f046a0445042003fb03d603970358030e02b70260020901b3015c010500ae00570000))) else (if page < 13 then (if page < 12 then (0x26c0b603b00f807603801b809a6c0b603b00f806e02600b4400a003000e804401c0088e017004001d00d0033700f807803701780b405402900665c05d02b815802b9600ec05e02d0120044017bb0aa811e02f015007c037010007c01c0049b02d80de06701f00e006e0328003f81f40e806e02f013407c03b9601b007803001680a40198d016c0ae054009f6c19a0bc050027412808baa812e03700f805e02d014807c009d58e060e607201980c9d58e0617807201fc0f207103501900b1550220084028012406002000e804401d0007103701b00a003c01800b404800ce406a03301900a802200e006002a004aa812801c00c00520260120044015b807c03b01800bc05a0240070032000fa07a03a01c40dc05001680465007102480e0052024008dc0100071033814005e0299601b006002d01200740237c03f81f40e807103580f3f81c007e03501980c80609600f005e02d012004401728034012406e02f0148046e007d03881b80d00500185e010007f03c81d00b0037be02000fe07d03a01b0077760b0056829013a08bbf45a707802a00e0028b7054828013a099043de00fe07d03c812406fcfc1fc0f003f01c2e9027012001c0085d204f024003c010ba4098048006002174813c09800f0062e9027013001c00c5a7054027805001ee106d82ec13a099f106482b4152099b4e0fc06401f0091cfc1f80f003e01c38016c08503000db801aa0b603000dad382d81580360165a705b02a006c028bc02000f207403401800b405402400e0030012eac7030be05e00fa07903b01c4076038eac72d0be03fc1f60bb04001f40e802d8003f81c40ce05e02800f806002f00772035019006e02f01380480140048003e81e40ce03701800a40497c04001fc0fa07402680ee5003801800a404c011002cb0076030016809002200b9601c40d603b01800b40497804001fc0f207403400df601900b8054028013209404802136c17c0bc05d82c815403a,0x164a15e6158f153814ee147f144013e9135c12f81288123111f2119c112910dd105d0fdd0f600ee40e710e020d920d3b0ce40c8d0c360be00b890b320adb0a840a2d09e40998094f090508c608870848080907ca078b074c071006d406950656061a05de059f056004c8044803c8034b02dc0279022201cb0174011d00c600560000) else (0xeac7032aa04b80dc06401f00ec06002f0070013ab1c0caa812e038819007c03b01800bc01c0049701c80dc06401f00dc06002f016804801c004bf02000fe07d03701900bc05401f00dc0440129401e409203001480900238d02580ae05600ec06002400e80467406b02d80f807803b015007f1a02b8150090018e682f01600ad05502a6fc02b0150090018ce817403e01d80c805a01a005f703a81600af056029811c08abc04a010007903380dc060029aa812c09400ec07002d0148098023dac2f80fc07c01fc0b803bcb80ba05b02b81580a80060023ac1b60be05d822c075f20f107083781a00a004cec02e014009904a0234115c009c03501980c806000e6682b411a0868a04302131b17441dc099047021006c02e01600a3b584001fe0fa07c03b81cc0de06b6b10bf02000fe07d03701900bc05401f6b10bf035010007f03c81b80c805e02a00faf01740b005702b414808c04574037681c40d4069014dfa2e882b0150025d5e0e003501980c8060db05e028013a0940466362e884a016c0a803400c005e024a003701680a402200e006001ee902781380980480087400e0060029012008002200e0060022000e206e034014007003001480980490007f03c81d00dc06802f00f806fc0c1e00708003f81f20f407403981700b6cb813a05d01cc07c03c00f80772e04e817407301f00f0055da0b105702ac115c00bf05882b00c002ceac7032aa04b80dc06401f00dc06002f0070013d817c0b7053025806d740120010ba009800c5d004f007ae80270039740b4e022ba45a90115a904f008803d748b4e09e011007be01e00e406402e01600a90520223601700a004f8264128087d62073cb812e05d02b815806e01f00c001d8d016c0ae03f80fee008003c81c40dc05001800a6000fd07a033415a09d9601f40d602f01680a6fd02b01500710188047f01f60ea05e02e814009d04a5e010007d03c81a00ae038,0x15ec155214b814201388133112be125a121b11d21193112f10cc10680ff50f9c0f360eed0e970e410deb0dbc0d9a0d1a0ca70c270b9a0b370aeb0aac0a600a1709a4094208f6087a07fd078d07680704069e0645060905c0052604dd04b80493046e0449042403ff03cd038e031e02c802b0023d01fe019a0150010600ba00570000)) else (if page < 14 then (0x10007e03841bc0da06a03401980c9f107202ec16e0ad054f083581760a004e8233e41b40d405b8280132094f906d0364133740b6059ff83f41f20ee07203781a80cd05f8267c41da0b805682a414dd5c0e5da8e82072f907083681b3b40d606a7503981c92801b80c00520260088017b41cfe7407d02d80f807602a00fee02f01760ad04e825011797c1700b0054829011407903881a7681b20c904cf402c0152097043e362e882b8150071018fe83b01ca0ba05802b815b9781740b604800cc0219781740b605700cc05d0107d83801ba0d40666b10bc03e010007403881a80c8037ed46af07801c3b01ca0bc05d02c015c0adb603b01b807c03801b80c806002f013003b3413e09d048f6a3a09abeaa033413a08d02800ec06002d012004401c0080027f03901b80c804901b80bc05a02900900380097e04001fc0fa06e03201780a8037011007c0258d01740ac03700f807603201800bc03400e8003e81d00d605001800b404001100700331a02d815007f03c81c40dc05e02800f80617809b02d810007903a015c07c0370135d00f807603001680a804001d00d0032f013605b02000fa07903380f806e032b603f81e40e206e02f00f806e03200b5d01e80dc03e01d80c005e02d00700331a155016c099044821005e0270027f03e81e40ec06e03400f8076038bc05c01f00ec04001f00e8038019fc0fa079037017809a03e01dff03e81e40dc05e02e00ec05fb807c03b01780b405200e0065f02dc1640a904c821c06d2c03e81ac06002f01680925007903380c005e0290124b00fa04d01800b4048011b804f8274132091043df010007d035816c09b2803400bc052011003c001fe0fd07a036c13babc1f8071036819805bfa0eb05802bc15a0a4f005f82c41580a80487e833413a099048fe836c13e09d04cf3f07c03c00f0070d5e0e00398182000e106f03601a009d,0x156d14fc14b3146a141413e513c3134612fd12e512c01291126f124d11f611de1187113110be108f105310070fb10f650f190ecf0e5c0e2a0dd40d4a0d1b0cf60c4f0bb90b210a940a0a097d08ff088208040787070a0697062805b9055704f50493043d03e6038f033802ef02a5025b021101c5017c013300f700bb007c004a0000) else (0x6b02e884b01980ac05400f006002af807003501900b70500264128088ed617807f03e010007403400df4304a01900ae05602a00700370186362e884a016c0ae05602a0092030be05d82c815e09d04580ea5803c01800b404801b005e802c015e0a004e8244111e20c905b02bc1520a004f0274133c20cd0568274133b40d40648280132087b805b028013c099042fc83241520a004c8253ab1c0cc6855409702d815c06e03200f806000e0026362e884a015c0ac05400dc060008cb812c05d02b81580a80066362e884b015c0ac05400ec019c0c2f80fc04001e40d806603200f00775f806e01f00b8028009b80d003e01800bc0520260070022740ba03681ac07c03c01d80cae007903881b80d805001874107c03800f0060aa8099048822400c004ed617807f03e010007402c00de000f907a03241520998003f41f40f407302b6000f907a039c16e0a9ed60fc07c02040e3a00b004e826412208e04276a357955025c06e03200f806002f0168038009f00f007783a41c80a8be05c02dc1640ae054025811e036cb813605d02d815c0a801c005b1a02d813c07f01fe5c05d02d813c03f8003fc1dc0e406f035017c0bbeac6af039e5c05f80e405c029f906a02f016e0a004e82641192c03600ec06002f01680332e02e815c0ac04f027007c0300100032000ff07e03e01c80be05802bc11c084f807b83641a80c804c76a39f83c00e17c0bc05d82c815a09d04580eaaa04b80dc06701f00c005e02d00700137601ceaa008fa083f81c007e03044006002f010007c02200c0046362e884a016c0ae05602a00d00308003fc1f80f807703b41c80de06d8330159f00e006a03201700a004c82501110007c83d01ae0c705c65c09d02e813c09c01f00f006402ad6207903881a80d3978c6a0fa05f02f016409a01d75638197e8aa812e05602a00dc06401f00c005e00e00276b07f03e016c080037017807c03801b80c802dd00dda55409701b80c803e01d80c005e00e0026f035017c0a004f826411c084f807002a00c003901bc001fa0f906f83501780b8,0x178f171c16ac164615d31560150a14b3145d13ed13b11368131f12d6122f11bc116310fd107d10310fc20f5e0f070ec80e7c0e160dcc0d820d380cf90ca30c090bc00b500aea0aab0a6c0a0809e309a4094108ea086a07ec07a30771070e068e0676065e061f05bb054804bd044d04030390035102eb0237019d010300a000570000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x1f00e006b03501900b805402801320940480213501920b7056828013a09904275639684b01fa0be05d82c809a03c01d00c005a024008e5c06e0230038018e006682f81700ae04e018003fc00cd05f02e0138060017807e000fd07083781b20d004cdf810808003f81f40f206e02f00fba01bb42fc08003f81c40c805e02800f806002f0076ae096033015807101e00900234009a03c01800b4054024010004401dfe0db05f02ec16409d01d73e07203800c1c20d405d82dc13a099d6065d07082b415209d04cdfa2e883d01780b705902500580288003f41e80db05e026ff41b60cc05e02b014009d04a02401095500fe07d03c81c80dc06402f015005e02d014807c009c0c2f80e404001fc0fa07403901980c804d01e6b10bf035010007f03c81900a802f00fe5e2e884e81740b605702b007c03c00d7030bf02000fe06e032017807c03b01bdb01e40dc06701f00dc064030017803bab1c0c2e008003881980c805001780b72e17e025c0ba05601b807c02f008803aaa04a006e030014809002200a0026b109703c00c803b01b80c005e00ed805002680f005a029010004401de80dc03e01d80c005e02d013006b5885e01c20d904c82000fe06802a4001c40dc05002680f005a024008e5c05d02d810007f03c81b80bc016f107202dc15a0a904e8264109978ba212c05d02b81580a80064e817403c01d80dc05e02d00d7f83e41e20c905002781320948003881a009a03c01680a40230007d03d013406002d0120077f41f20e106f03401760b78003fc1dc0e406a02dc13f2c01800bc05a02400e802e5007903880dc05e0290124a00e204901c00b4052011bc02000fa07903b01c4053f40be05e02ec16408b01d7702ec16e0b005782381097804001f40f206f03380de6c0b603c815c07603700fcb00d604d01d80c005a0118003e41d00c905002641230807f03e81ec0f20779600ec05a029008802f5c1920b7050026412920030008403c01c00c5782b4152099043fe83e41e20e905dd5408f017807c02b013808003e00e0024001fa0f1066828013a08cafc12c094047007803801800bc05a0290100074022004e7c5a7e826af07801c3e01d60e906402a3681a80c905b8264128088,0x193918a2183f178b174c16e91686162f15be151714b1143513df13ad1364130b1298124e11d1111d108310030f830f030e860e060d860d130ca00c310bc20b4f0adf0a6c0a0909a3093f08dc0879081607c00769071206bb0664060d05b70561050a04b3045c040503bc0372032902df02a3026701e7019000dc00c4009200560000) else (0x3a41cb4409a011d106682363410bda0cd046f68396c415a0a9f105882b6c415a091bd056c001780b80580282f81780b80580282fc02c4058010d6065d07002000fe07903881800bc03e01800bc01dd58e066b02fc95501fe0fc07c01c407c030017eb132e85f810007f03e81e40dc05e01f6b032e84041f80f807081e00e2030017807c01ddacd6065d07f03f010007903880c005e01fcbe0f907082838016207003000b80598d016202e00858826005c02c00c0043f01c007c03501980c8060d5c09d04c8130091ac0cba09d04c8130091bc0ad054827c13a0990470213b583f81f0081038c4406002d015008003a01a0067c83781a80cd04f827413208e0426af07001c40da06603000b6000fd07c83901a80cb06482f2e804440dc05e01f00c005e029010007c02200e002554056828013a09404200ec03e01b0026af2aa03801a80c9050026410806002a00dc03e01700273f07f03e010207d038ca00f204901800a404c011fd06682b414009d04a5d01b80d605b01f00ec06002f00d003a000fc07c03d41c80e106802835885f810007f03701900bc05401b80bfb01980bc05802b414809c0480213781a80c9056828013e09d04c82381098d015c09003880c6f808003e81e40e206b01dd782b415209d045f56381997c1c80b005782a413207903881a40c9b40c905482801320949d02e807c03b01900b403a00bd605e02d80f807803b015007c02c00eeac70303f81e40e204d01800b40540118e01f409a03b00f807402374017409c04800ec05e02d010007c023dac1fc0fc07c02065007902480dc05e029008dd01f40d603e01d80c806002d01255409604a007603701800b40520110024001fa0d906482ec13a099048e34057027807e037c6c0b605701fc07e03bba03d01b807c03b01800bc05401a0075d02000fa07403781ac07c03b0196b032e83c416e0ad0548266f008003f81e40e806701c00a6f012805f02e016e0b204001e40e804901b00c0052011,0x168e167916581636162115ff15ea15c815a61584156f153214f614c4141d13831303126911dc11aa1161112f10e61090105110050fa20f630eff0e8f0e360dd20d2b0cab0bf70bab0b540b0b0a8e0a2a09aa093a08bd087e082707eb0751070806a4062805a8055104d10492043b03cb034b02e702a8025c01df016f011600b20000)) else (if page < 18 then (0x35412baa0c9f506ad380dc05e028012808c00eed06e8337741a20cddd06af7832fc41de0afef047de011007f10288047f81bc05fc40de02ff105882befc1620afb10578246fc16e0afb905bef8347fc1c20dfc9058028013209104740017c0b0050708284133c20a104ec041e20e1e106f03701b00d0f10708347841a20918083f41c3c20a1048f082f81780b805840017c0bc05c02c2000be05e02e014142099048dc8267fc1e20efff07782be020ff07ec041fe0f1ff05f82bffc17e0b7ff05f827e020ff070c041fe0bfff05f82ee020ff07cd0827c1337e0b704fdf82bc13f4209f048f0828413f7e0bb04ff4832411312085b105782a6c4152091f105882a6e41537e0bb057df82ec16f7a0bbe906c8327a41920c7,0x8ba08a50890087b0824080207e007cb07b60794077f075f073e071d06fc06da06b806960674065f064a062805df05af058d056b0548050c04ea04c804a504830447040a03cd03ab039603740352032f030c02ea02c802a602830260023e021b01f901d701b501930171014f012d011800f600d400b2009d007b0059004400220000) else (0x1c20bb05782a67413209604450827c0c001c00c50818003c01c00c58827813002c0140078031ac0b604bb604b005e7023801f581340973409600bca005e7063821e5410bb409a04be506afa83979410ba40cb4408f7c0a3bc0bfbc0ce02ffe06f033ff03781af781ac05fb40ba04dba051026ec832418f0105f8286fc17a0a18082fc17b0105c8287481240132005a104e82668413a091bc03e00ff804401ffc0be01f8083f41e30107e83e6fc1720a1b905882869410b0105e82c6f41620a1fd05ede8277c41620918083c41630105f82c6fc1720b1bf0588286fc17a0b1f905cc041f20e18083e41e3dc0de068032818c08ecd064e80175419b34093c80d40660320109b20d5,0x835080607d7079b075f070906e806c706a6068506640650062e061905f805e305ce05b905a50591057d056905480527050604e504c404a30481045e043c041903f603d503c403a2038003600341032002fd02da02b802960281025e023c0227021201f001cd01aa018801660144012f010c00e900a0008b007a0065005100150000))) else (if page < 21 then (if page < 20 then (0x10007e83e81e80cd05e7e83d41980c8042720330190095eac70303881b40cc02dcc064027813801e00e66032013809800e00635017c09f04e8213541780a004e826a7c11e084fd07c83a01b1fe0f107603a01c3e20e10488216000e106f03541a1c20df06a7883901a80d10427f03e81e80f204d01f00f006ffc0fa07a03c817007c03c01bff03e81e409a03b01bfc033019009803c0063f01c00cc06401f00c19209d04c825bb584040f8078eac70303881bc0c97004001c40dc04d01800b6dc06fb00c905482741333a09a04c8233ab1c0c1c807f03781924c0f341a005e0285f02ec1520a0048f882f81780b80505f02a413a0918002f81780b8048f6033415a0a904eff83e41c80d405f74108081f80e4070bb01df883bc1c92208f0426e0274134099ff06f8353fc1de0e4cc064027012001c00878833415a0aa04640015a0a90504001f20f607282e36013a0990447f03e81d00e206c01d807f9419b0005f02f016e0a0e5064f7839015f5e08f0425f80fe076037016c07c03bf405d82dc148094cd064f602b415208cdf06a027e020a803e01e00c00288082600f00700300062020ae03c01c00c002e8002ec13e099e105f02b41530007082f8176099,0xdfd0db30d770d480cfc0cb30c6a0c2e0bf20bd00ba10b650b360af90ad70a9b0a3909d7098f094608fd08ce089c085d080607f107b50786073a06fb06bf06830654061705db059f0560054b0529050704d804b60494044b040f03df03a20373031e030902cc02b702950273021c01e001cb019c017a013000e6009c006c003d0000) else (0x6ae072f883b01d00d005802bf1a02fc06c02ecc06402601200180086482e01600a9053029358817c0a801fdd807f02f81525003801800a404c005db0668274132091cbe04c0245fa2e883b015402c0146e027413208cc6857e09b04b82500b605702a010806e01f00e0061c80be05782a410955005e00f0024001c20de06c035813b000708350192099940194070030014809b4419a0ad054c001f20e106682839017c0af0568213fc1f20e406f035015fc80be05782a814c084e800e003881bc0c8060bf01fc0f406e02b80f806f74014201c00c5d20508078038018ba00a100f00635701300917e04001fc0fa06e02d80fb801500a103000a003c018aa811002480c004001d008e3405880b8059ac0cba04c02444006002d010004400b550220050018008002200c9701fc06e02f01480465c06e01f00dc05e029008eaf07001fc0be054aa80110078013a01bb40fe06f0327883ac1b80cd04675638185f810007f03e81900bc03e01dc400600200088030011c08d5e07f02f8152f81700af04e8246bf03601700a004c825001792085cd042df810007f03e81ac0bc03eee06f0340194097043ec032413a099048f0035413806000e4001e20ec06802c015f000788394161ab810b700a004c825810b0007883a01a80b00424001c20de06c0334141ab80cbfe0f1070835720150090044821b901bc0d0065031815e084ca04d,0x10030feb0fa20f700f270ede0eac0e7a0e300df40dcf0d830d540cad0c710c3f0bf50bb80b6e0b3f0b020ac60a7d0a3409e80991095f092008ee08c90872081c07c30791075f071506bc0672061b05dc05aa056b052f04af0465042603ea0391037c0367031002c7028b024f020501d501bd0181013700ed00d500a6006a00140000)) else (if page < 22 then (0x3fc1f20e406f035016f3400bac0cba0e5f107603a01c80d40580212000f9072835c171700b0054829810bee0d70500264129b40d404f82741320860426a02f814009f04c8213901a80b00548280123fa0db05d8274133d58e0606f03200bfab1c0caa812e03200f805e02d01480132f8157581974aa811001800a4040011ff07d03d81c80d405f72035013a09a04c8258109ca0bc05802b4155920b805802b41520a6d6065d03700ec06e02f01680a7ab1c0cd6065d0b802000e206e01800b79f84041c207e03e65f0660322b01500a5d5056028013a090d5e11e07003500a803e010007c02c00ef907883b81d80e8057ff838415e0918002f017003f010c001fc0fd07a037c1b80bafe07d03d01e40b003e01beec02d015b841aa09f8003841aa0a0fa04d01800b404001d008803a2004d018008003a0110076c03201500a004c82501200848002c013a0998003e41e80c905002641299a09d04d0267c41c20dc06c0247fc1fa0b705065f042e5f032eb00428197ab1c0c2e00e404001e40e206e02680c2000bc054828012397c1cb97c1abac0cba071028eb032e81575819740cbac0cba005d6065d042eb032e8357541780ac0500274120084c680b605702a010007f03c817802dab816c06e02600f806002f014809001dac0cba0cc06479033812407c03701800bc01dab80a2011d5c0d5d5c055d5c005,0xfc60f7d0f690f440eee0eb10e750e390de30d9a0d510d150cd60c560c3e0bd80b8f0b390afd0ab40a4e09ce098f096a0948090c088c0843081407d70780072b070606e406b4065205fb05980568051104e204a60477045f0447042203a20365034d0335030302de02b90294026f024a01f40181010100cf006d0048003000180000) else (0x5d007f835013a08400f7d02f81760af04d022fb01600ad05202332e83800d40660305f805880b00517004001c40ca030ba00d405f028010801e00e4001fe0fa077035017da00b005002741220860427202ec15e0ad0425f810007f03e81d807c03baa812e03901b80c803e01b80c005e02d00244009a030016808002200ed6211e02a00ec06e02000f803b6013a09904b6b82f81700b7059029afd174416202c0147163581977fc1d60e406b82ec16fe00e004801c00a3ca0bc05c02c81297003c81c40dc04d01800b7e81b80d603b01b80c005e00e8003f81f40dc05e01d80dc035dc0d406802f814009f0426b032e82c0140099048f882ec1700a004fdf810007f03c817806e02faa814803401600920110050012aa02000fa07903881b809a0290088023a01b00d0064826410fdc0d706803281700a004c825011d2e03f80f806002f015003a000f105e02a41410007882e015a0a0fe07803800de060e106482a413a099fd07082e01600a08002f01700af0506a82f014009d04665f03881472f85c00fe07d0388140061fa0f906883275885f81a808003f81f40c805401f5682a411e0848002b4132091d6255408f02100a803e01b808003e004d6217e072035010007f03c81900a803ecbe06a03370835813a09404664827c13a099043c780fe03b00f8074023ac0cba07f03e81e40dc03b01bc001e20e406a02a41097809a03e01d80c003e01d008df02e015e0ad0505e02e814009e04e8217e41e20e906a0330109f20e406f034019a0b005682a411c08bf907883b81c80d006682c2000ff07e83901a80becbe005d840d4d625d004f021001e004,0x12bf1273122a11ee11af117d114010e7109d1047100b0fb40f270ed00e6a0e3b0df20db30d8e0d450d090ccd0c760c140bb10b5b0b0f0ad30a7c0a160996094d08dd08860849080c07d007940758071b06df06ba0661063205bf0590056004e00460043b03ff03c30379031302c90267022b01e20199011c00c6007c0064004c0000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x2aa007c01e004e406a03401600a004c8247901a80d005802801320910476a02dc13e0910426a02ec16e0a004e8267501760b704e82675016e0a004f8213fc1a809f04c8238109ac0cba1000708266000ff072035016f0007883b81ca0d0ba40a10480078030010ba00b704a022003c018ff07e83e41dc0eb06b8353fc1fa0de05dfe83e41e20e105dfe83c41dc0e40648246f01740b005702b410b97410a065de051d4057827c13a084ee06f02c015e0a004f8213501760a004f82136c14009d04a02336014009904a023411574814209000e0060021c80e106a0344109fe0e405782b4109c80b705802bc109ba0da04e82641110007083501920a004ef883901c20d405782a41099741980c8032e6032013805500e66032013801c002eb0066032000bc08d860e002f807f5784781c00d402a00f805e01f00d005a20030010004401c005ba00d8050027812803700beb103f817c0a9e20ec07402bc123dac20207e03e7f03c01980c803f01c3c01c00cc06401c00c1e20e406a027412208e0427203501a00b0050027412208eda0648274132091fe07e03681760b704d7203501a20910425d82dc160021c6c5d105882a005c025c6c5d105880b8059abc23c0e002a00f807602000f807401de20b605702a410bac4aa812e037019007c03701800bc0092e03700f806002f014801e5c06e01f00c005e02a008e5d0728157c41c20cc0640246000fd07d0394179fa0fa078833413b9741e0070035019b2e83f81f80f0070018007c030,0x114a111810c2105f10230fda0f9e0f620f190eda0e9d0e600e140dc80d720d430d070cbe0c750c500c3c0c000baa0b6e0b320ae90a9d0a610a2509e909ad0963090d08db089f0863083107f20772072806cf069d0661062f05e6059d054704e404a8045f042303f403a8036902e902ad022d01d6017f015a011e00e100a500660000) else (0x6e8358137c00cc06401800ab9741c0051008e5d06603200abe00cc0640144023ab81980c8e406a03341960be05b821006dfa0db05e02ec16e09d01d7d02ec16e09aba00bb0470078039bc0bc05d827c13bfa0dd04e82641113a0990478212bc10a03fc6c554057027801e004c6855409702b81580a803f80f801c004e006603200ca060f006603200e0065c6c5f905d829812c036ed66b032e84001f20ef03e01e39f84041e207e03e7f03801980c803f01835803940abaa085ff07e83c01c80af0425e010007903401540714009d04d02172416e0a604c823810fca0b805802a414dfa0f90750362aa01b80bc03e01800bc04001f0070034013740134099016804401bf80e006a03301780a004e8250119fa0e106f03501980bc04ee362e883b817603a01700b3581978ba208e01d00b8059dac1920b803f81f00ee037fd07c83c41d80c98003f41e80e606e02f2aa04400a0030013808003a0110076603201740b604f01fc07ffc0e0066032013c05f9d01fc0b603c01d80dc03f8d01760af0520230059c80d4058028013a091b0050024410bfa0f105f02e0161a80bc05682741320910425b828013e0990475d005b823803c018de04f826812c08eb705782a411d0007883901a00af04f8212000f1076034015f0007c83901c20d405002139015e0a904f8212e8035017c08400f0063c41c80e1057827ff41c80e106a02801095e0a804f82441090007f83901a80bbe406f835013a0990427f83e41c80e106a02beaa005c014009,0x114b112910ed10bb1089104d10280fc50f6f0f400f010ec50e890e5a0e380dec0d6c0d300cf40ca80c420c030bba0b950b800b370aed0abe0a750a390a0a097d093108c1086b081207b90760072406da0667061105c80571052504dc04ad0471041b03df03a00364033502de02a1024a020e01c20186013d010100c4007b00320000)) else (if page < 26 then (0x1c80d405782b4140091e406a02bc1520a0048f703901760b00578238109f20e405f02ec16e0af0530213fc1fa0e4070835015f8d8ba212e05702b015003e01d80dc061d58e065fa2aa04b81580a803200f806002f0026b12fd04b81580a804f019007c03001780132e02e816c0ae05602a007c038018005bc01c0051008eaf07f038013805f02a00735799742fc0e407002000fe07903201800a803e01dc001fa0e507002f0139ac0cba0f10708378133bc0d4057827c132084cba17007002000e206001800a72e8330190005cc064024003e00fd600cc064014402300070834013a099cd050026412208c0455c00f20710358134061b0c1fc0f007002780e005ffe07801bc05fe00e0037818005f9741e20d10306b032e838419009d04c821ac015a0a004e82477c1a80be05e02ec1700b7cbe17004001f40e206401865d2aa047810a03e010007c03a004980428130090018cba17004282000f207103700c35783800be05400fc780bc03e017808003e01aeac7032fd155025c0ac054019007c0300178038009974aa812e07001b80c806001f00c005e02d0076b032e9550220030010006c02e0118003e41920a004c8250123e80b205682a4129b80bc050027410bac0cba0e106602dc13a099f007001c00d40660304001fe0e4070835014009d0424001fe0ee06f02ec16f0007f03e81e40b003e01d80df541700a004c825b841920b704e82671a02d815c0a803700f8070030012007c01197025c0ba05b02b81580a801f00c32e83800be01fd5e11e070015007602f010007c03b7e81e20b101600a3a01bb4aa812e037019007c03b01800bc0099742fc0fe07e03c01c808003801b807d9742fc0fc07c03501980c804001fc0dc03ed6065d0b803f01f008003881b8061dacd6065d0b803f01f008003881b8061ac0cba0f905b82a414009d04ceb032e838416e0af0500274133c80cb05d02c015e0ac0548213c41c80cd05782b414009e04e8250109aa0ba04f0274123ac0cba0e104f8274132084,0x16f116a8165f160915a6155d14dd144313b61336130712ae120711bd1171112810c21090105410150fd80f8f0f450eec0ebd0e810e4f0df60dba0d640d0b0c980c5c0bf60bb70b600ab90a1f09ac0955091908dd0884083b07d7078d072a06ee06b2062505b20580050d04ce044103c1033402c1024101db01750112009500590000) else (0x1c20af04f8274109ac0cba0f107702f814009f8003c413e099048dd00478210038018aa811e03f80f806e02000f80740220048003f41f20f10740390132084d406382d814009f04e826011c084f907883b81c20d405802132e84781c003e017808003e01acba554097039407c03b01800bfb51abc2fc08003f81900a803e01de5d2aa04401980c8018008003a0110074001fe0fd07c83c41c80d404e8212000fd07c83681ae09d04ce5d0428130091ac010a04c0247283800c004c0246362fc84b81a80bb03700f806002f014807c01d974aa811004280c0052020008fe835019209f04e82641097401fa09d04602200319741aa051008fe83c41c80e106a02c0109fa0f107203841a809d8003fc1f40d405f02bff41c20de06a02f013b0007083341337e01fa0af01600a0031e20e406a02ec15a0a904c8212000f106a02b4109c80de06a03401760b70578274109fe0f107203781a80bbe406f03501a00be05d82dc15e09d04200e806de20e405d82bc1092e03880f806002f013003a000f106a03401600a90427f83c41ca0afd5e0fe04f01bc05e01ed505c02a01400990487e83e41abb68d5e0ff07d03901a80be05b81580a97c0bc05d82dc15409aed617007e03e00e202d014f6a357997425c03e01800bc05a029011007ff415e0ad0548266aa02f81760b7056821003e01d00d80132e955023c08501f008003e01daa811002800c005202000e8047801aa0600260123811ac0cba160070020004001d008c781c00d505c026411003e010007c01d5502740f107203341740ad054821007c03c01d80dc03a004e505c02d81600ae054f5638199742e00cc06402000fa07103200c2000f106a034015e0a90425f025808003e81d009a03001680a71b155025c0ae04f01b807c03b01800bc00c004eac7032aa04b80c803e01d80c005e004d5e17e072038010007f03e81900c005401f6af07f01bc0c802fd860fe070017c03f9741fc05f00feaf0bf038010007f03c81900c005e01f00dfb599741fc07d01f00f0076037010007c03a00e,0x1765172916d01693165415d41570150014aa144413de136b12eb127a122311f111bf118310e91083102d0fe10faf0f590f100ec60e7d0e4d0e010d9e0d610cf10ca80c110bd50b7e0b270af80aac0a630a4109c10978091f0892085607d60770070a06ce065b05dd051c04d3044603ef037e02e4026401d7019801590127009a0000))) else (if page < 29 then (if page < 28 then (0x1c80e106a02c013a091cbe5fa2e885c01c20d006482c015a09904001f40e206ee060e404001fc0e407103201780a002f00f8047b81c80e106a02b414009d04c8213ab1c0c2e00ff07203841a80be03881b80a0030d6265f0b802000f207103700c3f41520a004f8274132084ba00e406a02c012201e00e65f0708350160099048f0835017c09f04c8212e904001c80e106a027813809004200872f84001fa0f907203841bc0d005b823b5883f01c80af04802100f207103401900a805001f00c405bd58e0665f07203781a00b005782b015208403c81c40d2064d6255408f02100fe05401b808003e004d6265f0be04b010007d03c81c40d2030016e5f2aa04bc10806e02f00c004001100765f08f82e816c08003e81e407c03b01bf903380f807003001780a404800ee060e404001fc0fa079032017809a03e01dc001fe0fc07c03c41c80e106a03401900ba04c0212fc15502200ac0540140040011cba55406603200fa07903700f805e02d01480132e955023c0e001f00dc05e02000f8074009f20ee07203501a00bb05b827c11c084eac703097019006e03001780a8023f00e006a03341760a90500274132084d6065d2e804001fa0f107703340a003801680a402200ef107203781a80ad054827c13a084e407083741a80a90500274132084f907703901a80d004e82641220848003901c20de06a0280132084d620f1070835014007f03e81e40c805402480f00600290120047c41c80d405f028013e084cbe0f107082800f9dc0e406f03501a00c805f02e016e0b205702a011c084cbe12f03e81e406002f01680a72f9550220030010007402397c16c07d03c80f807603701800bc01dd58e5a5fa2e895502580d405f02ec16e0ae05602a013208403e80e805e01d0027d02680b4052020008803b2e95501c006e03000f805e02d01000472f9550220030014808003e0110026b032e84001fa0f107702c3581974aa811001780b4040011f906682ec1500a004e8264120084d6265f2aa053822008403f81780a003001000472f955029c11004201b80bc030010004401c004bf45d108003c41a80d004200c405e011cba17e07e021010007f03c81b80c805e01f7e83c41c80d404f8274132084d6065d07e83c41c80d404f8274133f20ee05782b415209d0427403811abc2fc0d404001fc0f206402a00fb2e85c01f00e504001c4061ac0cba55408800c005a020008dc0100079038819c0a0030ba00e106a02ec108011007eb032e85c010007903881ac061f00e005c0280132085cba554088021406002000e80475017c09f04e8264109dc0e105802bc13e084e1057827c132084,0x1df51dac1cf81c5e1bee1b541aee1a981a3f19f319aa192a18aa17e9172816a8161b159b151b14ac141f137a1314127a11ed117010fd10800fcc0f5c0eec0e7c0e180d4a0cf40cb50c040b9e0b450ac509c3096e08ee087b082207bc074c06b206180598050b04a8043503df035202f90293023c01e3017d013400ce0085003c0000) else (0xfd07c82f81700b0d6065d2aa044006002000e804401d9742e00fe07c03800e206e030014006002fcba0fe03881bf5819741e00e105802b415209f04c8213841a80b005782b41520990427203781a00be05b02c015e084ed66b032e83f81f80f803700ec06f8d01700a001b00b80597e41aa0b7058021005dfe0e105b82c0141ac410007f03e81e40e206e02800f0060029aa80ba037014007c03b01b80bc05201d008ea02ec16c0b005702b41520990430213b595501fc0fc07c021010006e01f00dc05e01f00e8044009aa0b60500278133dac1fc0fc04001b807602f010007c03a00ed605d02aa044017409e037014007c0300178074023dac2fc0fe07e03e010808003700bc03faa0bf05b82b41400990487f83841780b804fea02dc14009f04cdb828013e099042ff83841780b705076b07f03901c20d4050026010807103700ec06e02c00d0060021ac4c6c554070827813009103880b80580180086362e882dc14002e0166af08083801740b603f81b80c806002f015007c03b01b807c03bac0cba0b004c8246e884041c80b104200b8058028c6c5f92e882e016e0a001700b2aa03841a809f04c01c405e02c00c00438413e0980428060021ac01c20d404c00b0030010e004c82440c002c0145fa07203841a809801600600217e81c20a004c00b005001800870835414009801600a0030010bf40e106a028013209101600a3e41c20a004c00b0030010bf00e10160060021ac4bf655408003fc06002f010007e000fd07c83d01dc0e006f033413a08eaa807102f014007c02f010007c02200e00400135019a0a9050027c13a0990427303901bc0d0065032015e0a90500274132084afc55407c83341760b805002741320840026a032415a0a9050027813a0990426e036013406002f016808403e00c005e5d2aa038010007903881b80c005e02801240600290120038009974aa817107001c40c003b01680a40220048003f81e40e806e03400f806e01f8003f81f20c906382dbb81c80e106a02b413a0990427e03e41c00d405e02a014009d04c8240118084cbe17e04001fc07602ff907703901bc0cd05e02c015a0a904702131a035015c0ad0500264122071018ea82e015a09f04e8267ab1c0c2e00e404001f40f207102800c32f83f41c80de06802c015e0ad054823810997c1f00f007703901bc0d005e02dc1600ad054826012008e0427203841bc0d006682c015e0ad0548274109c80de06a03401600af05682a4132084,0x1c2c1bf01b7d1af01abe1a3e19db1978190518b9186d183117a41717169a15d9159d1510146913e913931357131b12df12a311d5113b10ef10210fe20f7c0f160e960e4d0df40dab0d450cdf0c7c0c160bc00b810b0e0a9009f6099308fc086f07ff078306b5062805b8056e050b04740428039e032b02e2026201d50107007d0000)) else (if page < 30 then (0x35819741fe0fc070835015faa0b0057828013c099e105d82e01600afd6065d04f026405c01e00865d0bc03c01740b105402000fe07d03c81c006002e01680435899741fc0fc07c02000e205e01f00c005b9741fc0fc07c03c01aa08001f00c3f81c00ba03000fc05e01fbe05d82c80fe07d03881b80a003c01800bc05a0110067f03801aa09e03000fc05fc00d505d027c13206001f80bf801aa0ba04f018007e02fbf20e105f02ec13e03a01b7f035413c09801f80bc031fe0e104f027013003f0178063fc1c80e105d027813003f0178063fc1c80e104c00fc05e01f00c65e05d02d80fe03f017f082c415809c04c00fc05e02200c0043f816c09e04c00fc05e018fe05d027812003f0178042aa03801aa0a004f0270132091037018007c03c01800bc05b55013c09804802140dc03e01800bc05a01d00c003b2e95501e00e407082c013e09901f00dc06002f016d54070835014209803700f806002f0168074030010cb855405d02d80dc06402800f806002f0168074023f20e105d827e5c0d405d82e016e06e01f00c005e011e4070835016209f04c82132f8384140081038d5409702d815009803700f806002f016806001dfe0e4070835017755025c0ba05402600dc03e01800bc05a0180077f83901c20d405bf203841a80bb05b829014009c04c65c2aa02e816c0a803700f806002f0168076aa03801aa0b6050026412206e03000f806002fcba55407f03e01e00d404280f806e030017d5409703800dc06001f00c005e02d014803b2e95501e00e0040018007c03001780b6aa032815409a047021005a01d006ff8384176099cba12f07f03f01f00f0042020006002f00ff202bc15a03fba20e406a82c015a02e0146362fc83841780b001b00bb58997caa80d401f00c003e01d008ff027813003f01b80bc031fe0e1058027f5885f81fc0f806a01c40c805401f65e2fc838417c0bc04f80e806dfc0d4050027c13007e01d0063f81a80a004f826007e03b0178063f813c09801f80ec05e018ff07082d813e09801b0062aa03c01c00b104f82640e206002800b80591e07f03800c003e01d807c03a011ff07802e01600af05682701215500fe07903901c40dc06402f01500a003e01d80c0053ac0cba5d008f01fc0bc037010007c03a011bf008804001c40dc05001f00c005e02c014003aaa01fc0dc05e02800c005e01f00e8044009fe0bc05c02c0141d58e066b032e85c00fe07d03881b80a0030,0x1bd61b7d1b341af81a9f19de195118de188817d71781171e16c8166f161915b6154614e31497141a13c4136e12ad1206115f10b810110fe20f640f0e0ecf0e350df90d5f0d230cb30c260b8c0aff0a7209f2097f095008c30894083b07e2076f071906ea0677061105ae053e04e80492040503940331027d01f0015600c9008d0000) else (0xeac7033581abccba55407c03901c00de06a02fc1620ae05682a013a09904a024010807903881b80c806002a014006002f016004001c004cba101078038017e07103000c005e00eaa80f007002fc15c09c04c81c40c00300160072000f907a032417e0b705002672e84041f20f007002fc0c0030aa80f005f02b813207103000c0031ab82e00f8070027413208003881800a003001780b7b599702020f807003501700ae03e01c40c005e02800f806002d008dc01c008003c81c40dc066030014006002dcb80d4057027813a09901f807fb49970aa80fc07c038015209d04c82000e206002800f806002f01680472e85f02f00fc07c03c01c80e005f0274132090038818005bda4d5c17007e03e013a09904001c406002f016ea82b013a099e005f027013206000f0070031f80f9072038015a0a805002741320900427c038017c0b7056828013a099cba5f807e83901c00b1057027813a09904001fc0f207103000c0058011d6065d2fc155016209d04c82000fa07903881b8058011ed60ff072035017c07caa80f007082640e20600180063901c20be0578274133fc0f8072038417c0bc05d82dc15e09c04c8213b583f81f80f804001c40dc03f01800b40539741fc0fc07c02e813c09c04802000e203e01b80700219701c80e106a02b015209d04c81b806002fcb80e4070835017e0b7056027413206e01800bc01d9701c80d405f82dc1660ac04e826410806e01800bc01dac41fc0fc07c039010808003880f806002f008f082fc13a099048823afc03941780b801600a3901c20bf05702b413a09904770835415a099cb80f007082f815c09904701b805801c008f08274132085ed66b032e83f81f80f804001c40bc03e0187f83901c20d405f8267589974aa80fe07e03e01e00e403880f806002f016ff03e41c2099e066b107c03901c20d405f82b814008404001fc0e206e02800c005dac0cba5f92bf155025c0e106a033013a09903700c005e01f007554078018003a018e005802b813206001700431a026410a02e0086ae31a026405c010ff07e83c01c00af04e6b032e82bc132091cba0fe078038015e099038818007c030016f6b07f03f41f20ee072035019a09904765d07f03e01c007103000f806002ded66b032e83f81fa0f905f82b8152099fe07c038017e0ae038818007c03001700b79415e0a904c0240109c80e106a02f81600af0425f806a02801320280085f805880a0021600a004c0214030010,0x1bf81a4019c0192618c2185c17e91742166715dc1576148e13cd1333130412a1121711b410cc10180fcc0f660f1d0e860df90d450cb80c110b5d0ac30a7a0a2e09cb099c090f08e00853080a076307340659058b054c04f604b70478042f03f0036302e3027001f00166011d00c7007b00490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1977 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6208 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x40000000000000000000080000000000000000000180000000000000000000200000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100001140100000800261002211001002024011001100000001900000014010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6209 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6209 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6209 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6209 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6209 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6209 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6209 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6209 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6209 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6209 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6209 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6209 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6209 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6209 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6209 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6209 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6209 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6209 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6209 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6209 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6209 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6209 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6209 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6209 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6209 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6209 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6209 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6209 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6209 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<6209 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 57, refAt (1920+i.val)<6209 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1977) : refAt i<6209 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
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
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
      · by_cases he19_21 : i<1344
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
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6209, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1977) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6209, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1977
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x351021cc007408730573021cc152c08730659021cc16440873035902ae40ea60c3e03a981ec80ea607ba03a981f080ea607ca03a981f480ea6087a03a9820880ea60ace03a9854e80ea6058e03a9837780ea611ca03a980cf80ea6059203a9878780ea616aa03a983aa80ea6115a03a9851e80ea613f203a9854480ae2074f0f6701d3c067c074f0f4901d3c159c074f0f1f01d3c3db4074f092101d3c24ec074f039101d3c0e9c0753051b01d4c0bf4075303e101d4c2bec07530a9301d4c2a5407530a9d01d4c3084075303a9021cc2ad4087309a7021cc3a44087304390272c067409cb03bf0272c20dc09cb0ab30545410e60ace043981f5810e607ce043981f1810e60842043981ec810e60c420439855a810e60a36043981f0810e607ca043981f4810e6087a04398208810e60a8604398490810e605fa04398549810e6152a04398610810e6040a0439857d810e6064a0439821c8139609ca065b81948196e10960f4e8272c159c09cb051b0272c0f8409cb093b0272c0e4409cb08370272c2a2c09cb09d70272c061409cb031f0272c0c9409cb0c9b0272c2a5c09cb09210272c2a4c09cb0a950272c308409cb02050272c28c409cb0afb0272c301409cb0be30272c05dc09cb031b0272c335409cb083f0272c02dc097104398192810e60ace0439828d810e607c20439854c810e6064604398377810e607ca043981f4810e6087a04398208810e613a6043982a1810e612420439817e810e615260439854a810e6184204398102810e607d6043981f3810e607c604398210810e6064e043983a383d3207530f69036a40e9e1e3e03a787a480e9e1ece03a787b680e9e072203a7849d80e9e124203a7845c80e9e11ca03a7873d80e9e07c203a781ee80e9e0a4a03a7856e80e9e156a03a7859280e9e134e03a7843380e9e16ee03a7870580e9e11d603a7809c80e9e027e03a780ce80e9e077e03a7841b80e9e156603a7848180e9e112603a78634832ba033b039100cec24ec033b0f6f07a9404fe033e013f85ab804fe134a013f80ce804fe038a013f809f80e9e0bd203a7828e80e9e06c206c6809cc2c9402730e0b009cc24ec027309a7009cc2ad4027303e1009cc239402730391009cc24840273019f009cc22e402730d89009cc1d640273013901d3c0e9c075309fd01d4c240c075307ff01d4c2f14075303b901d4c2d5c07530b8701d4c0e9407530149027240e9e127603a7845c80e9e1b1203a781f080e9e072203a783fe80e9e13ae03a782f480e9e0a3a03a780c280e9e1a7603a7838180e9e00da03a7839e80e9e0aa603a7857580e9e0ed60654809cc24ec027308b9009cc362402730c67009cc382c027303e1009cc239402730391009cc24840273019f009cc30fc0273013901d3c044c074f065b01d3c0edc074f03b901d3c266c074f096101d3c123c074f047101d3c2f14074f03a501d3c0e9c075303a9021cc128408730439048641d661c160759847281d6607220759849d81d66033e0759845c81d6613220759808c81d6615620759838a81d6617a2075980be81d66140a075981c181d661992075982f481d660eb20f71805183dc6014a03328664c227c19930887021b404e609be0139849d804e61172013986c4804e6072201398490804e6187e01398481804e602720cc983fe8332613ae0cc981cf833260bd20cc9828e83326030a0cc980ce833261a760cc983818332600da006885e2c24ec178b08b905e2c3624178b03e105e2c0f74178b03d905e2c0e44178b092105e2c067c178b08ad05e2c2294178b0b7f05e2c1bd4178b051d05e2c0e7c178b070305e2c063c178b013905e2c327c178b07f905e2c2f44178b017d05e242b760a4a0add81ec82b7607220add849d82b7612420add80cf82b7611720add80e682b7612360add866482b760c4a0add867682b761c160add836a82b76125e0add87b782b761d0e0add843a82b7616ae0add856e83dc6028e06c887b7c24841edf0a1f07b7c21e4187d0e8781ec83a1e0a4a0e87849d83a1e19920e87831283a1e11d60e87847283a1e07220e87863383a1e180a0e8787a983a1e03260e8783b383a1e1d0e0f6f848183dbe02220f6f852d83dbe16160654836ac24ec0dab091b036ac33240dab0e0b036ac229c0dab0391036ac24840dab08b9036ac36240dab049f036ac20dc0dab0e59036ac240c0dab0875036ac2d5c0dab0add036ac051c0da90e59849d8396612360e598664839661c160e5984538396607220e5986ac839660ffa0e598252839660aa60e598575839660ed606548705c24ec1c1708b90705c382c1cb30e590730439ee07220e7b849d839ee0ace0e7b857d839ee152e0e7b8549839ee152a0e7b8531839ee1ede0e7b855a839ee0c560e7b8437839ee10e60e7b873d83dc61ea60f7181df83dc6106e0f7185598240a1cf70567073dc2a5c1cf70a63073dc3dbc1cf70ab5073dc18ac1cf70873073dc0f941cf703e9073dc10f41cf70411073dc11941cf70683073dc1bbc1cf70a9d073dc2a541cf70a93073dc2a641cf70afb073dc23941cf70391073dc24ec1cf7019f073dc1d4c1cf70f71073dc3dcc1cf70837073dc240c1cf70401073dc1ff41cf70651073dc02f41cf70e7b07bac335402ed06518531819460a9e0651831480bca02ef056700bbc2bec02ef09ad00bbc2a6402ef03e500bbc0fa402ef043d00bbc104402ef040900bbc150c02ef068300bbc1bbc02ef0a9300bbc2a5402ef0c0500bbc0e4402ef093b00bbc2de402ef03fd00bbc06dc02ef01770328c19441eeb0af3024943dce07ca0f7381f483dce087a0f73820883dce08ca0f7383a983dce0a860f73834183dce0dde0f73847283dce0ace0f7383a383dce07e20f7385c083dce10c60f4c87b8c0f941ee303e907b8c10f41ee3041107b8c11941ee3075307b8c18ac1ee3087307b8c21bc1ee3068307b8c1bbc1ee3056707b8c2a4c1ee30afb07b8c2a541ee30c0507b8c2a5c1ee30a6307b8c2a741ee30a9907b8c2a6c1ee308e507b8c0e441ee1) (ReplayFast.packedGroup 3 0x573862c815ce117205738491815ce0e02057381df815ce15f605738786815ce0e9a0573837982a2a0abb08b902aec248c0abb086b02aec071c0abb03d902aec0f740abb03e102aec072c0abb0c5902aec1c040abb03bf02aec2a540abb0afb02aec0fac0abb03e702aec0f8c0abb088f02aec26cc0abb04e502aec2a2c0abb0f6b02aec1e6c0abb01b9038c413960de60f10821cc187c087303d9021cc0f74087303e1021cc0f94087303e9021cc159c08730a97021cc2a6408730a9b021cc0abc087308e5021cc0b1c08730197021cc067c087303eb021cc0f9c087302cb021cc2e040873036f021cc22ac087308ad021cc2294087307d5021cc0a7c087302b9021cc0af40873001f021cc2d4c0873))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x439854c810e6152e04398758810e607d204398531810e6039a0439821e810e6196e04398208810e6017a04398027810e600a204398036810e600ea043982a1810e607520439821c815760aba065980c6819661176065986d6807b20abb03d902aec0f740abb03e102aec15cc0abb092302aec22e40abb086b02aec15740d15057380e3815ce0396) (ReplayFast.packedGroup 1 0x43980cb810e6033e043982b3810e60ab60439830f810e6142e04398157810e607b204398472810e607ba043981f0810e607ca))))
def a0 : List (Nat × Nat) := [(156,0xcb810007c03c01c00bf05702b413a099038818006002f014807003000e), (159,0x18d02000f907282fc1780b805702a012806e01800bc05200e), (187,0xcba10007f83f41f00e004e82640d4060), (206,0x1f80f907203801a80ad0540274132090), (467,0x55407802b813207103000c0058018), (468,0xb803e01c00bf04e01c40c003001780b403800e), (540,0x2aa03c01c00bf057027013207103000c005a01c), (626,0x1dac1fa0f907703901bc0d406682fc13208e), (697,0x1dacd6065d08003f41f20d405f82b8152099), (808,0xeac7032aa04b81c00b605401b80c806001f00c005e004), (874,0x10107c03c01c00bf05702b413a099), (1506,0xcb80ff07c03d01c00d405f82c415c0ad054027413206e03000c0038018), (1636,0xda05f82dc13608a), (1797,0x1aa0bf0568274132090), (1836,0x10107e832417e0ae0568274132084), (1859,0x5f807e03e41c80e006a02c013a09904202000e205001f00c005e02c), (1975,0x3f01c00d40500274128085)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4be80a4c1c7c029303e100a4c0f74029303d900a4c1874029303d700a4c065c02930f5700a4c24ec029308b900a4c133402930b8d00a4c183c02930ec900a4c00e402930e2300a4c147402930a8100a4c25ac0293003103224046e032e011b87ab8046e0722011b849d8046e1242011b84c88046e02b2011b83b38046e187e011b84d18046e0a46011b80c08046e02fa011b87598046e009204be808bc24ec022f0391008bc065c022f0f57008bc3dbc022f08e5008bc2484022f019f008bc060c022f0f05008bc3acc022f0051008bc02cc022f099b008bc267c022f0c3f008bc2764022f0181008bc02bc022f036f02f5402ce072200b3849d802ce184e00b3832c802ce123600b384d6802ce196600b38481802ce0d8a00b38537802ce022e00b3837c802ce19ae00b3827781292013303e1004cc0f74013303d9004cc23ac01330937004cc157401330625004cc307401330c6d004cc37c4013306f505ab4022e1e92008b87b38022e074e008b878f8022e0872008b80dd8022e07c2008b81ee8022e07b2008b84728022e032e008b87ab8022e0722008b849d8022e1242008b845c8022e1b12008b82aa8022e0b26008b855a8022e0236008b824d8022e0c4a008b86f98022e19da008b83108022e0116009982e88026616ae009980a482e1a011701970045c3d5c011703e10045c0f74011703d90045c24ec011708b90045c3624011705e30045c239401170b030045c067c011705f50045c147c011707cd0045c0d9c0117004d0045c02f4011700510045c01d40117008b004cc141c0133062f004cc1bbc013300990059c180c016704110059c2edc0167043d0059c0fa40167065b0059c12e4016706bb0059c0614016703550059c2d8c016709d70059c1324016705f30059c06b4016705190059c02cc168d065b80c38196e003e065b84d88196e02ba04048301c23940c07019f0301c11940c0705430301c1d4c0c07084b0301c1d540c0708ad0301c27e40c07051d0301c0d440fa10099847280266095e00998258802661eca0099842280266087a0099804c8180e0822060381fa8150a0ba3093b02e8c22e40ba30d8902e8c0e440ba30aeb02e8c372c0ba3082304814046e156a011b80cb8046e1eae011b81f08046e07ba011b81ec8046e1276011b845c8046e1b12011b82f18046e0722011b84908046e033e011b82b38046e0306011b84478046e0d12011b87818046e15a2011b87598046e00a2011b82e88046e13fa011b84818046e0e2a011b85dc8046e073e011b85c38046e0236060383a88180e0392060380a48180e1396060380168180e0a3e060380c381f120ba30ab502e8c223c0ba3039102e8c24ec0ba30a1902e8c2e840ba3080f02e8c2f440ba3018103b04164e032e059387ab8164e0376059381f08164e07ba059381ec8164e12760593845c8164e1b12059382f18164e0396059384728164e1606059380cf8164e039a059384538164e1236059382c9817460c4a05d18676817460ba2060382918180e1be6060383108180e1a0e060387b18180e0a86060382088180e087a060383908180e1412060385408180e1eca060383768180e017a060383918180e171a0603801c814da0ba308e502e8c3acc0ba300bd02e8c12bc0ba305d10301c21141ec9059380cb8164e1eae059381ec8164e0bc6059386338164e11ca0593849d8164e0ace059380c18164e0e8a059386138164e11aa059383448164e1e0a059380d38164e036a0593853f8164e18a60593862a8164e1d660593821e8164e0d06059385198164e0b260603805e8180e08220603837781f3a0bc708b902f1c23ac0bc7093702f1c18940bc7062102f1c1a5c0bc706870578415561e3e055587a4815561ece055581d38155608720555849d815561172055586c48155618ce055580dd8155607c2055581ee8155607b2055580cb81556033e0555824981556156a055582ae815560bc60555824d815560c4a05558676815560c060555853f81556087a055582aa8196e0822065b83718196e0a86065b83a383d720c0701970301c3d5c0c07019f0301c1f9c0c0704df0301c1b8c0c070f5d0301c1d1c0c0705430301c10440c07043d0301c180c0cb7083b032dc0fdc0cb7010b01a54180e07c2060381ee8180e11ca060381c88180e1242060380cb8180e033e0603845c8180e115a060384528180e0a3a0603828f8180e0f9a0603837a8180e06ce060381a88180e0d76060380288180e073e060380c38180e031e0603855881fb20bc7093b02f1c22e40bc70d8902f1c0f840bc703dd02f1c23940bc7019702f1c3d5c0bc7039102f1c24840bc7019f02f1c060c0bc7088f02f1c3c0c0bc70ad102f1c0d3c0bc70eb302f1c02f40bc7004f02f1c34ac0bc7054302f1c10440bc7043d02f1c29fc0bc707e702f1c137c0bc706e302f1c0e7c0bc70f5902f1c3cec0bc706f502f1c14740bc708a502f1c1eac0bc7083b01a34157607c2055d81ee8157607b2055d847581576126e055d8531815761e06055d860e8157618da055d848481576127a055d80c981982092708a7024f406ee11ca01bb80cb806ee1eae01bb80cf806ee0ace01bb81f2806ee15f601bb854c806ee152e01bb854a806ee1d6201bb81f4806ee14c601bb80e6806ee087a01bb865b806ee156a01bb8208806ee017a01bb82a1806ee0aba01bb80e3806ee02e201bb80e5806ee0ae601bb862c806ee0cb2068a80b8c0f9402e303e900b8c10f402e3041100b8c150c02e3068300b8c1bbc02e30ab500b8c159c02e30afb00b8c3d5c02e30a9500b8c301402e30a9d00b8c2a6402e3039100b8c24ec02e3092100b8c067c02e303eb00b8c2e0402e303f100b8c229402e309ad00b8c171402e3065900b8c126c02e3076700b8c0fe402e3009b00b8c2de402e305e300b8c06ec02e301710249c180c0925065985ce8370a0abb03e502aec0fa40abb043d02aec10440abb054302aec11940abb01cd02aec159c0abb0a9d02aec3c3c0abb075302aec1d1c0abb017702aec029c0ea9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x117804c8045e022e03af831280ebe19da03af808d80ebe029203af863a80ebe18be03af823880ebe187e03af82bf80ebe13b203af848180ebe177203af821e80ebe0d0603af80c080ebe08d203af81c380ebe091203af81d780f0e015e03c381db80f0e077203c3820880f0e0dde03c381c180f0e074a03c382a680f0e078604a1802881286121a04a1824181286094205558452817d20293071f00a4c0f84029303dd00a4c0f640293061d00a4c0f5c0293019700a4c3d5c0293093b00a4c2484029308b900a4c2ac40293018700a4c05240aab004902aac01d40aab050702aac388c0aab051f02aac0d9c0aab06bb02aac1ee40aab035502aac14740aab05d702aac06040e61050784848141e127a) (ReplayFast.packedGroup 2 0x27f03dd009fc0e44027f093b009fc2484027f08b9009fc060c027f00b3009fc2a8c027f013f07824045e0116011787a48045e1ece011781d38045e1e3e0117821c8045e0376011781f08045e07ba011781ec8045e11ca011780cb8045e1eae011781c88045e1276011784908045e033e011782b38045e1172011787b78045e18ce))))
def a1 : List (Nat × Nat) := [(69,0xaa80f807802b813207103000c005e018), (76,0x65c2aa03501780b805702b012808e017807003000f), (89,0xf9072035017e0ae04e8264122084), (139,0xaa80fc07802b813207103000c005e018), (141,0x5f82aa03f01f20e0064827413206e030014007c03001780b402200e), (159,0xc6810007c835017e0ae04e826412208403700c005e00e), (164,0xcb855407c838019a0ae04e826410806e030014007c03001780b402200e), (184,0x32e85c02000fc07c83c01c00bf05702b013a09903881b80c0030), (585,0x2020fc07c03c01c00bf), (643,0x220050018004401c005), (744,0xfd07c03901c00d405d82a413a099), (812,0x7c83b81c80d404e8264122084), (813,0x3761b0c1fa09d04c80ec03e01b)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30b828e80c2e0f96030b800280c2e1446030b825f80c2e0db6030b80be81c52059304af0164c182c059304b10164c2dd4059300a70164c1d4c0593009d029b4000603320001845c8000612460001849d800061666000180e68000611660001851280006162200018434800061122000186c480006159e0001857780006022e0001859c80006132e000182b38000607d6000181f38000607c6000181f280006152e0001854e800061e26000181f480006087a00018341800060822000183778000608ca0001856b800060ea60001838e80006017200018164800060002030b818580c360a46030d816a80c36010e030d804080c360846030d85fa8105a061700b90185c159c06170a970185c0fac061703e70185c0d3c061700a30185c0d9406170e1b0185c174c061704c50185c105c061703f90185c05f406170aeb0185c1b6c1345000181ee800060e760001829180006069e000180518000606ca0001831c800060ba600018262800060322000181fc800060002030b862480f12059305670164c3be4059300870164c02040593045f0164c2fd404110117849d8045e159e0117859c8045e0ace011781868045e04020117851f8045e05da0117816b8045e0622011786768045e07c2011786708045e01460117864d8045e07ca0117854d8045e1532011780808045e07d20117808b80b26010e02c9804080b26060202c985fa80c12022f030b008bc24ec022f071f008bc156c022f043b008bc340c022f0305008bc2fdc0601010b82b38042e07d6010b81f38042e0c3e010b81638042e0592010b878b8042e07b2010b859c8042e059a010b81ee8042e07c2010b81f28042e1536010b854c8042e153a010b878a8042e07d2010b86758042e03da010b80858045e033e011784448045e1e260117820b8045e0556011787458045e1a4e02a48085c187c021703d90085c0f74021703e10085c0f94021703e90085c10f4021704110085c159c02170a970085c28c402170a9d0085c2a5402170afb0085c042c022f02c7008bc1bbc022f03eb008bc0f9c022f03e3008bc0f7c022f0a65008bc295c022f02a5008bc191c022f02ab008bc028c022f0365008bc3874022f0639008bc28f4022f0191008bc2074022f01950529402fe011600bf87a4802fe1e3e00bf805f8045e033e011784578045e11c2011782498045e17020117855a8045e07c20117830f8045e07ba03d8805fc022c017f0199005fc3d24017f08b9005fc3c7c017f00bf008bc2484022f093b008bc2894022f0b33008bc21a4022f0d89008bc2c44022f0acf008bc0734022f049f008bc2244022f0997008bc22d4022f0117021cc0c3c087303e1021cc0f7408730857021cc0f6408730523021cc33b408730b73021cc24d4087303c3021cc02d408730d2b021cc2dd4087304390238c150c08e30a510238c104408e307210376410e6095e04398305810e6015e034681e1c24ec07870acf01e1c22e407870d8901e1c0e440787092101e1c0ebc0787017f01e1c0014078704bf01e1c05f40787071501e1c264407870469061f40ebe0a0e03af81f080ebe07ba03af81ec80ebe072203af849d80ebe124203af845c80ebe07f603af82b280ebe097e03af80c080ebe188203af83fc80ebe187e03af81c780ebe11ea03af85a0831fa074f04af01d3c182c074f00af01fb40c3e0ace030f81f280c3e15f6030f854c80c3e07d2030f821e80c3e0d06030f820880c3e0dde030f84e980c3e15ae030f806c80c3e01de0f5a808bc22e4022f093b008bc3624022f0391008bc159c022f030d008bc0c3c022f0201008bc28fc022f02ed008bc0c2c022f0381008bc0f84022f00a3008bc0d94022f0ce1008bc1bbc022f03e5008bc2a64022f00d9008bc0fa4022f04c1008bc10f4022f01ad008bc1044022f09a3008bc2adc022f09d3008bc05f4022f01a1008bc2d14147900bf82b3802fe07d600bf81f3802fe07c600bf81ef802fe0c3e00bf8163802fe1eaa00bf8164802fe059600bf81ec802fe0dde00bf8086802fe07ba00bf81f0802fe07ca00bf857d802fe153200bf854b802fe152a00bf854e802fe1e2a00bf864d802fe07d200bf8532802fe17fe00bf852b802fe03da00bf821e802fe054a00bf8323802fe055600bf8208802fe014600bf81b7802fe13a600bf83da802fe1c3a0a3c8045c3d24011705670045c0fac011703e70045c0f8c01170f1f0045c1c7c01170f670045c067c011703a70045c065c011704390045c24ec011703910045c3d5c0117008b005fc146c017f0323005fc1084017f03e1005fc1bbc017f03d9005fc0f94017f0afb005fc2a64017f0a97005fc2a54017f061d005fc0fa4017f03d7005fc10f4017f0411005fc150c017f09d3005fc02fc022f0f69008bc02cc022f0ab5008bc0814022f049b008bc28c4022f0c8b008bc15cc022f0767008bc0c5c022f0b81008bc05c4022f0a8b008bc2294022f0b7f008bc02dc022f00c1008bc2ac4022f031b008bc1b44022f0c9b008bc061c022f066b008bc1d6c097100bf82b3802fe0a3600bf81f0802fe153200bf8191802fe0dde00bf81f2802fe07d200bf821e802fe082200bf84e9802fe153a00bf854a802fe153600bf81f5802fe07ce00bf81f1802fe084200bf81ec802fe032e00bf87ab802fe033e00bf8785802fe064a00bf8453802fe115a00bf8452802fe16fe00bf818b802fe063600bf8368802fe06ce00bf808b802fe02ee00bf8053802fe007a00bf83aa802fe017e03af806080ebe0f3e03af83398152a022f0367008bc0c5c022f0325008bc146c022f03e1008bc0f94022f03e9008bc10f4022f0411008bc150c022f0567008bc2a74022f0a99008bc2bec022f0323008bc1bbc022f0327008bc1d1c022f00af008bc3824022f00bf008bc0364022f00ef008bc1ac40eb9008b81d38022e032e008b878f8022e1e92008b87b38022e0872008b87ab8022e1242008b80458045e022e03af81df80ebe125e03af80dd80ebe02ba03af83ef826c20377092f00ddc35940dd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xce88000c3d24000300bf0000c022c000308b90000c248c00030f1f0000c042c0003093b0000c2ccc000308b30000c2ce4000301cd0000c3624000303910000c066400030a250000c2c44000308690000c2b3c000308910000c2bbc000301170000c0004059303e10164c0f74059308570164c0f64059305230164c33b405930b730164c24d4059302c90186c02d4061b00b90186c02ec061b05070186c0c2c061b051f0186c1e5c061b08110186c0fec061b05650186c1474061b03830186c12fc061b01810186c3104061b07f90186c355c061b0c7f0186c1e541409030b828380c2e0e3e030b81ee80c2e07b2030b830e80c2e07ae030b81a780c2e0722030b849d80c2e1172030b85fb80c2e15d6) (ReplayFast.packedGroup 2 0x45e07ca011781f48045e0ace0117854d8045e1172011784918045e1276011785998045e11660117821e8045e0822011782328045e0e3a011785198045e0d06011783778045e153a0117854c8045e07220117837a8045e16ae011780e68045e07d6011781f38045e1a4e0117841b8045e0d6e011782008045e082e011785528045e0202))))
def a2 : List (Nat × Nat) := [(0,0x55407c03c017c0990388180060018), (69,0x2aa03c015c0990388180060018), (95,0x55407e03e01e00990388180060018), (133,0x2aa03f41f00f007002bc138099038818006001c), (139,0x19741fa0e005d02d815e0ad04e82640f2071037018007c030), (221,0x1fa0f906d035013a099), (389,0x6342aa04a02200fd07c03801a80bb04e82640a003001680a402200e), (391,0xcba0fc07c03c01c00be04e8264120080038818006002d), (467,0x1da42e00fc07c02000e206e02800c005a029), (471,0x32e15502200fc07703801a809d04c823810805001800b405201c00c004401c00a), (481,0x32e15502200fc07c03b81c00ac04e826412008e02800c005a02900e006002200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e70045c0f8c011708b90045c0ab40117008b005bc067c016f091b005bc324c016f00f9005bc040c016f04cd005bc1c1c016f0191005bc0afc016f0887005bc108c016f056d005bc16e4016f0adb01604022e055a008b84368022e0af6008b830f8022e07b2008b81ee8022e07c2008b854b8022e14c6008b81678022e0dde008b81ff8022e07ca008b81f48022e087a008b854c8022e17de008b84548022e05a6008b85178022e1222008b80e68022e152a008b85498022e11a2008b81f58022e07ce008b81f18022e07be008b845c8022e10d2008b86f68022e16be008b81508022e0112008b87558022e192a008b86ae80afa000308b90000c3c7c00030f490000c159c0003008b0000c0004016f00b70060c248c01830d310060c0efc0183092f0060c1c0401830b330060c29340183093b0060c0f6401830f170060c339c018303dd0060c2664018303e10060c0f9401830a950060c0fa4018309970060c10f4018304110060c150c01830f110060c2a2c018301590060c2cac018308430060c11ec018308810501402de000200b78045802de033200b787a4802de117200b7878f802de0e3e00b78052802de124200b7849d802de072200b78599802de039a00b78451802de167200b7805f802de032e00b787ab802de160600b787b7802de17ae00b78085802de033e00b7846e802de111200b78470802de1ed200b7837a802de0a3e00b781f0802de16ae00b781ee802de14f600b78613802de07b200b7830e802de0c4a00b78310802de07ae00b78676802de126a00b78683802de014e00b7805b80306016a00c1805c80306017600c18060805fe0a0e017f8408805fe061a017f8291805fe030e017f83b3805fe156209028053c12bc014f0b750053c2744014f00af0053c029c02ff033b00bfc214c02ff099100bfc158c0669010b805f8042e032e010b87ab8042e1276010b81c88042e1ede010b85eb8042e1172010b84908042e1666010b84518042e1672010b80e68042e0332010b85128042e10d2010b84488042e1c26010b80c08042e0216017f81f0805fe07ba017f842b805fe07b2017f8291805fe19da017f85b9805fe126a017f804e805fe016a017f805d805fe097e017f80be805fe0aca017f84d1805fe02fe02cb83cb80b2e0dee02cb823480b2e0a92051e804ec12bc013b04b1004ec2dd4013b00af004ec029c013b009d04294042e032e010b87ab8042e1672010b849d8042e0ace010b81f58042e07ce010b81f18042e07ca010b854e8042e1702010b81f48042e087a010b83418042e0822010b83778042e08ca010b82a18042e15ae010b838e8042e07e2010b805d8042e01de010b80578042e06de010b82ee8042e0bd6010b81af8042e0a46010b816a8042e0b82010b80438042e05ea010b85fb8108a017f08b9005fc2484017f093b005fc2ccc017f08a3005fc0e44017f00bf0085c2274021708dd0085c2224021708e10085c3da402170e610085c1bd4021707690085c0f8402170b570085c0f74021709990085c309c021705250085c365c033900bf81c8802fe127600bf8490802fe033200bf82b3802fe07d600bf81f3802fe07c600bf81ef802fe117200bf8512802fe162200bf8434802fe159e00bf820f802fe062200bf851f802fe1ede00bf85b9802fe07c200bf85c0802fe010e00bf8040802fe060200bf85fa80c12014b061f0052c0f64014b03dd0052c0f84014b00a5005fc067c017f08af05c040296059600a5830f8029607b200a581ee8029607c200a5803580296055600a581b7802960ace00a5854c80296058e00a583778029607ca00a581f480296087a00a582088029613a600a5878a8029603da00a5854e80296152a00a5857d80296142e00a581f58029607ce00a581f18029607be00a587aa80296137600a5853280296059a00a585c080296054a00a58323802961d0200a5808480296010e00a58040802960f8200a5805c80296057200a5815e80296147a00a5867c80296014a00bf80c8814fa00d705670035c2a5400d70afb0035c2f2400d70ea905c0400060116000180cc800061e920001845c800061e3e0001838f80006017e000184918000602160001849d800060722000186c4800061666000180e68000611660001859c800060002006b80cf801ae113a006b846e801ae1112006b8470801ae1cc2006b837a801ae1606006b85ab801ae184e006b803580cce1e26033381f080cce0a3e033381ee80cce14f6033381ec80cce0c3a0333831280cce0c42033381eb80cce19da0333849a80cce1a0e0333816480cce016e0333805a80cce01720333805d80cce01820333828380cce10220333829180cce061a033380c380cce13620333855880cce02ba033384118240a061b03510186c19ac061b075b025c40b26095e02c985ba80b2613a202c9805380b26022e02c9828580b26067202c982b180b2613220332808bc363c1ec1006b878f801ae1e92006b8045801ae017e006b8085801ae1276006b8000801ae113a006b846e801ae1cc2006b8470801ae0722006b845c801ae1246006b8444801ae0dea006b85ab801ae184e006b8581801ae033e006b8599801ae1166006b859c801ae039a006b86c4801ae0332006b808b801ae07c2006b828f801ae07ba006b8737801ae07b2006b86a4801ae0a4a006b81a8801ae0c4a006b8310801ae0e66006b841b801ae19da006b849a801ae1a0e006b8481801ae0342006b84eb801ae030a006b8384801ae0a86006b8208801ae087a006b832d801ae1412006b8428801ae0972006b803580b26016e02c9803380b260c1602c9825880b26088a02c981bc8142a022f0391008bc22e4022f0923008bc1bd4022f0b57008bc24ec022f0b33008bc22cc022f01cd008bc159c022f071f008bc156c022f03e5008bc2a6c022f0a99008bc2a74022f03e9008bc10f4022f0683008bc1044022f06ef008bc1194022f0753008bc1c74022f0a33008bc045c059303010164c0c1405930d030164c10ec059301010164c362c087d) (ReplayFast.packedGroup 3 0x3e50045c0fa40117043d0045c15ec01170a990045c2fbc011708a90045c0b4c01170a2f0045c2444011701cd0045c2a5401170a930045c2bec011708d10045c0fac011703e70045c0f8c011702b10045c022c018300b70060c0a8401830e550060c37b401830ec70060c108c0183019f0768402de0af600b7854b802de14c600b7854a802de011200b78755802de095a00b78391802de00720b828045c15ec0117061f0045c0f64011703dd0045c0f8401170a970045c0ac401170a630045c0b3c011706ef0045c0ffc011703e50045c0fa40117043d0045c2a6401170bef0045c22a4011702d30045c28bc0117044d0045c1e1c011709110045c1a14011701cd0045c2bec011702d10045c0fac0117))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc183778030607fe00c1830f8030607b200c181ee8030607c200c181f28030607d200c1821e803060af600c1854c8030605a600c1851780306089a00c183c3803060e4e00c181f58030607ce00c181f180306055a00c185cb80306187200c18436803061ce20ea48045c0b3c011706ef0045c0ffc0117061f0045c0f64011703dd0045c0f840117) (ReplayFast.packedGroup 0 0x306059e))))
def a3 : List (Nat × Nat) := [(0,0x15501e00990388180060018), (53,0x32e83f01e00e005782b40c0030), (69,0xaa80fc078038415c09c04c81c006001c), (78,0x5c01f80e004001c40dc06002800c005a029), (82,0x7e03e41e00e0057827013207103000c0038018), (83,0x5c01f80e004001c40dc06002800c005a011), (91,0xcba55407f03f01f00f004001fc0e006e01800bc05a01f), (95,0x3f01f20f007002bc13a09903000c005801c), (96,0x3f81f80f8078038413808e03800b805801c), (139,0x2e00e004001e40e206e030014006002d), (356,0x5c01f00e004001c40dc06002800c005a011), (390,0x57e09d047817405e01f00ec06e02d00f806801c004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x199008fc0e44023f0921008fc2344023f08b9008fc047c02ff03e100bfc0f7402ff0e6f00bfc28fc02ff052500bfc273c02ff0efb00bfc3bf402ff06f500bfc2d5c02ff0999070a4047e0182011f87928047e1e5a011f84688047e0af6011f81f28047e15f6011f854c8047e16ba011f85498047e1912011f81f48047e1e8e011f84cc8047e07de011f821e8047e0f0a011f84448047e1bf2011f82d18047e0d0a011f82db8047e060e011f81818047e145e0b16804cc022c013300c1004cc3cb401330c67004cc0e4401330921004cc2344013308b9004cc1c7c0133055b004cc05fc01330197004cc3d5c013302a7004cc0f84013303dd004cc146c013303d9004cc334401330099008fc1874023f03d7008fc0b74023f02e1008fc047c05b302d90172c1bd405cb01cd0172c205c05cb0ca10172c352c05cb06cb063a40b8607c202e181ee80b8607b202e180cf80b861b0a02e187af82dca05b30197016cc0f8405b3051b016cc030405b30cd1016cc0b7405b3011f016cc183c05b306f5016cc03e405b102dd87ab80b76072202dd849080b76117202dd85ab80b7609be02dd879f80b7615a2039e816cc030405b303e1016cc146c05b30cd1016cc0f7405b303d9016cc3d5c05b30f2d016cc319c05b30391016cc248405b308d1016cc22e405b30ca1016cc307405b30e5b016cc1b2c05b30a7f016cc31d405b30f3f016cc3cf405b3057d016cc126c10d1011f80608047e0a36011f86688047e07ba011f81ec8047e032e011f87ab8047e1e5a011f86338047e0722011f84688047e0af6011f831a8047e18da011f83f28047e0b52011f828e8047e0dd2011f80a88047e16c6011f84d18047e023e02d980be80b660caa02d9827780b660a8e02d982b580b66030202d9808a80b66059602d9859b80b6618ea02d9862e80b66177202d9863b80b660a8a02d9833d80b66009204be8165c1474059703dd0165c148c0597034f0165c0d84193d02a780cb80a9e1eae02a7806080a9e1e5a02a782bd80a9e07d602a781f380a9e07c602a785ae80a9e152e02a785f780a9e190202a781f780a9e18c602a780e680a9e0b6e02a7815380b2e05ba02cb816080b2e00fe02cb804280b2e05ca02cb83f280b82058303e50160c0fa4058307850160c10f40583057b0160c2a6405830b5d0160c0fbc058305b70160c28bc05830a970160c2bec05830c930160c03e4058304ad0160c1c8c0583003905c140a9e07ca02a781f480a9e0f0a02a7821e80a9e0af602a7854c80a9e018202a785ae80a9e07de02a782db80a9e145e02a785f780a9e039a02a780cb80a9e1eae02a7805b80a9e013e02a7804380a9e010202a7818c80a9e17ea031c804fc146c013f03e5004fc0fa4013f0635004fc15ec013f0a9b004fc0304013f0b5d004fc0fbc013f05b7004fc289c013f0785004fc10f4013f0a99004fc28bc013f05a3004fc1a14013f0381004fc0dbc013f06cb004fc2fbc013f01cd004fc065c013f0f57004fc3cb4013f0afb004fc2f2c013f09e5004fc0fac013f03e7004fc324c013f0103004fc0414013f02a7004fc105c013f0663004fc1a94013f05c1004fc06c4013f084f004fc157c013f08cb004fc0314013f009f0160c06b4091902a7806080a9e0af602a785ae80a9e07de02a782db80a9e07ca02a781f480a9e153602a7820180a9e0c6a02a783f280a9e0b5202a7818c80a9e080e02a782dc80a9e01ba02a784f0828f202ff008b00bfc030402ff0f2d00bfc319c02ff039100bfc248402ff08d100bfc18d402ff03ed00bfc15ec02ff08b900bfc05fc054f03e10153c0f74054f051b0153c38bc054f05250153c3344054f01830153c1db4054f0f2f0153c067c054f0f330153c266c054f0a7f0153c314c054f0f350153c2ea4054f06cb0153c064c054f0a270153c0fc4054f03f50153c205c054f0ab70153c1fc4054f03810153c0d94054f01ad0153c15a4054f01030153c031c09a9017f8060805fe1e5a017f82bd805fe07d6017f81f3805fe07c6017f81ef805fe0c6a017f838f805fe07ca017f857d805fe1536017f854c805fe16ba017f854b805fe1526017f85f7805fe1902017f81f4805fe180a017f85e5805fe07de017f8631805fe039a017f821e805fe0f0a017f82d1805fe0d0a017f82db805fe145e017f8513805fe02ae017f820f805fe0a4a017f817f805fe05b2017f830e805fe0112017f8755805fe07ae017f8790805fe0e0e017f80af805fe1562017f8183805fe1196017f8092805fe02a206e880abc2fbc02af01cd00abc2a4c02af0f2d00abc2bec02af0bcb00abc0f9402af039100abc234402af03eb00abc0f9c02af03e300abc1db402af07e300abc385402af0cad00abc2a2c02af040100abc1d0402af015700bfc275c02ff0b4300bfc061402ff065500bfc2a3c02ff055300bfc105c02ff080b0352403061e5a00c181c880306124200c1846880306117200c18454803061d5a00c1872880306157a00c18654803060dea0b568045c15ec011703eb0045c0f9c011703e30045c187c011702cf0045c1134011702d10045c0f64011706ef0045c1e1c011703dd0045c0ffc011707270045c0f84011703e50045c2a6401170a950045c2fbc011703e90045c2444011708a90045c10f4011702d30045c28bc0117008b0060c0664018309970060c030402ff017f0153c2374054f08890153c108c054f0e71015f405fe032e017f82bd805fe0c3e017f81ec805fe07ba017f81f0805fe152a017f86c0805fe0542017f878a805fe03de017f81f2805fe07d2017f831a805fe1536017f85f7805fe1152017f8169805fe144e017f8167805fe0dde017f81ff805fe087a017f854c805fe145e017f8226805fe0f0e017f8488805fe0d0a017f80e6805fe1526017f857d805fe07d6017f81f3805fe07c6017f81ef805fe0e3e017f82ad805fe14ca017f8783805fe054e017f8323805fe124e017f8085805fe0882017f835e805fe057e017f87a280aea021700f50085c03dc021706770085c1a641479) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb37016cc321c05b30dc5016cc389405b30903016cc1fe405b303bb016cc04ac05b3011503344058e12420163845c8058e11a2016385998058e1e5a016386338058e07220163846e8058e19420163860c8058e144a016387a38058e156e016384cf8058e02c6057e8153c3cb4054f03910153c2344054f08b90153c2224054f097f0153c16a4054f0a250153c3d1c054f06e90153c266c054f0151055b405fe1eae017f84f2805fe0182017f8792805fe1e5a017f81c8805fe1242017f8468805fe1172017f857d805fe1912017f87a3805fe1796017f826f805fe1112017f8470805fe0dea017f81cf805fe15a2017f859b805fe190e017f8665805fe1c4a017f84b48280a023f0f2d008fc3604023f) (ReplayFast.packedGroup 2 0x45c15ec011708b90045c23440117008b004cc248401330391004cc3cb401330c67004cc030401330f25004cc026402c7011f00b1c065c02c70f5700b1c279402c7017f00b1c0a9c02c70163016cc1bd405b30b57016cc3d1c05b30bcb016cc137c05b30999016cc238405b3039f016cc2b4405b3))))
def a4 : List (Nat × Nat) := [(69,0x55407e03c01c209903800c0038018), (79,0x32e83f01f00f007082b813a09903800f805c02d), (96,0x7f838413a099), (133,0xd6065d0bf81f40f203001680a4048011), (143,0x7e03c01c20af04e82640e002c), (171,0xd6065d07c03c01c20ae056827413207f03e81e40dc05e), (191,0x35819741f80e105782b013a099), (352,0x32e95501fc0fc07802000e003e01800bc05a00e), (357,0xc680b605702a00dc03e01800b403e008), (368,0x65c06a02b814009d04c821007e01c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d007bc013c01ef0779007bc1b6c134500e98667803a60c6a00e98208803a6087a00e981f4803a607ca00e981f0803a607ba00e981ec803a6150a00e98581803a6142200e9853f803a6180a00e9849d803a6155a00e985f1803a616fe00e98197803a6066200e9832d803a606a206ba805fc0c84017f0ccf005fc18d4017f0411005fc10f4017f0a7f005fc1f9c017f0727005fc0fa4017f03e5005fc0f84017f0a11005fc2a14017f0c05005fc0e44017f093b005fc248c017f01cb005fc22e4017f0c21005fc20dc017f020f005fc2e9c017f0d59005fc275c017f07fd005fc3884017f0185005fc0cbc017f05e9005fc0bdc017f0363005fc28d4017f006d005fc17f4017f073d005fc30dc017f0be301f94026612460099846880266118a009985f780266157a009981f08026613ca009981ee802661a9a009981ec8187a011700010045c18d4011708b90045c3c7c0117071f0045c022c013302c5004cc104401330343004cc24840133093b004cc0e440133043d004cc0fa401330a11004cc29fc01330a81004cc2a14013303e5004cc301401330b03004cc0f84013303dd004cc0f640133061d004cc0f5c01330099005fc0664017f0ce3005fc2ccc017f0999005fc3c64017f02e7005fc0734017f0183005fc33b4017f0935005fc2edc017f00e9005fc02fc01ef0a55007bc065c01ef0b39007bc0d1401ef0149007bc0cc401ef0441007bc03c401ef00f700b1c058c054f02f70153c2994054f07670153c29ec054f0ba70153c2d44054f018705584058e18ce016383cb80eba0293092100a4c22e40293093b00a4c2ccc0293039100a4c388c0293088900a4c30fc0293057f00a4c11a40293048900a4c0ed4029306cf05be403a6000200e9878f803a6011600e9831a803a6082200e9821e803a6150a00e98508803a6058a00e9853f803a6180a00e9804c803a619c600e98173803a607d200e981f2803a607c200e980cc803a61e3200e9849a803a619da00e980c1803a6133200e98490803a6117200e9849d803a6166600e981ee803a618ce00e981a1803a6068200e9824f803a6092600e985e4803a614ca00e98292803a605ee00e981a7803a6078600e98019803a6008a00e9833b803a60d320850804cc000401330635004cc3c7c0133008b004cc10440133043d004cc0fa4013303e5004cc0f84013303dd004cc0f6401330a85004cc2c0c01330a83004cc2a0401330a7f004cc2844013302c5004cc24ec01330921004cc0d0c013308b9004cc0c84013302e1004cc333c013300990074c02c401d305250074c03a40293018300a4c02cc02930c2700a4c3c0c029309bb00a4c3614029308bd00a4c2dcc029305e500a4c0d1402930cd300a4c0734029300f900a4c291402930a1d00a4c12f40293053b00a4c032c195500e9831a803a6082200e9821e803a607d200e981f2803a607c200e981ee803a6016200e98292803a6150200e98190803a614c600e98667803a6142200e98107803a616b200e980a4803a602360ba68058c1c7c016306350058c10440163043d0058c0fa4016303e50058c0f84016303dd0058c0f640163061d0058c0f5c01630a110058c2a1401630a7f0058c301401630c670058c2a040163093b0058c2484016308b90058c308401630f530058c21cc016303930058c213401630e210058c2e9c016301190058c296c01630e230058c2c2c0c9500998000802660c6a0099878f8026601160099820880266087a009985408026606420099853180266199e00998162802661276009985088026607d2009981f280266150a009981708026614fe009983f3802660e4e00998541802661412009981a180266067e009982ad8026606820099804c802c6032e00b18058803a6068a00e9840b803a614e600e983f8803a601f200e98307803a616d200e985fb80cba016301970058c0d04016303210058c333c016306350058c10440163043d0058c0fa4016303e50058c0f84016303dd0058c0f6401630a850058c2c0c01630a830058c2844016303910058c24ec016309210058c22e401630e830058c2dfc016301630058c0cc4016305f50058c183c016300490058c0144016300750058c0354016306e10058c10140163053b0058c2f44016301810058c1d84016306a10058c175c016306ad0058c1cbc0163088f0058c3c14016303590058c02c401d300e90153c2d64054f06010153c2144054f093f025f4058e0c6a016382088058e087a0163853f8058e135a016381b78058e032e016381a08058e0702016386678058e1422016385428058e180a016385408058e1412016381c88058e1276016384908058e067e016384528058e17ee0163839b8058e065e016380e68058e0cf6016380288058e01da016380b180a9e05ee02a784e080a9e1b9602a7819b80a9e0afe02a7805880a9e0362044280b1c0d3c02c70d1105464026600020099831a802661e3e009980458026608220099821e8026614fe009985428026609be009981a08026606420099866780266058a0099849d802661422009981f48026607ca00998170802660e3e009981f08026607ba009981ec802660c3a009981eb802660fce0099839380266150600998540802661242009981a1802660af6009981f58026607ce009981f180266117200998184802660132016381a28058e093e0163840b8058e14e6016384358058e117a016384d38058e0fe2016385bb8058e01ea0163807c8058e01f6016381b28058e14ce016385c78058e1caa016384438058e1a1e0330804cc0b1401330921004cc18d401330411004cc10f401330a11004cc2a1401330309004cc30840133020f004cc0d0401330381004cc0c8401330ccf004cc24ec013303e9004cc0f94013302e1004cc0f84013303dd004cc22e401330e83004cc2ddc01330873004cc2f14013308bd004cc3d44013301cd004cc0cbc013305e9004cc28d40133004f004cc01b4013300d5004cc03b401330815004cc199c013306b5004cc214401330cab004cc1a541581) (ReplayFast.packedGroup 3 0x6bb0072c12e401cb08090072c0d5401cb01850072c0394024705f30091c2b7c024704050091c048c07f50163831a8058e08220163821e8058e07d2016381f28058e07c2016381ee8058e0a4a016381988058e06ce016382fa8058e0642016381628058e05ee016383b08058e0a22016380c08058e066e016380b081fe201ef057b007bc026401ef02c5007bc0c8401ef093b007bc18d401ef0411007bc10f401ef0a11007bc0fa401ef03e5007bc2a1401ef02e1007bc2a0401ef0a63007bc0d0401ef00bf007bc03a401ef0345007bc0f8401ef03dd007bc149401ef0ccf007bc0f6401ef0c67007bc29fc01ef0c6d007bc2fdc01ef0aeb007bc174401ef032f007bc0b2c01ef0c61007bc0d8c01ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa63005fc333c017f02c5005fc24ec017f0a11005fc0fa4017f03e5005fc2a14017f02e1005fc0f84017f03dd005fc2c0c017f0a83005fc29fc017f0341005fc02fc01cb05250072c03a401cb03450072c29cc01cb00f70072c0cc401cb05f50072c183c01cb004d0072c014401cb01630072c064c01cb0df30072c3c1401cb02e70072c196c01cb) (ReplayFast.packedGroup 1 0x17f0001005fc18d4017f0f1f005fc15ec017f008b005fc0264017f0411005fc10f4017f0a81005fc0c84017f))))
def a5 : List (Nat × Nat) := [(69,0x15501f80f004c8180060018), (76,0x6b007e838413201c), (88,0x15501f80f9078038015c0ad04e82640e0060), (95,0x2aa03e01e00ae04c8180060018), (164,0xafc55407e03e41c00d405d82bc15809d04c8240108004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab00c9c0e54032703db00c9c1034032709c500c9c0f7c0327056b00c9c0f8c032708e900c9c175403270ae500c9c3bbc032700dd00c9c060403270539037d4024e089e009382a18024e0e8e009381fa8024e11ca009382ad8024e01260193876c8064e1e720193871c8064e07be019382978064e07c6019385548064e160a019386fa8064e017a0b908049c113c012705430049c1d1c012703f50049c2394012708db0049c221c012703950049c21a40127009300c9c38e4032703df00c9c0f8c03270df500c9c040403270e5b00c9c07440327086f011c4024e11b6009384e78024e089e009382a18024e07ea009381f88024e0702009381f98024e0e8e009382ba8024e11d20093879c8024e1c12009380448024e01720093806c8024e01de009384bb8024e1002009380518024e06ca009384018024e0f4e0093811e8024e189a009382b88024e0f32009384c88024e0b320093824a8024e0126023e8091c2394024709e50091c233c024709210091c188c024703d90091c0f74024703e10091c22a402470e510091c2f0c024700f70091c06d402470aa10091c267c02470afb0091c13ac024703e30091c337c0247044f0091c15d4024703df0091c298c024705430091c0f6c024703f10091c1d1c02470d150091c02f4024707c90091c18a4024704570091c020c02470c6b02d7403de119e00f78490803de1ca200f78454803de11ca00f78311803de07b200f781ee803de07c200f78760803de195200f780bd803de155600f7854a803de17b600f78587803de14c600f7820b803de089e00f782ba803de1c7e00f78455803de1d2600f78474803de1bee00f7805e81f22017f0623005fc0f64017f03dd005fc0f84017f0a9f005fc2afc017f0abd005fc0f8c017f01cd005fc22a4017f0421005fc3b941de5008b80008022e1e3e008b82d68022e046a008b81ed8022e07be008b81f18022e07ce008b85508022e1556008b85728022e153e008b85978022e07d6008b82278022e0a86008b8045802fe0a5a00bf805f803de180600f7842d803de07e600f780c6803de118600f785d7803de165a00f780e7803de016a00f780618368a017f05ad005fc0f6c017f03df005fc0f8c017f0aab005fc265c017f0aa9005fc08c4017f06ef005fc0f9c017f03eb005fc113c017f09d3005fc150c017f0b2f005fc2a7c017f0aa1005fc08d4017f0233005fc1d1c017f0381005fc37d4017f00d9005fc03bc017f00bf007bc08a401ef036b007bc20a401ef06cd007bc089c01ef0ebd007bc306401ef03f3007bc39a4044100bf82d6802fe07b600bf81ef802fe07c600bf81f3802fe07d600bf8554802fe046200bf8377802fe089e00bf84e9802fe0a8600bf83a3802fe046600bf86fa802fe020200bf854f802fe15ca00bf8555802fe154200bf85b6802fe1d8200bf84bf802fe0a6200bf874e802fe1e8602208045c000401170f1f0045c16b4011703db0045c0f7c011703e30045c0f9c011703eb0045c113c011705430045c2cbc01170b050045c2aa401170aa10045c08d4011702310045c188c011703d90045c0f74011703e10045c298c0117008b005fc2444017f085b005fc0634017f08c3005fc25e4017f0e2d005fc073c017f0d05005fc0fcc017f010906fd4022e0b5a008b81ed8022e07be008b81f18022e1552008b81188022e0dde008b81f38022e07d6008b82278022e13a6008b82a18022e153e008b85558022e1542008b81198022e0e8e008b86fa8022e0202008b805e8022e017e008b81148022e1d82008b8045803de1cb60978805fc16b4017f03db005fc0f7c017f03e3005fc0f9c017f03eb005fc2a7c017f0aa9005fc2a84017f07c9005fc3844017f0227005fc3af4046d008b82d68022e07b6008b81ef8022e07c6008b81f38022e07d6008b82278022e0a86008b854f8022e1556008b85508022e1d82008b85e98022e1cb6021e8000c3c7c0003071f0000c22e4000300010045c18d40117057b0045c022c017f01cb005fc248c017f0099005fc0b14017f0411005fc24ec017f043d005fc0fa4017f0a11005fc29fc017f0a85005fc0f94017f0c67005fc1f9c017f0c05005fc2c0c017f03e1005fc1c9c017f03dd005fc0f64017f061d005fc0f5c017f00e5005fc0d04017f00bf007bc066401ef0ce3007bc2ccc01ef0c4f007bc3c6401ef02e7007bc334c01ef01cd007bc2eac01ef0b39007bc03a401ef00f70091c0cc40247065b0091c058c02470c1900914058e0662016380408058e126a0163831a8058e08220163821e8058e07d2016381f28058e1502016381978058e0f7e016380648058e002a016383ad8058e097a016385608058e000a0163801d8058e12e604fa8091c15ec024700990091c0b14024700e90091c065c024706350091c10440247043d0091c0fa4024703e50091c0f84024701990091c3c64024701830091c29fc024709990091c2a14024700e50091c284402470c670091c0e440247093b0091c22e4024709cf0091c23740247012300b1c264402c7016100b1c31cc02c707ff00b1c1fe402c7087b05a04048e0c6a012382088048e087a012385428048e1422012381c88048e1276012384918048e174e012383ee8048e0f2a06e8807bc0b9c01ef0935007bc33b401ef0635007bc104401ef043d007bc2a1401ef00e5007bc0d0401ef03e9007bc0f9401ef03e1007bc29fc01ef093b007bc2fdc01ef05d1007bc0cbc01ef073b007bc0bdc01ef00c9007bc12f401ef00f1007bc03d4061500e9831a803a6082200e9821e803a6142200e9853f803a6189e00e9859c803a60fce00e98393803a6039600e98491803a6117200e9849d803a6166600e985d5803a6039a00e98542803a6160600e98602803a619c600e98669803a6133200e980cc803a601ca00e981a0803a618ce00e981f4803a607ca00e981c8803a610b200e98184803a6178e00e9867d803a6106e00e983df803a6174e00e980c28275a01cb09230072c0efc01cb092f0072c06ec01cb015d0072c1f7c1361) (ReplayFast.packedGroup 3 0x121820f8048611ca012181ec8048607ba012181f080486191e0121806c804861536012184db80486119e012184908048607ca012181f480486139e0121846d80486110e012181ca80486133a012187648048610d2012183928048610be012180448048616be0121832a8048615aa012180518048606ca012183d3804860c02012180e280486081e01218090805120127008b0049c2484012709e50049c31ac012700010049c048c012708e50049c233c012706230049c0f64012703dd0049c0f840127044b0049c1c7c0127044f0049c150c012703f10049c0fd4012707470049c0fcc012703810049c024c0327036f00c9c3c9c03270f4300c9c067c0327008900c9c3b64032705af00c9c18640327))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1010090c396c024305430090c0fb4024303e50090c0fa4024306c30090c341402430a9d0090c2a640243043d0090c112c024307870090c38f40243041f0090c0484028b0ed900a2c2e34028b0d5d00a2c1334028b07ef00a2c0654028b025300a2c2d7c028b019100a2c19bc028b088b00a2c2b6c1515012181f58048607ce012181f18048607be) (ReplayFast.packedGroup 1 0x90c2484024309e50090c31ac024303eb0090c0f9c024303e30090c0f7c024303db0090c16bc024308e50090c188c024303d90090c0f74024303e10090c323c0243))))
def a6 : List (Nat × Nat) := [(0,0xaa80f004c8180060018), (69,0x55407e03c01c209c0388180060018), (73,0x1ac4aa80fc07c03c01c80e106a02ec10807103000c005e018), (95,0x1f80f807803841aa0ae0500260060018), (114,0xfd07c835013a099), (116,0xfd078038015e09d04c81c00c002c), (123,0x2aa03fc1e00e4070835013a09803880c005e018), (144,0xd6012e07f03f01f00e106a02ec13a09804202000e203001780b003000e), (145,0x55407f83f01f00f0070835013a09803880c005e018), (177,0x2bf03c01c00ba05b02000fe07903801b80c005e016807c034011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12184cb804861796012184cc80486089e012182a18048607ea012181f88048607020121805f8048607e6012183a3804860c46012181ec8048607ba012181f0804861cf2012184f2804860332012182258048616da012184bf804861a860121867d8048601ee012180868048607c6012186fa8048601760121806c8048601de012180908048e1e86012386f08048e0ef6059a8090c08e402430087012b404360e8e010d81ec8043607ba010d81f0804361cf2010d81ef80436172e010d87a18107201ef044f007bc150c01ef0747007bc0fd401ef0623007bc0f6401ef03dd007bc0f8401ef0e79007bc03dc021b03e30086c2aa4021b0ae50086c37d4021b0101074e403de089e00f782a1803de0e8e00f78311803de07b200f781ee803de07c200f781ef803de172e00f781ed803de1dea00f78682816ba017f09e5005fc0664017f08cf005fc188c017f03d9005fc0f74017f03e1005fc22a4017f0ac9005fc22d4017f08af005fc3bfc017f0bc3005fc353c017f08d3005fc11dc017f044f005fc15d4017f01c9005fc1ca4017f0543005fc1204017f0a0b005fc0fc4017f03f5005fc1d1c017f01a7005fc2efc017f0ad3005fc29e4017f0381005fc274c017f03e3005fc1754172d009384678024e1242009381d18024e18a2009384b18024e157e0093855e8024e1662009384f88024e132e009384cc8024e039a009384548024e070a009387798024e086e009387548024e19f60093846f82a42002b008b000ac233c002b0921000ac0004002b0623000ac0f64002b03dd000ac0f84002b0093000ac244c002b0911000ac216c002b0a59000ac22f4002b0abd000ac2f0c002b03e3000ac2efc002b0c79000ac067c002b0a8b000ac1084002b044f000ac15d4002b08e5000ac150c002b03f1000ac0054017f03f3005fc0424017f0baf005fc193c017f0101068a4005611ca001584678005610b6001581f18005607be001581ed8005612220015855e800561786001583118005607b2001581ee8005607c20015852c8005619be00158531800561516001584908005612260015845e80056033e0015863c80056177e001587288005601ee0015872b80056114a001582118005615ee001584d2800560b5e0015820b800561722001585a9800560a2e001580e28005600da001582bc80056002a00bf8018817f20127008b0049c233c012709210049c0004012706230049c0f640127071f0049c156c012700bf0049c2794012700930086c14b4021b02710086c1084021b026d0086c09bc021b03db0086c0e04021b010d0090c0f8c024306ef0090c0f9c02430aa10090c2aac02430aa90090c2b9402430b2f0090c0fac02430bcb0090c057c02430cc50090c113c024308a90090c0404024300d90090c03bc024309d30090c09cc02430e9d0090c3c8c02430baf0090c27cc024305af0090c0204024306bd0090c0994024302630090c236c024303950090c21a4024301210091c02bc0247036f0091c110c024705cd0091c06c4024705e10091c06b411950121846d80486021a0121855480486198a012180778048601b20121805c8048615ca01218555804861542012181c0804860c460121842a804861c8a012180518048606ca012184018048610020121858f8048614da0121834a816620127008b0049c2484012700010049c188c012703d90049c0f74012703e10049c2394012701230049c024c024301b50090c2a840243099b0090c267c02430afb0090c2e2c024303e30090c276c0243044f0090c15d4024303df0090c150c024303db0090c0fc4024307470090c0fcc02430d150090c2ebc024301010090c3a74024308310090c1f5c024305510090c067c02430e9b02d74024e0002009380458024e0246009384728024e119e009384908024e0c46009381ec8024e07ba009381f08024e0126012180908064e02f6019385558064e143e019385108064e152a019385ed8064e161e019385318064e082e0193863c8064e089e019382ba8064e1d2e0193833f8064e01f20e9c8090c048c024308cf0090c188c024303d90090c0f740243012100c9c0fac032703e700c9c105c0327015f00c9c073403270193011dc3a5c1d29019384728064e0c46019381ec8064e07ba019381f08064e191e0193805e8064e07d6019381f38064e07c6019381ef8064e07b60193854b8064e14c60193854c8064e07ca019381f48064e087a019380a28064e0e0e019382d78064e0d86019385f98064e1ce2042280afc2f2c02bf09e500afc233c02bf0bc300afc128c02bf015f0481405161a0a0145854b8051614c60145854c8051611ca014581f28051607d20145821e805161e5601458755805160d8607068090c048c0243044f0090c150c024303f30090c0484028b019f00a2c27cc0249012183118048607b2012181ee8048607c20121879380482024b00890092c01fc047501218227804860a86012183a38048607ea012182ba8048611ca0121879c804861c72012181ef8048607c60121829580486155201218582804861bea0121805e83432012704df0049c00040127008b0049c048c012709e50049c2484012706230049c0f64012703dd0049c0f8401270c6b0049c024c02430aab0090c24a4024309670090c0f8c024309930090c3b6402430eb502114024e13ca009380458024e119e009380008024e179600938049804860242012580e6804961786012582518049602be09028090c2484024309e50090c31ac024303eb0090c0f9c024303e30090c0f7c024303db0090c16bc024306230090c0f64024303dd0090c0f8402430a970090c298c024303e50090c0fa402430a9b0090c100c02430a990090c26dc024301230090c23940243044b0090c1e1c024306e30090c323c02430eab0090c0404024300ef0090c396c024305430090c0484024b07430092c067c024b00890092c3b64024b029d0092c0f1c024b03950092c0e04024b00af0092c0dbc024b04d10092c110c024b01c90092c0dd4024b070d0092c0494080d) (ReplayFast.packedGroup 3 0x121863280486197e012180808324201ef00bf007bc113c01ef0543007bc0fcc01ef0747007bc0fd401ef03f1007bc188c01ef03d9007bc0f7401ef03e1007bc39e401ef0199007bc112c01ef0d7f007bc048401ef00f700c9c067c03270a6500c9c3c1c0327010d00c9c0f8c0327052b00c9c2cbc0327036b00c9c020403270e6902d5403de179600f78227803de0a8600f781f9803de0e8e00f781fa803de07e200f78311803de07b200f781ee803de07c200f7873c803de13ca00f780cc803de01ee019385e38064e0246019385548064e15ca019386fa8064e02020e9c8091c0f74024703e30091c105c024704230091c0dac024700df0091c3294024709df0091c06b4024701b10465404861afe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3e1007bc02fc01ef0e79007bc066401ef0921007bc113c01ef0543007bc0fd401ef0747007bc0fcc01ef0121007bc35fc01ef00f700c9c06d403270aa100c9c266c0327099f00c9c2e2c03270d9300c9c0f8c0327010100c9c0f7c03270e9d00c9c0f6c032705af00c9c02040327008700c9c115c03270ea500c9c25fc02190121850f804861442) (ReplayFast.packedGroup 0 0x7bc188c01ef03d9007bc0f7401ef))))
def a7 : List (Nat × Nat) := [(10,0x55407e03c01c20ae0388180060018), (73,0x65d07e03e01e00e106a82bc13a030), (95,0x1fe0fc07c03841a80af04e82600e2018), (123,0x1ac41f80f8070835015e09d04c01c4060018), (134,0x3b598d8ba20fe07e03e01620a803880fc06002e), (145,0x32f17e41c20de06802e816c08003f81f40f203e), (146,0x2e813c09803f80fc05e018), (162,0x1ac0cba55407f03f01f00f004202000e203e01d80c005e01f), (175,0x2000e4070835013a084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318555800c6155200318572800c6160a003181f5800c6179600318605800c6089e003180c6800c61186003184bc800c6039e003184e9800c614ea003185ff800c60062008f811b8023e0122008f804d8023e0a5a008f84cb8023e015e008f86f48023e044e008f86f18023e004e008f804783682015f05ad0057c0f6c015f03df0057c0f8c015f03e70057c0fac015f044f0057c08c4015f06ef0057c2aa4015f09d30057c150c015f02330057c212c1be9009b84918026e118a009b801f8026e13ca009b86a68026e046e009b82d68026e07b6009b81ef8026e07c6009b81f38026e07d6009b85728026e14ea009b85508026e1556009b86058026e031a009b84618026e039e009b82278026e0462009b83778026e1552009b84e98026e160a009b85ff8026e1bbe009b82a18026e1796009b85978026e1bf6009b80448026e1096009b833e8026e0c52009b81148026e0f6202268048c2c1401230aab0048c02d4012300c306d0400c6124600318462800c6007e003184f2800c61a9a003182d6800c607b6003181ef800c607c600318550800c619ee0030801fc23f4007f0907001fc2af4007f08cf04fa400c6118a00318491800c611ae00318018800fe1a9a003f82d6800fe044a003f81ed800fe07be003f81f1800fe07ce003f8550800fe1556003f81f5800fe1816003f80c6800fe1c5a09788018c0e84006309010018c23f4006309070018c298413e900158000800560c46001581ec8005607ba001581f0800561e3e0015800a800c60ace00318116800c607d60031857d800c615260031854a800c607ce003181f1800c6007e00318018802460842009185eb8024604820091804580246052a009185c08024601020091804380246033e0091813d8024604ee0091867c80246072a00918096802460eea06548045c22bc13750031801f800c6000200318311800c607b2003181ee800c607c20031800a800c60ace0031854a800c6152600318149800c61e3e00318116800c60062008b814a8022e1702008b80cf8022e0112008b84f980902006306230018c0f64006303dd0018c0f84006305670018c2a5c00630a630018c1c7c006303eb0018c0f9c006303e30018c0f7c006303db0018c186c0063040d0018c0f94006303e90018c10f4006304110018c0a3c006306ef0018c2a64006309d30018c2a7400630a930018c2bec006309af0018c26ec00630aff0018c067c006308a50018c22ac006302770018c09ec006302410018c18a400630b530018c326c006300bd0018c01b4006300910018c2de4006305c50018c00c40117009b0045c0de40117037b0045c17f401170a3d0045c23e40117096d03ad400fe002a003f82b3800fe07d6003f81f3800fe07c6003f81ef800fe0002003f8311800fe07b2003f81ee800fe07c2003f81f2800fe07d2003f821e800fe0822003f8147800fe0dde003f854c800fe13a6003f82a1800fe152a003f857d800fe0526003f8148800fe0e8e003f8646800fe0702003f806c800fe01de003f801f8022e0842008b80358022e083e008b80578022e06de008b82688022e0392008b8045802ee170200bb87a1802ee033e00bb85328093a011706230045c0f64011703dd0045c0f84011705670045c2a5401170a930045c2bec011708af0045c2b8401170a650045c0714011707a70127400fe0002003f8311800fe07b2003f81ee800fe07c2003f81f2800fe07d2003f821e800fe002a003f8208800fe0a86003f83a3800fe0522003f82b3800fe152a003f8549800fe1e3e003f8116800fe007e008b85c08022e10ba008b80cf8022e13e60240801fc188c007f03d9001fc0f74007f03e1001fc0f94007f03e9001fc10f4007f0411001fc150c007f0747001fc159c007f028f001fc1bbc007f0a99001fc274c007f0c8d001fc03bc007f0293001fc0a44007f0381001fc2484007f0afb001fc1024007f0a95001fc2a4c007f0a9b001fc1484007f0863001fc067c007f09f3001fc0904007f007d001fc020c007f027b001fc09dc007f08db001fc0e54007f07e9001fc1ba4007f01ab001fc2d6c007f0b61001fc34bc007f06e7001fc04bc007f0595001fc1954007f0725012c400560002001580458005612420015846780056002a003f801f802ee122600bb848882cca007f0199001fc188c007f03d9001fc0f74007f03e1001fc0f94007f03e9001fc10f4007f0093001fc02fc007f0e79001fc03dc007f03eb001fc2bec007f0a99001fc2a5c007f0a95001fc0f9c007f015f001fc0f8c007f01cd001fc0f7c007f0c8f001fc0f6c007f00b9001fc02ec007f0121001fc067c007f0ea9001fc2994007f0f07001fc107c007f0647001fc1074007f08df001fc0434007f05b1001fc1b0c007f003f00c9c105c0327058700c9c1e5c0327045100c9c19240327050f022440486017e012183118048607b2012181ee8048607c20121807b80486152a012186bf8048607d6012181f38048607c6012181ef8048607b6012182d7804861a0a0121873c8048615f6012180af80486039a012186478048601de0121806c8048601760121805c804860202012184cb8048615320121854d80486033201218467804861242012181f28048607d20121821e804860896012183c3804860dc601218795804860d860121801f80486082e012186b580486053a012181e3804860702012181b5804861052012182288048608c601218211804861d4a012187258048618320121846f80486015e012185cc80486083a012182d8804860aae012181b2804860f520a3c801fc188c007f03d9001fc0f74007f03e1001fc0f94007f03e9001fc0d34007f0735001fc0fac007f03e7001fc0f8c007f03df001fc0f6c007f0a95001fc265c007f0afb001fc2f2c007f0999001fc2a5c007f0a99001fc2794007f0199001fc26dc007f0b6d001fc25fc007f0d43001fc33ec007f0c39001fc191c007f041d001fc108c007f08df001fc1434007f05b1001fc1a3c007f053d001fc1f2c007f003f0090c00140905) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f80188007e0822001f81478007e0dde001f82b38007e1532001f84e98007e1526001f854d8007e0806001f857d8007e0812001f854a8007e152e001f81168007e189e001f84d78007e1166001f85f18007e160e001f84d68007e17da001f81348007e04f6001f80cf8007e1156001f813b8007e14c6001f833e8007e0482001f80368007e011e001f81488007e077e001f83488007e0dd2001f828a8007e17ca001f800f8026e106a03fc8047c0d44011f05670047c2a6c011f03e50047c0fa4011f07d10047c1e7c011f0b790047c152c011f001f041a400c6124600318462800c6007e003184f2800c61a9a00318118800c60b5a00318377800c607b6003181ef800c607c6003181f3800c61542) (ReplayFast.packedGroup 2 0x4dc188c013703d9004dc0f74013703e1004dc0f94013703e9004dc159c01370a9b004dc28cc01370a95004dc2a4c01370a97004dc298c01370865004dc067c01370089004dc27cc0481001f80008007e0c46001f81ec8007e07ba001f81f08007e07ca001f81f48007e087a001f878f8007e002a))))
def a8 : List (Nat × Nat) := [(10,0x15501f80f00388180060018), (15,0x15501fe0f00388180060018), (24,0x55407e838413007103000c0038018), (31,0x2000e106a8260038018), (69,0xff07c83901a80af), (71,0x197426c0e005d02d80f206e03000f807603701800bc03e00e), (72,0x65f2aa05c40dc05e018008002200e), (77,0x2aa038013a09804001fc0f207103000c005e018)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29b000fc007c006304210018c35fc006302430018c00c4010f019f0043c0204010f0087004dc09f401370d3f013c400c60c46003181ec800c607ba003181f0800c60af60031854a800c607d6003181f3800c607c600318210800c6132e003181f2800c607d2003183c2800c6087a0031854c800c6053600318517800c615f600318549800c618160031814c800c60702003181ef800c613ca003185e5800c619260031807a800c6020600318082800c60062009b813e8026e0246009b82c68026e11ba009b87258026e1832009b85e38026e147a009b852b8026e04a2009b877b8026e0c8e06768018c188c006303d90018c0f74006303e10018c15ec00630a950018c0fac006303e70018c0f8c006304210018c265c00630afb0018c2664006303df0018c26dc00630b6d0018c25fc00630cfb0018c30ec006302510018c191c006308df0018c042c03b9001f814d8007e0c46001f81ec8007e07ba001f81f08007e0af6001f854a8007e1526001f800f800c6033e00318044800c613e60242800fc188c003f03d9000fc0f74003f03e1000fc15ec003f0a97000fc298c003f03e5000fc0fa4003f0785000fc10f4003f0a99000fc0a6c003f0a2f000fc0fac003f03e7000fc0f8c003f03df000fc2484003f0a95000fc2a4c003f0afb000fc0b04003f0c93000fc096c003f00f9000fc3254003f0b3f000fc1334003f027d000fc0654003f0191000fc31ac003f0243000fc3574003f0251000fc2d7c003f088b000fc0e4c003f066f000fc29dc120500158000800560c46001581ec8005607ba001581f08005607ca001581f480056087a0015878f80056002a001f80e58007e1246001f80188007e0ace001f82088007e045a001f857d8007e1526001f854a8007e0a86001f800f8026e013600a380e38028e122600a381df8028e125e00a383808028e18b200a38051802e6132e00b98715802e6120600b98595802e6108600b98501802e6110200b984a4827b201470f1f0051c0004014700150051c00c40147022d0051c007c0147009b0051c02e4014702950051c09a4014700890051402e6039600b98497802e60c4600b981ec802e607ba00b981f0802e607ca00b981f4802e6087a00b98208802e60a8600b982b3802e6038e00b9862c802e6152600b98489802e6124600b98380802e6077e00b981f5802e607ce00b981f1802e607be00b981ed802e6152a00b9857d802e6045a00b98525802e6048200b984f7802e617e600b986b9802e61c5600b98481802e6165600b984218243201470f1f0051c0004014700150051c00c4014702690051c08b40147001f0051c026c0147092f0051c0efc014709130051c188c014703d90051c0f74014703e10051c0f94014703e90051c159c01470a9b0051c0a5401470a330051c0fac014703e70051c0f8c014703df0051c0a3c014706ef0051c2a5401470a930051c2a5c01470a990051c2bec0147043d0051c1044014709230051c062c014700a3005cc09ec01730d0d005cc03e401730049005cc0144017300b90077c129401df00c30077c107c01df00350077c0d9c01df00d90077c1dfc01df06470077c058401df04d90077c06f4093900d9849780366077e00d98491803660e9200d986198036602c200d980ae80366120600d9805d81ba20187092f0061c0efc018709130061c1824018709030061c129c018701c50061c05cc018704d70061c07240e9500b98311802e607b200b981ee802e607c200b982b3802e6152e00b98531802e607ca00b981f4802e6087a00b98208802e6051e00b98377802e6153200b984e9802e6153a00b9845e802e6137e00b980c6802e603b600b98714802e6188604aa8051c0004014706230051c0f64014703dd0051c0f8401470f1f0051c0054014700310051c159c01470a970051c298c014701cb0051c08b40147001f0051c026c0147092f0051c0f94014703e90051c10f4014704110051c150c014701c70051c3164014703bf0051c244c014703eb0051c0f9c014703e30051c0f7c0147028f0051c1bbc01470a990051c274c01470a950051c2a4c01470afb0051c144c014706e90051c1c4c014700a3005cc221c01730277005cc18a401730049005cc02d40173041f005cc02e4018701db0061c369c0187018d005ec2bec017b0a93005ec2a54017b00b5005ec0efc017b092f005ec144c017b06e9005ec244c017b0923005ec21ac017b068b005ec02ec017b0a8b005ec0584017b09ff005ec1274017b014d005ec21dc088d00bb80a9813e201730913005cc248c0173092f005cc1c04017303bf005cc26cc01730b9d005cc38ac0173090d005cc210c120500b581df802d6125e00b58289802d60dd200b58304802d6095200b58481802d602a60c448051c188c014703d90051c0f74014703e10051c159c01470a970051c298c0147092f0051c244c014703eb0051c0f9c014703e30051c0f7c01470a930051c248c01470e7f0051c22f4014709bf0051c0634014701db0051c36b401470b5f0051c35740147004905714026e052a009b82b38026e07d6009b81f38026e07c6009b81ef8026e0c46009b81ec8026e07ba009b81f08026e07ca009b81f48026e087a009b82088026e051e009b83778026e1532009b84e98026e0a86009b854e8026e152a009b85498026e15f6009b84918026e0522009b84258026e013600a382108028e17ae00a381208028e015e00a380cf8028e1d5200a380408028e010e00a385328028e083e00a383238028e04f600a3813b8028e049e00a3808b8028e11b600a386388028e072a00a38051802d606ca00b5805c802d60dd200b58265802d603220b608057c0f64015f03dd0057c0f84015f05670057c2a54015f03eb0057c0f9c015f03e30057c1084015f09970057c0f94015f03e90057c10f4015f04110057c150c015f084b0057c2a6c015f0a330057c1bbc015f0a990057c274c015f0a9d0057c2bec015f071f0057c156c015f0f0f0057c30e4015f0ce90057c10ec015f01010057c362c087d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f3004dc1c3c013701b1004dc1f0c1195008781c98021e1172008784438021e08be008787328021e0b0a008780dc813d2006303d90018c23440063019b0018c314400630a9f0018c2afc00630f310018c3984006303e30018c39b4006303df0018c015c083d001f84688007e1172001f80cd8007e1152001f846b8007e1d3e001f87358007e11a6001f855e8007e0ed2001f84578007e1b82001f85508007e1a2e001f81f181b5a002b0f1f000ac0004002b0623000ac0f64002b03dd000ac0f84002b0015000fc15ec003f028d000fc08bc003f03eb000fc2bec003f0a93000fc2a54003f08cf000fc0f9c003f0bcb000fc057c003f09e5000fc302c003f03e3000fc0734003f08a9000fc2624003f) (ReplayFast.packedGroup 2 0x43c2794010f0f250043c2344010f08b90043c2cd4010f0bcb0043c3704010f0bfd0043c0734010f01e70043c07c4010f05b50043c07d4010f01f30043c0794010f03810043c0f6c010f09830043c0f7c010f019f0043c0f8c010f03e70043c2aa4010f0ae50043c0fac010f0b210043c040c010f01050043c021c013701eb004dc20a40137))))
def a9 : List (Nat × Nat) := [(10,0x5540780180060018), (15,0xba20ff07082640e2031), (24,0xba20e106a82640e2031), (67,0x1fc0e407083501600ae04e026410807101600a0038010), (87,0x5d12aa03f81f00e003f81e40e407103000f806002e), (90,0x7e83e41c80d405d82b413a084), (93,0x2000f907a035c1920a9), (94,0xd6065d07e83e41e00bf05d828013a090), (97,0x17e07e83e41c80d405b82b413a08403f81c40bc03e), (108,0x7e83e41c80d405b82a413a084)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa385938028e03c200a380e68028e115200a386828028e07c600a382a18028e033e00a381c08028e07e600a38051802e6094a00b98295802e61c0a00b98352802e6134200b98478802e603b200b980de815020147019f0051c0f7c014703e30051c0e4c0147088b0051c16fc014708870051c1b74014706370297402860c4600a181ec80286153e00a181f180286084200a1802e8028600b600a1802b838d20087019b0021c08c4008705ad0021c1bbc008703db0021c0f7c008703e30021c0f9c00870aa10021c2aac00870aa90021c2b9400870a9f0021c0fac00870bcb0021c1384008709e50021c113c008709d30021c010c0143052d0050c266401430bc70050c3c1c014309970050c360c0143019f0050c22bc014308890050c087c014302370050c08a4014306f50050c29d4014300a10051c073c014700630051c0194014702230051c08840147086d0051c381c01470cb10051c08d4014701c30051c137c014701090051c17b401470e0f0115402860b5a00a181ed80286008600a182968028607be00a181f180286153e00a1855080286118600a1867f8028619fa00a181118028600c202208021c16b4008703db0021c0f7c008703e30021c2a7c00870aa10021c066c0087005d0021c016c008701cf0021c0884008708c30576400c603360031845c800c611a20031859a800c60062004384908010e0722004387968010e0182004384608010e18ce004387928010e008600a1877d802861b0200a1846e802861dfa00a1837a8028613ca00a185ab80286133200a185e58028609be00a186fc80286073e00a1856880286166e00a18643802861b8a00a18481802861c4a00a1853480286077600a1809580286022a06688021c3cb400870c670021c22e40087019b0021c2484008708c10021c3cdc008703910021c010c01430aa10050c2d5c014303e30050c0284014704210051c0f64014700870051c1894014701970051c01941e6900a185508028607c600a181ef8028610ea00a180cd8028600ba00a1802d8028600ae00a183128028614d600a1820f80286028e06c88021c3cb400870c670021c22e40087019b0021c2484008708c10021c3cdc00870f330021c021c008700430050c0fac014303e70050c0f8c014303df0050c10840143005d0050c015c0143041f03124010e1e5a004386338010e1172004380cd8010e1242004384608010e1e6e004387998010e010e004387ab8010e033e0043855a8010e039a004380608010e1e4a004382278010e0a86004381f98010e07ea00438021802860a5a00a182108028607c600a185548028615ca00a1859080286020600a1804d802860c0a00a180fd8028600c201fe804dc2b94013700c1004dc3c940137044f004dc150c013703f5004dc0fcc01370f2d004dc2f2c013709e5004dc234401370b37004dc371401370529004dc232c013700a103e14021e07b2008782928021e00c606248021c030400870f250021c113c008705430021c0fd4008703f30021c3cb400870f570021c2f2c008709e50021c319c008708b90021c066c008709210021c230400870f370021c067c00870ab50021c0734008708d10021c01740087005b0021c015c008706250021c107c008701f90021c0f7c00870b370021c3714008703e30021c14a4008708cb0021c2aa400870ae50021c028400870b210021c040c0f8500318468800c61172003180cd800c60c3e0031800f800c61e4a00318043800c60062004385558010e143e004385108010e1252004384498010e12be004386128010e07c60043830a8010e1356004381ef8010e00ca041c8018c22e40063019b0018c3bec006301990018c187c006303d90018c0f74006303e10018c007c00630e790018c3c94006308d10018c2cd400630d810018c00c4008701b50021c2a840087099b0021c267c00870afb0021c2e2c008703e30021c105c008709f70021c113c00870a750021c150c008703f10021c1d1c008703f30021c0fd4008704410021c0dac008700df0021c0e04008701030021c0414008705cd0021c1344008706cd0021c010c01370e430211400c61b020031845c800c603360031877d800c60c3e003180188026e13ca009b800f8026e1e4a009b81ec8026e07ba009b81f08026e11a2009b859a8026e1796009b86e08026e178e009b87838026e17fa009b80e68026e033e009b804d8028e07d600a381f38028e07c600a381ef8028e084600a387a08028e00c600a380328028e083e00a3873a810720137061f004dc00c40137019b004dc234401370bfd004dc22e401370efb004dc27940137001f004dc3c94013703d9004dc2cd40137044f004dc15d401370543004dc0fc4013703f3004dc0fd401370123004dc2aa401370ae5004dc2ca401370103004dc04140137009b0051c14ac014708290051c13cc0147070f0051c06c4014707c304654026e1552009b82a18026e07e2009b81fa8026e0702009b81f98026e0c3e009b81ec8026e07ba009b81f08026e0336009b81ef8026e0846009b87a08026e0b0a009b80328026e104a041c8043c187c010f001f0043c3c94010f08b90043c066c010f0087004dc2aac01370a21004dc24a401370893004dc257c013703e3004dc18540dad0087830f8021e0062008781ec8021e07ba008781f08021e003e0087873c8021e1e4a008782268021e0f0e008780cd8021e11a20087845c8021e166a008780438026e0a5a009b82108026e056a009b81598026e056e009b81f18026e1076009b81f38026e1542009b85548026e15ca009b85978026e1bde009b81f58026e1796009b80f48026e175e009b80318026e00ca009b81548026e0546009b84c18026e0726009b80cf8026e0c9a009b80808026e1bfa009b84818026e0a52009b830a8026e0142009b80888026e0966009b832b8026e037a0b7a8043c187c010f00310043c007c010f08d10043c066c010f005d0043c016c010f00570043c021c01370aa1004dc266c0137099f004dc0f8c013709ab004dc0f7c1c65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb98124802e607d600b980af802e604de00b984c1802e6089e00b98454802e6070200b980cf802e60a8600b984e9802e607e600b9874e802e6175e00b98082802e6017200ef8295803be0d4a00ef82e0803be04ce00ef80de826f201730421005cc0f8c01730ae5005cc0f9c017303eb005cc2ebc0173019f005cc222c01730393005cc16fc01730887005cc1b7401730637029a4028e033600a384678028e014200a386ff8028e124200a384f28028e1a9a00a383118028e07b200a381ee8028e07c200a384728028e00ba00a3802d8028e00ae00a387808028e1c8200a380f18028e1c6e00a380e98028e1c7a00a380ea8028e1c6200a380af8028e179600a380e88028e07be00a382278028e1306) (ReplayFast.packedGroup 2 0x286124200a1846780286014200a384f28028e1a9a00a383118028e07b200a380cd8028e1bfe00a38051802e604e200b98136802e6084200b980eb802e60dde00b981f1802e600c600b98032802e607ce00b98555802e6155200b98572802e610b600b98762802e604aa))))
def a10 : List (Nat × Nat) := [(24,0x1e00e104c81c406201c), (33,0x38413809803880c4038018), (67,0x5f805602400e2031), (77,0x1ac4cbe17807203841a80a904e8264100071), (80,0xaa80f0072038415c09d04c01c4062018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x623004fc0f64013f03dd004fc0f84013f03e5004fc0fa4013f0635004fc15ec013f0a9b004fc2a54013f0afb004fc2a4c013f015f004fc22a4013f029b004fc289c013f0297004fc1bbc013f03ff004fc10f4013f0a99004fc28bc013f08cf004fc302c013f0299004fc0e04013f01cd004fc066c013f0dff004fc0774013f09e5004fc0164013f0055004fc0944013f025b004fc260c013f019f004fc3654013f0105004fc027c0143027d0050c1a94014305c10050c0a14014301bd04de4027e033e009f81c98027e1116009f814b8027e0dde009f81ff8027e0c46009f81ec8027e07ba009f81f08027e07ca009f81f48027e087a009f82bd8027e1532009f85178027e152a009f84908027e18d6009f82df8027e110e009f81218027e0caa009f813c8027e1c32009f80dc813d20087057b0021c066c008708b90021c2344008700990021c010c013f0921004fc0e44013f0f2d004fc2304013f0c67004fc3cdc013f009f0050c047c01430d810050c3bec014308dd0050c065c01430efd0050c1bd40143017f0050c279401430b570050c0f8401430bcb0050c0f740143066d0050c2cdc01430dc50050c321c014309030050c1fe401430e250050c280c014301150050c25a40ca9009f845c8027e0336009f84908027e1182009f87968027e18ce009f879b8027e0722009f82bd8027e013e00a1857d8028616ae00a181f0802860ce200a1862380286027a0d16804fc22e4013f019b004fc2484013f08c1004fc067c013f00c1004fc3c94013f00a1004fc02fc013f0055004fc146c013f009f01f0402fe117200bf80cd802fe124200bf8460802fe1e5a00bf8633802fe1e6600bf8060802fe014200bf82b7802fe033e00bf855a802fe039a00bf8792802fe11a200bf82bd802fe07d600bf817f802fe0a4a00bf8189802fe062a00bf802c802fe19a200bf81ee802fe05de00bf81f0802fe166e00bf8649802fe199600bf81fc802fe020600bf82dd802fe0b7203028050c22e40143019b0050c2484014308c10050c3cb401430c670050c3ccc01430f370050c067c01430ab50050c0734014300c10050c3c94014308d10050c15ec014303eb0050c0f9c014303e30050c0f7c014306250050c086c014302070050c0874014302030050c08640143056b0050c0f6401430cd10050c014c014303d70050c0f74014305bd0050c0f8401430b370050c324c0143020b0050c332c014301030050c16e4014305bb02114010e0af60043804c8010e1172004381f58010e07ce004380cd8010e0c3e004382268010e05a2004381ec8010e0f0e004381ee8010e07c20043857d8010e15260043854a8010e17de004384f28010e1796004380e68010e1222004384548010e0d0a004381698010e008600a1877d802861e0e00a185e380286033e01228021c187c008703d90021c0f74008703e10021c0f94008703e90021c18d40087057b0021c2a6c00870bef0021c22a4008702d30021c289c008702cf0021c1bbc008703ff0021c10f400870a990021c28bc008700990021c0b440087044d0021c1e1c008709110021c1a14008703810021c07340087019b0021c391c008701ef0021c2a54008707270021c0fac008703e70021c0f8c008703df0021c0ac4008700590021c0154008705bd0021c0ab400870e770021c260c008703930021c0a840087019f0021c396c008701050021c010c014302bf0050c1294014305ed0050c1704014304f10050c0b0c014301bd0050c195c131d004380cf8010e0726004381678010e0dde004381ff8010e0c3e004381ec8010e07ba004381f08010e07ca004381f48010e087a004382bd8010e1532004385178010e152a004385498010e1172004384438010e0576004387328010e1c32004380dc813d2004b00310012c188c004b00430012c0284004b0025005fc2a84017f095f005fc0f8c017f03df005fc02fc01df01830077c019401df0f09020e402fe004a00bf8550802fe07c600bf81ef802fe12be00bf86bf802fe0c4600bf81ec802fe07ba00bf81f0802fe15f600bf84cf802fe133600bf80cc802fe119e00bf80cd802fe14f200bf8463802fe0ee200bf8726802fe16de00bf8087802fe00c2041c8012c233c004b06230012c066c004b09990012c0094017f0063005fc0194017f00b9005fc0f7c017f03e3005fc0f9c017f0aab005fc2aa4017f0ae5005fc2a7c017f085b005fc0fac017f0997005fc2f1c017f0c0b005fc3c1c017f044f005fc15d4017f0cfb005fc14bc017f00bf0077c067c01df05430077c14ac01df0e9d0077c0fc401df03f50077c0fcc01df01030077c041401df03630077c03240b2d00b980cc802e6119e00b98490802e6083e00b9820e802e61d4e00b984c1802e6072600b98445802e612fe00b98413802e613ca00b9844e802e6161e00b985e5802e60caa00b98701802e6025200b9853b8240a004b09990012c233c004b019b0012c3c04004b0d7f0012c265c004b0cfb0012c009401730197005cc0184017300a3005cc0f7c017303e3005cc0f9c01730aa9005cc2b9401730a9f005cc2cbc0173085b005cc0fac017309e5005cc37fc01730f07005cc2f2c01730c0b005cc113c01730575005cc0784017301d3005cc067c01730de506f34028e0c4600a381ed8028e083a00a382d88028e19060cfc8012c2664004b08cf0012c3c04004b09970012c33ec004b0bc70012c35fc004b06230012c0f64004b03dd0012c0f84004b0e310012c028c004b03df0012c14bc004b03e30012c14ac004b03510012c0f9c004b0aa90012c2b94004b0b050012c2a7c004b0ec50012c0fac004b0dff0012c3c1c004b0c0b0012c113c004b05750012c078c004b01d10012c0784004b019f0012c22bc004b05430012c274c004b0d050012c2ffc004b03630012c3774004b0e4f0012c2d94004b002503844028e07b600a3871c8028e190605b08050c233c014306230050c0f64014300a10051c2a84014703e30051c0f7c014704210051c01740147005b0051c015c1c6d) (ReplayFast.packedGroup 3 0xafb004fc2a64013f0a95004fc391c013f03e9004fc07b4013f043d004fc018c013f005d004fc0194013f0411004fc0aac013f02af004fc0a94013f0543004fc274c013f086d004fc3a34013f0393004fc2db4013f0b27004fc2664013f0d27004fc1e44013f0417004fc194c013f0655004fc39c4013f0133004fc1564013f0561048140096002a002580cd800961e3e002580128027e0af6009f81f58027e07ce009f80218027e0c46009f81178027e07b2009f84678027e07ba009f81f08027e15f6009f85498027e152a009f85e58027e13ca009f80af8027e1816009f80e68027e1152009f84c48027e0532009f814d8027e013e00a18135802861e0e00a1846e80286111200a180cf8048a013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa180fe80286040200a18415802860daa00a181c9802861c1600a181f080286191600a182ac80286152a00a184818028618ce00a1860280286109a00a18558802860cde00a180a581292013f08b9004fc159c013f03eb004fc0f9c013f03e3004fc066c013f061f004fc285c013f02c7004fc0f64013f06ef004fc0f74013f03e1004fc0f94013f) (ReplayFast.packedGroup 1 0x16e0336005b845c8016e1276005b84908016e10d2005b87418016e156a005b82b38016e1e3a005b802d802861c76))))
def a11 : List (Nat × Nat) := [(18,0x55407803840c0018), (33,0x3c01c209903800c4038018), (45,0x3c01c80e0057027413207103000c4058010), (79,0x780380138099038818006201c), (81,0x17e81c80ba057828013c09d04c00a0030010), (92,0x5fa2e883901c20b00578274058028)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b85098016e10d6005b81cc8010200af08d1002bc232400af08cd002bc2af400af09e5002bc197400af08b9002bc2cec00af0525002bc0f7400af03e1002bc339400af044f002bc150c00af03f5002bc120400af07f3002bc0fc400af0381002bc352c00af0a5f002bc2efc00af0575002bc2ba400af0c79002bc054400af0517002bc2b4c00af03e3002bc0f7c00af041f002bc128c00af01b1002bc06b400af088d002bc325c00af0ad1002bc0d9400af0041002bc21fc00af095f002bc21d400af09eb002bc0fcc00af0817002bc2ebc00af00c7002bc1a8c00af04d5002bc105c00af0103002bc261400af0e5b031040106119a0041846880106157a004184f280106119200418240801060fe6004181f08010619ca00418227801060a86004181f8801060cba004181fa801061a960041852f80106177e004182ba8010615d20041863c8010619b200418251801060916004181d98010603620041856980106136a004186e08010613f60041841980106003a0041820b80106004a004181f980106175e06a28012c2344004b0abd0012c2794004b0f29023a400761172001d84c28007613260768800ac1c7c002b0f1f000ac0054003b019b000ec0094003b001d0020c18d40083028d0020c0b14008304110020c22e4008309210020c24ec00830ab50020c10f400830e830020c21a4008301cd0020c0fa400830a110020c29fc00830a830020c2a1400830b390020c0d14008303e50020c1f9c00830c270020c2c0c00830a730020c0f84008307270020c083c008303dd0020c0f640083061d0020c0f5c00830041002bc066400af0bc7002bc2f5c00af0889002bc29ec00af02e7002bc0cc400af0057002dc065c00b7066d002dc02fc00b701cb002dc196c00b7016304ea4015e0c6a005782088015e087a005785428015e1422005785eb8015e05ce005785418015e14e60057853f8015e0fce005785408015e07220057849d8015e0612005780748015e107e005785a88168a0083093b0020c066c008306350020c10440083043d0020c2a1400830a7f0020c309c0083020f0020c2484008308b90020c21a400830ab50020c0c84008300550020c0c24008306d50020c24bc0161001d8012800760ace001d81f58007607ce001d81f18007607be001d81ed80076002a001d80cd800761e3e001d802b800760c46001d82d680076051e001d81ec800760dde001d81ee8007607c2001d81f28007615f6001d854d800761532001d854b800761526001d854a8007607d2001d821e800760822001d82a18007613a6001d82048007600b6001d85e3800761332001d85eb80076132e001d813b8007619f6001d81208007604f6001d865e8007600f2001d802e8007603b6001d80318007600ca001d812c80076049e001d85e480076104e001d86cb800760726001d814a8007607f6001d8425800761ce2001d8346800760fa6001d800e8010607fa0041807e8010601c6004180208116200bb0939002ec2e741745005b82b38016e0c46005b81ec8016e07ba005b81f08016e1526005b857d8016e07d6005b81f38016e07c6005b80cd8016e04d2005b836b8016e00ba005b80ed8016e12720aec802bc159c00af019b002bc22e400af009f002bc248400af093b002bc0e4400af0ab5002bc3a0c00af0869002bc073400af0b39002bc067c00af0057002dc227400b708dd002dc222400b70b0f002dc3bf400b706f5002dc2c0c00b70b57002dc309c00b7005b0030c065c00c300610050c018c014300870050c07f4014301f70050c117c014302090050c085c014303dd0050c341c014303670050c0f84014303e50050c2a6c01430a990050c0fa40143043d0050c1044014305430050c1f4c014300bf0050c03ec014300fd0050c072c01430c2b0050c27540143079f02a54016e1276005b80cd8016e00ae005b845c8016e1242005b84348016e113a005b877e8016e0722005b846e8016e1112005b837a8016e16ae005b86138016e1606005b85878016e033e005b87418016e1672005b855a8016e0ace005b81f58016e07ce005b81f18016e07be005b802d8028600ca00a18050803be0a4a00ef8302803be060a00ef8188803be05ae00ef8180803be07ba00ef81a8803be1a0e00ef81f0803be07ca00ef854b803be07d200ef821e803be082200ef82a1803be017e00ef80e5803be13aa00ef8357803be030a00ef8008803be12fa00ef808880f12017f01cd005fc0e44017f093b005fc127c017f03f1005fc1d9c017f0b51005fc240c017f0187055840286072200a1845c80286124200a1837a8028616ae00a184cc80286127600a1858780286167200a18050802fe1a4e00bf86cb8127a01430b030050c24840143093b0050c2c3c014301cd0050c0e44014305670050c148c014302fb0050c0b54014302f30050c0bd4014303dd0050c341c014303510050c0f84014303e50050c2a6c01430a970050c0fa40143083f0050c2d44014302f90050c262c014308370050c1abc0143083d05454016e1606005b84908016e1276005b85878016e039a005b81c88016e0ace005b81f58016e07ce005b80fb8016e08be005b81048016e0da6005b810b8016e0c4a005b81008016e1a0e005b81ec8016e07ba005b81f08016e07ca005b854d8016e152e005b81f48016e107e005b821e8016e16a2005b82088016e042a005b82a18016e106e005b84ea8016e1516005b841e81aba00af093b002bc159c00af0057002dc016c014309630050c2bec014303e10050c0f740143082b0050c38340a49005780cd8015e00ae00a1803183c7200b7019b002dc22e400b7093b002dc248400b70869002dc3a0c00b70ab5002dc159c00b703eb002dc0f9c00b703e3002dc1c7c00b7005b0050c060c0143005d0050c01940143082b0050c1084014302fd0050c0bc4014303e10050c0f64014306d50050c0e4c01430e0b0050c2a5c01430a950050c187401430c8b0050c156401430c670050c30140143084d0050c0f5c014309030050c388c0949) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41863a8010611720041859d801060082006180308018e0a86006382278018e17de006385538018e0a3e006386848018e0d420063803e8018e00ee006385f38147200c3017b0030c28c400c308b90030c283c00c301850030c224c00c303f50030c0fc400c303f30030c239c00c300610031c395400c70be70031c00a400c700890031c24cc00c708410031c356c0e59006184738018606ca00618306801861ba60cee802dc234400b708cd002dc2af400b709e5002dc370400b70929002dc352c00b70a5f002dc2b4c00b703e3002dc0f7400b7004102104015e119a005786a58015e11a20057855e8015e14be005785698015e07c60057845c8015e1676005782928015e07ba005782108015e00ae) (ReplayFast.packedGroup 2 0x41802d801060a460041846880106119a0041855e8010613ca004186e08010602f6004186a58010614be004185c48010607b200418312801061462004184648010619b200418240801060fe600418251801060916004181da8010600ae004186208010612520041832e801061066004184fd80106003a00418449801060766004184da80106004a))))
def a12 : List (Nat × Nat) := [(10,0x2aa03c00c0018), (14,0x8003d01760a40500264128085), (18,0x4001fe0fa07703901c2099), (32,0x15501e20e407082b815009901800bc03a018), (43,0xf107082b813202c), (45,0xbf20f1072038415c099), (46,0x3901a80b004e824411c084), (95,0x76b08083f81f80f007203801a80a904e826410807f0370178076037)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x623004fc0f64013f03dd004fc0f84013f03e5004fc0fa4013f044b004fc1c7c013f0d41004fc3aec013f0ed9004fc027c01430ec30050c239c01430d350050c0fcc01430d2901294027e111a009f84388027e136a009f84668027e1192009f80278027e0096009f80de8027e090e009f80dc8027e1106009f82398027e0e32009f80db8027e07c6009f86dd8027e01560b1e8025c01440097004b004fc001c013f036d004fc173c013f05eb004fc0d74013f050902d5401e600ca0079848f801e6111a00798438801e603120079800e801e6119a0079838f801e60b62007980ef801e61db6007980e9801e607b600798377801e607be007981f1801e607ce00798554801e6160a007981f5801e6089e00798574801e615ce00798767801e61826007986dd801e61b6e01e08032c247c00cb08710032c26d400cb001d0032c188c00cb08cd0032c232400cb041f0032c075400cb03df0032c23ac00cb03e30032c0f9c00cb03eb0032c113c00cb05430032c018400cb08990032c2fcc00cb0bd30032c2d3c00cb0c130032c36ec00cb052f0032c14ac00cb019f0032c36cc07e90061831180186083e006181ef8018607c6006181f38018607d6006180ea801860a62006180c4801861bd60061811c801861c5a0061875180186011202608020c0074008306230020c0f64008303dd0020c0f84008308cd0020c232400830a9f0020c23cc008309010020c23f4008309070020c2afc00830a070020c2a4c0083003f0020c279c008303e30020c2abc00830bbf0020c337c00830a790020c113c008305750020c06cc008303df0020c108400830d550020c150c00830ae90020c0f6c008303f30020c3a140b5d001d8466800761192001d838f8007611a2001d866c800761a96001d855e8007613ca001d852f800760902001d832e8007615a6001d83f98007607c6001d81ef8007607b6001d80128007600ae001d800e801060c3e0041822680106177a004185dd8010607b2004181ee8010608420041802d8010607c2004180da8010610fe004184af8010610ea004185098010617d6004186728010613d60041844680106037e00418227801060c220041820e801060a86004181fa8010607e2004181f9801061ba6004185d7801060fb6004180cf801061bda06168012c2334004b08d10012c2af4004b09e50012c22e4004b08e30012c284c004b08d30012c3034004b0dc10012c23740ed1001d8466800761a96001d846880076157a001d852f8007615a6001d81f1800761192001d866c8007613ca001d8240800760fe6001d8251800760916001d81da800760762001d85c4800761172001d859d8007600ae001d800e800960772002580da8009610fe002584af8009610ea002585098009617d6002582358009613d60025844680096037e0025847680096004a0041827480106093200418757801060caa004180318010600820061828d801860842006181f080186082e006181ec8018619ca0061866f801860c4a00618310801861602006181fd8018600520061800c80186007600618424835a2008308cd0020c234400830abd0020c279400830d4b0020c232400830cd90020c1204008307f30020c128c0083048b0020c0ed400830beb0020c23b40083095f0020c297c00830b890020c22e400830b3b0020c11ac008303b10020c0ee4008301b50020c21fc008308750020c27ac00830a130020c2234008301bf0020c0094008304e90020c1264008306550020c018c008300570020c3abc008301b10020c2b4c0083065d0020c010400c300610032c0f7400cb03e10032c105c00cb0ce50032c31e400cb044f0032c150c00cb03f50032c0fc400cb03f30032c2ebc0d45006181ec801860a460061831080186069e00608031c04741835006184758018600520061840c801860a3e0061866f801861ad2006181fd80186008a07ac8020c257c008306250020c0f64008307bb0020c0f74008300510020c0f84008304170020c35b40083019f0020c37b41dad00258466800961a960025846880096157a0025852f8009615a6002581f18009611920025866c8009613ca00258240800960fe600258251800960916002581d980096076a002585c480096130a002584c08009618de002580cf80096004a0041828d801060842004182998010607c2004181ec8010619ca0041863c8010619be00418312801060c42004186c68010600520041859180106004e0d688012c2334004b09810012c067c004b0d4b0012c2344004b0abd0012c2324004b0cd90012c2794004b04810012c1fcc004b04a30012c122c004b03b50012c0ecc004b0c6f0012c2614004b00570012c0db4004b0a5f0012c2b4c004b03e30012c0f7c004b0b890012c1974004b08b90012c2cec004b00250020c001c0083002b0020c0f8400830ce50020c337c0083044f0020c33c4008305430020c03e4008303f30020c205c1921002b81ee800ae0a3a002b82f4800ae0a46002b851a800ae06c2002b82fb800ae069e002b8027800ae006e002b82c581f2a004b0ad30012c0f8c004b03df0012c0f6c004b056b0012c1894004b05b30012c117c004b03d70012c0f64004b041d0012c191c004b09370012c3574004b002b0012c0d84004b03dd0012c013c004b05050012c0f84004b0a710012c1694004b0dd3010640076119a001d846880076157a001d84f2800761172001d86e080076141e001d800e80096111a002585c98009615ea002580a08234a003b08cd000ec352c003b08d1000ec2af4003b0a5f000ec2e24003b005b000ec0f64003b0625000ec2794003b0dc1000ec24a4003b08c9000ec1204003b07f3000ec1974003b0833000ec27ec003b001d0012c3364004b04a30012c122c004b03b30012c26d4004b00250020c015c0083036d0020c2b4c008305230020c0d3c008300410030c146c00c303e10030c105c00c30ce50030c2efc00c30c790030c113c00c305430030c0fd400c303f10030c0fcc00c308170030c36fc00c300df0030c1ecc1ac5) (ReplayFast.packedGroup 3 0xab8464802ae13ca00ab8240802ae181600ab804f802ae014200ab8251802ae036200ab803c802ae11d600ab8032802ae111a00ab84da802ae089600ab8311802ae120600ab8394802ae092200ab847b802ae075a00ab8243802ae08e600ab80db802ae077a00ab8055802c61d7e00b180cf802c61d4200b1831383b62015700070055c2234015708710055c01440157004b0055c1eec01570dbb0055c02ac163d00a184f280286136a00a1846680286119200a186eb80286132200a1837f80286110600a1838b8121a013f0041004fc2794013f08cd004fc2324013f04a3004fc06c4013f0481004fc304c013f0079004fc23ac013f0065004fc21c4013f088d004fc2b44013f0189004fc0074013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b804f8012e0082004b84388012e119a004b86098012e1192004b84f28012e0902004b86058012e0142004b80588012e0946004b80d88012e00f2004b84758012e00ca004b84468012e136a004b82258012e0156004b875f8012e1106004b80258038e037a04868058c3a5401630125013f402ae003a00ab8020802ae10e200ab8466802ae1826) (ReplayFast.packedGroup 0 0x12e003a))))
def a13 : List (Nat × Nat) := [(14,0xaa80f10708264060018), (18,0x78838415e099), (21,0x6342aa02d815c0a803700f807803001780b402200c), (32,0x15501e20e106a82b8060018), (37,0xaa80f107203841620ae050027810806e01800bc03a018), (48,0x15502000e4070835015809e04c024010803001780b003a018), (49,0x1bc09f04d026411c087), (50,0x2aa03c41c80e106a02c410803001780b003a018), (60,0x2aa03c41c80e106a02c41080300178074030010), (79,0xaa80f107203841760b1057028013c08401800bc03a018), (80,0x7f83f01f00f107203841b20d405d02b0130084), (88,0x3f817409e04c00fc05e018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6185168099a009709b50025c2334009708c90025c247c009708c30025c11f400970079023f4011e136a0047800e8011e0c46004781ec8011e07ba004781f08011e119a004784648011e008e004b823e8012e0372004b80308012e02f6004b85558012e143e004b85108012e13d2004b854a8012e17b6004b81f18012e14f2004b82278012e0aea004b81ef8012e15d2004b80258027e1132009f84698027e033e009f844b8027e113e009f820b8027e1726009f82118027e1a1a009f820e8027e1cce009f80278027e0b8e009f843e83302009700610025c2aac009703e30025c0f7c009703db0025c0074009706230025c0f64009703dd0025c0f8400970a950025c113c009705430025c287c009709e90025c288400970a790025c011c009701890025c0104009709e50025c012c013f063d004fc16bc013f041f004fc361c013f086d004fc2f74013f0027004fc3504013f0d23004fc022407e50061846480186119a006184da80186008e0061823f8018608fa006180208018600f20061844c80186119200618466801860082006184da80186008e0061823e8018608fe0061803c801861186006180c6801861ae2006186a98018609be006186a280186162a0061856880186003a006180c48018609c2006180de8018600c2009f80718027e013e00ef8080803be1dc600ef84c983b6201c706230071c2f6401c709550071c253c01c70b1f0071c0f8c01c703df0071c0f6c01c7041d0071c191c01c705b10071c348401c7004502e74027e119a009f800e8027e0082009f86a28027e1192009f84da8027e008e009f823e8027e08fe009f803c8027e1186009f80308027e031a009f858a8027e15a2009f86b88027e1aa6009f80c48027e09c2009f84f28027e0c46009f87678027e11d6009f80038027e013e00e3807783afa013f0007004fc137c013f0d41004fc264c013f00e3004fc242c013d007984f2801e6090200798251801e611060079847b8240a00cb044b0032c097c00cb025d0032c08e400cb02610032c167400cb01070032c0e041c31004780208011e003a004783118011e07b2004781ee8011e07c2004784388011e111a0047848f8011e008e006580bd8019615560065850f8019614420065854a8019617b6006585318019607c60065853c80196089e006582ba8019607be0065857480196083e0065820e801960c8e006581b680196000e0065802580196113200658032801e60f760079820b801e600a20079801a801e60d42007986e6801e61d2e0079875e8108a00cb08990032c007400cb06230032c0f6400cb03dd0032c0f8400cb0bdb0032c2a5400cb044f0032c102400cb05750032c2ba400cb05430032c184400cb017b0032c298c00cb0a210032c287c00cb09e50032c156c00cb09b70032c350400cb0ecb0032c225c00cb0ee70032c2d2c00cb0e990032c276c00cb06bf0032c0e5c00cb0a370032c021400cb0dd30032c330400cb00510032c1fec07e1004b85558012e07c6004b81ef8012e07b6004b83118012e07b2004b81ee8012e07c2004b854a8012e0aea004b85ed8012e089e004b85748012e0a86004b80bd8012e14c6004b87698012e0b5e004b876f8012e011203f28023c21c4008f088d0023c2b44008f01890023c0104008f09b50023c0074008f08cd0023c2324008f04e10023c011c009708990025c2fcc00970bd30025c2d3c00970c130025c302c009706f50025c2454009709190025c137c073d004780208011e00ca0047803c8011e000e004784758011e111a004784388011e003a004783118011e0096004780c68011e008e010980778042602020109875f8042617b2010984aa80426129e0109825580426163e0109802281eea02030ee10058403be009200ef8028803be1b6a07ba8023c012c008f092b0023c0634008f00410023c0194008f00790023c001c008f08eb0023c2234008f09e50023c0074008f06230023c0f64008f03dd0023c0f84008f03e50023c0fa4008f071f0023c3504008f00470077c03bc02030bd90080c239c02030d350080c12ac020303f30080c094c0203004906944011e0082004784f28011e1a82004784db8011e0096004784928011e12560047848b8011e031a0047803c8011e00ca004784468011e10e2004784da8011e003a004784668011e1192004787508011e1db2004781ca8011e01fa004784c88011e008e010185f08040602d20101837f80406090e010182c08040608de0101809b818b2008f08eb0023c0db4008f044b0023c1c7c008f00470080c0224020306190080c08fc020305ab0080c09140203040d0080c2bf402030ab90080c0d94020300230080c00cc0203004503c44011e11d6004781b68011e053a004781298011e0516004781b28011e069e0047843e8011e1572004783f58011e00660047801b8011e008e05d8807ec0e5401fb0903007ec36e401fb0c73007ec1cfc01fb0a1b007ec195401fb0389007ec0e2c1a5900ef8003803be11d600ef8077803f6009a00fd8024803f601d200fd851c803f60a0200fd8514803f6132200fd84ac803f6047a00fd8125803f6197600fd800b8159201df08eb0077c3b241d8500e98003803a611d600e98026803a6009200e9851c803a6145200e985b3803a612b200e98126803a6047e00e9865d803a6002e05648071c23ac01c706230071c0f6401c703dd0071c0f8401c704df0071c264c01c70ec30071c03e401c700490071c28e401c70d910071c2d9c01c709590071c0a2c01c702890071c0a1c0157010704304027e000e009f84758027e1d86009f80268027e0092009f82808027e1476009f811e8027e0506009f86bb809d2009700410025c0194009700790025c001c009708eb0025c21c4009709e50025c0074009706230025c0f64009703dd0025c0f84009703e50025c0fa4009708cd0025c232400970c130025c1204009704a30025c302c009701b10025c027c009700a10025c02c40097004b0055c255c015708e70055c34d40157027f0055c00a40d4d) (ReplayFast.packedGroup 3 0xc0b004fc36ec013f0263004fc0994013f019f004fc22ac013f03f5004fc205c013f01ad004fc329407e50061802380186003a0061802080186119a006183118018607b2006182108018607c600618555801861a8a0061812a801860096006180eb80186000e006181b6801861552006181f38018607d6006182278018608120061858a80186049200618296801860c8e006185828018604da006183778018607b6006180c480186136a00618464801860b5e006186f5801861b56006180118018600660061802280186098e006182e78018606fe006180de801860af2006181fe80186090e006180dc801860a1e006181e2801860892006181c1801860ee600618236801860bf2006180d880186129a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x618110801861a8a00618111801861bbe006180c6801861826006186dd801861b6e02328023c0104008f09e50023c26d4008f001d0023c188c008f03d90023c2334008f08c90023c011c00c304210030c0f8c00c303e70030c2aac00c303eb0030c113c00c305430030c0184013f0899004fc2fcc013f0bd3004fc2d3c013f0c13004fc1204013f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6180af80186046200618377801860b5a006181ed8018607be006181f1801861552006181f38018607d6006182278018615d20061802580186039e0061847580186162a) (ReplayFast.packedGroup 0 0x61802380186003a0061802080186119a))))))
def a14 : List (Nat × Nat) := [(35,0x2aa03c41c80e105700c003a018), (37,0x1e20e40708350122084), (48,0x155025e0f1072038415c08402f00c005e018), (50,0x7f03f01f00b6056027813006e03400f8058018), (60,0x10007683a41c80e106a0340140084), (85,0x6b132e85f80fe07d03c81b80bc03e), (116,0xaa812f06602a013c09801f00c005e02d0100074030011), (126,0x3b81c80de06a03401900be05e02ec1700b705702a0108036)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe98541803a6150e00e982f8803a6004e00e98026803a6186204cc8071c23ac01c701cd0071c159c01c703e50071c31ec01c70a9b0071c2a6401c70a970071c0fa401c70d090071c10f401c706830071c104401c706ef0071c119401c705430071c26e401c703f10071c28cc01c70d0b0071c3a1401c700f90071c18a405bd00dd82b38037607d600dd81f38037607c600dd810b803760c4a00dd810880376042a00dd80fb80376042600dd847380376126600dd81ec803760dde00dd849b803760fe200dd81ee8037601e600dd807c8037607c200dd825680376099a00dd81f280376153600dd854c80376152e00dd80c8803760f1a00dd81f480376004200dd821e80376176a00dd820880376030a00dd8686803760c5200dd862d8105a013f08b9004fc159c013f08ff004fc23ec013f0a93004fc0f84013f051b004fc027c01bb019f006ec3bb401bb0ee9006ec203401bb08b1006ec221401bb059f006ec22fc01bb0993006ec21c401bb088d05684027e0ace009f85498027e07c2009f81ee8027e07b2009f83108027e150a009f83418027e0dde009f847e8027e120e009f862f8027e0a36009f821e8027e0822009f85748027e0a86009f81f58027e07ce009f81f18027e1772009f86318027e1172009f80208027e009a009f807c8027e0092009f80238027e013e00dd80c680376117600dd868d803760c4a00dd80be8037619b605fa804fc2a14013f01a9004fc159c013f0a93004fc0f84013f03dd004fc0f64013f0621004fc32f4013f0683004fc1bbc013f08fd004fc241c013f0c5f004fc10f4013f0411004fc2ba4013f0189004fc22e4013f0b3b004fc328c013f0525004fc0614013f036d004fc3b54013f04b7004fc00a40c49004780e68011e1162004784878011e12620e5a8020c0f840083051b0020c2ba4008303dd0020c1d940083054f0020c153400830d0d0020c148c008305250020c1bf40a3d001d800a800761192001d846680076003a004183118010607b2004181ee8010607c2004180208011e036a004785508011e13360047843f8011e133e004784b18011e12be0047843a8011e1426004785f58011e15f6004785c58011e07c6004784f58011e19be004785c48011e13ca004786a28011e182a004784468011e037e004782278011e0aea004783088011e07be004782108011e14f20047820f8011e083a004782a18011e07b6004781f98011e175e004780238027e13ea009f84908027e119e009f83408027e187a009f82518027e07e2009f80d88027e02b6009f83758027e13b6009f86e98027e0fb6009f83518027e033e009f80428027e1d3605ae8023c0f8c008f03df0023c188c008f041d0023c107c008f0a630023c0f64008f03dd0023c001c008f0047004fc2264013f0bf3004fc2f4c013f0edd004fc1a84082d004780c48011e07b6004783118011e083e004782d78011e0c7a004780448011e01d20cf28020c00540083001d0020c188c008303d90020c0f74008303e10020c2334008300410023c238c008f0c0d0023c011c013f0aab004fc287c013f0a21004fc3194013f09e9004fc0f8c013f0a79004fc0f7c013f03db004fc16bc013f0061004fc27d4013f0921004fc233c013f0b0f004fc222411a5006180bd8018600520061866180186004e0d868023c2334008f08c90023c26d4008f08e30023c11f4008f0a150023c0074008f0bc70023c34f4008f06f50023c011c00c3003f0030c01e400c30d130030c351400c30f070030c057c00c30d530030c35c400c304e10030c2b4400c3092d0030c251400c304df01cf4011e1a7a004784718011e178e0047837a8011e119a004784648011e136a0047823e8011e181a0047850a8011e003a004780c48011e008e0061803c801861a26006186a2801861e0e006186a9801861ae2006182708018615a20061849680186128a0061826f80e7a008f001d0023c188c008f03d90023c0f74008f03e10023c2334008f0a9f0023c23cc008f09010023c23f4008f09070023c281c008f0a930023c2af4008f03e30023c105c008f0aaf0023c29e4008f0cdf0023c113c008f018d0023c0f7c008f0a310023c150c008f0d690023c0f6c008f03f30023c009c008f0b1902d740106002a0041800e801060c46004181ec80106119a004180208011e008e006180308027e044a009f82108027e02be009f855580f8a00c300150030c011c00c300410030c279400c309b50030c007400c306230030c0f6400c303dd0030c0f8400c308cd0030c232400c30061004fc05ec013f0aab004fc287c013f0a21004fc259c013f0879004fc2a54013f0bdb004fc0f8c013f0c79004fc27d4013f044f004fc15d4013f03df004fc2484013f08cf004fc3544013f0681004fc2c74013f0c4b004fc150c013f0ae9004fc1024013f0b3d004fc0fc4013f01ad004fc053c013f03ab004fc14e4013f0187004fc0fd4013f04df004fc027c01bb0c6b006ec105c01bb00dd0071c067c01c70477074b40376083a00dd85318037607b200dd81ee8037607c200dd841a803761ba600dd81fe80376083e00dd83c1813da013f0623004fc0f64013f03dd004fc0f84013f0a95004fc113c013f0543004fc2484013f0aab004fc0f8c013f0967004fc24a4013f0b0f004fc3504013f0993004fc0fcc013f0ed9004fc108c013f00dd056140186002a00618023801860082006184da80186003a00618466801861192006180af801860096006182d680186039e006181ed8018611d6006181ef8018607c6006180308027e12f6009f85f98027e17a6009f85a78027e1826009f86dd8027e044e009f81148027e033e009f86d9808ca00c300470030c007400c300410030c233400c3015f0030c08c400c306ef0030c16b400c303db0030c0f7c00c303e30030c2aa400c303e70030c0fac00c3044f0030c2ba400c305430030c2c1400c30ae50030c012c00c301cf0030c23ac00c30b150030c088400c3021f0030c29d400c30061004fc153c013f0ee3004fc022407e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x107821e8291a020301cd0080c159c020303e50080c31ec02030a9b0080c2a6402030a970080c0fa40203043d0080c1a0c020304110080c1bbc020304650080c26e4020307530080c28cc02030d9d0080c3a14020300f90080c343405c500e98442803a6110e09c28071c22c401c700ef0071c24c401c701c10071c038c01d303e10074c0f7401d3051d0074c0f6401d306210074c341c01d100ef84aa803be11ce00ef84a7803be0e3a00ef82e5803be08ca00ef8504803be0822043c8074c00a401d308eb0074c24c401d3090f0074c22c401d301cd0074c03a401df0a810077c2ecc01df043d0077c03c401df04110077c011c0a8500e98014803a611d600e98731803a60a8600e98208803a6087a) (ReplayFast.packedGroup 2 0x10784588041e01de010784988041e121e0107848e8041e039a010784f18041e16060107845c8041e0382010785fe8041e01ba010784758041e01c6010780748041e0202010781f08041e0a3e010781ee8041e07b2010783108041e1a0e010780148041e1626010787478041e1cbe010780138041e0a86010785208041e0822))))
def a15 : List (Nat × Nat) := [(14,0x5540708180060018), (32,0x7563819970aa812e078839015c06401f00c001c004), (35,0x3b585f82020f104201b805e01f), (48,0x32e955010a03e018007c03a011), (79,0x2aa03c41c80e006a82b813c099042018006001d), (110,0x2aa03f81f80f8070035013c09004202000c003e01800bc03a010), (113,0x1b0caa810107883901c00b604f02100c003e01800bc03a011), (116,0xf105d82e016e0a0), (119,0xfe07001bc0c002f), (128,0x65d2aa04041f80f807002e813c08403801b80c003e01800bc03a011), (131,0x15502020f107203801a80a004f026410806001f00c005e01d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378056800de12ca0037801b80236011a00c582e58031611f200c584b881122010b00150042c0074010b009f0042c0044010b00970042c301c010b00dd0042c23ac010b08b90042c2214010b0ac70042c067c010b09c30042c26dc010b0b150042c3514010b09e30042c26d4010b05670042c0fac010b03e70042c0f8c010b03df0042c0f6c010b071f0042c0f94010b0a990042c2a5c010b0e7d0042c0fa4010b00230042c00cc010b00450042c10f4010b06830042c1044010b06ef0042c1194010b05430042c1024010b071d0042c0224010b00850062c1884018b06170062c0b5c018b0a430062c0b7c018b0db10062c0f5c018b036d0062c001c018b07890062c17ac018b0cc70062c0ba4018b03650062c06f4018b00fd0062c30d407e9009780088025e003a0097800a8025e11620097804b803161de200c581718031600fe02ea804bc0054012f001d004bc027c012f0011004bc22c4012f00dd004bc23ac012f0931004bc067c012f0189004bc22e4012f0885004bc270c012f018d004bc025c018b03e10062c0f74018b080d0062c0f64018b051d0062c1884018b00890062c1fd4018b034b0062c0cf4018b0afd0062c0254018b0abb0062c0024018b0ab90062c1494018b00230062c34940bf10097800a8025e1172009780cf8025e110a009784e18025e031a009784db8025e11d60097800e8025e1162009780778025e1262009784878025e039a009782b38025e07d6009781f38025e07c6009781ef8025e0382009781f28025e18f60097854d8025e1cfa009781f48025e01e2009780198025e012e00c580698031601d600c58341803161a3a00c58232803160a8600c584dc803160ea600c580238031607e200c5851980316010a00c581c080316149200c581b88031605be00c581ca80316020e00c5820e80316100a00c5834f8031605ae00c5832a80316000e00c5835c803160f4a00c585bc80316039200c580628134a020f03810083c2a64020f03650083c2004020f08030083c1f64147900dd80cf80376117200dd80108037601c600dd84e180376110a0ed68010c159c004303eb0010c0f9c004303e30010c0f7c004303db0010c22ec00430be90010c0224042d0011800a80046003a0011804f8004616060011845c8004601ba001186a280046162a001180088008611d6002180108041e01de010780848041e020e010f80c68043e021e011181f08044607ba011181ec804460a4a01118291804460c42011181b680446000e011181a7804461d660111868380446009a011180248044600a20111825b804460e36011182e483002021f00ef0087c23ac021f05670087c0fac021f03e70087c0f8c021f03df0087c0f94021f0a9b0087c2a5c021f0dad0087c39f4021f03e90087c107c021f03110087c0b5c021f02ed0087c28cc108101098475804260312010980848043e07c2010f828f8043e0c1e010f82fa8043e06d2010f80288043e00ea010f83888043e06aa06748084c23ac021305670084c0fac021303e70084c0f8c021303df0084c0f9402130c7b0084c2a6402130a970084c0fa40213043d0084c1a0c021304110084c1bbc02130cf30084c0124021300510084c39f402130e5d0084c00340f75010784758041e0ace010781f58041e07ce010781f18041e07be010784428041e01d2010784e18041e10d6010783158041e06da010780038041e0056010781f08041e18f60107854c8041e1b5a0107865b8041e0052010780248041e00a2010783108041e05aa010782fd8041e0c8e010782e481592004309af0010c2fb400430d410010c0084020f09550083c253c020f0b790083c0f84020f051f0083c3274020f03dd0083c1474020f05e90083c013c020f00510083c1494020f05230083c0d840cc900218475800860312002180108041e07c20107828f8041e0c1e010782fa8041e0a3a010781b48041e06a20107803a81c42004308eb0010c159c004303eb0010c0f9c004303e50010c31ec00430a990010c2a5c004303e90010c10f4004306830010c1044004306ef0010c1944004300490010c014400430e7d0010c39740043000d03dd40046002a0011800e80046013e0011806e80046162a001186a2800461606001182b38004607d6001181f38004607c6001181ef8004607b60011800880086031a0021845d8008617d200218312800860402002180fe80086126e002180838008607b2002183238008601de002186838008607ba002187598008607c2002180268008600a2002181f28008615360021854b800861ade0021825b800860f5a002181f480086003600218224800860026054a8008c027c002300dd0008c2c5400230d450008c2c0c002308b90008c159c002303eb0008c0f9c002303e30008c0f7c002300e30008c1894002301f70008c0804002301fd0008c0f64002306470008c24dc002303dd0008c041c00230d070008c0f84002300ef0008c2a6400230a970008c32dc0023004d0008c013c002300510008c01d4002307ad0008c11240023002d0008c0044004304230010c03a4004302090010c00d4004300190010c136c004304530010c141414790011849b800461ba20011800880086004204b88083c0804020f036d0083c1894020f05670083c0fac020f03e70083c0f8c020f09af0083c2fb4020f0d410083c117c020f02090083c33d4020f00190083c01d40f710101856c83ae201c709e30071c247c01c709b305fd40376160600dd80c480376117200dd80e080376039a00dd845880376121e00dd84988037601de00dd808380376031a00dd845d80376128e00dd806e8038e01c601018084804061d92010180808043e07c2010f828f8043e07ba010f81ec8043e0c42010f86838043e1626010f87478043e0fea010f80798043e067a010f819d8043e01be04ba8084c23ac021308b10084c03bc021305670084c03e4021300490084c39f402130ab90084c2904021303e10084c291c021303dd0084c10f4021303d90084c1044021306210084c011c0a85) (ReplayFast.packedGroup 4 0x2600120017828d8005e07c20017864d8005e0ace0017854d8005e152e001781f28005e07d2001780148005e1cfa001780138005e0026001780cf8005e087a001782088005e08ca001780118005e07d6001781f38005e07c6001782108005e07b2001781918005e0382001784988005e1372001781938005e1d120017855d8005e012a0017818b8005e05fa00178692817e2002704b50009c12dc0027001b0009c005c0027054b0009c004c08910011800a80046003a0011804f8004600220037804b800de006e010f80848043e17da010f87788043e05c6010f803f80baa021300dd0084c0b8c02130077016f4037600fa00dd804180caa018b09b50062c26bc018b04770062c2dc4018b09bb0062c2c1c018b0bed0062c2c54018b0d450062c278c018b08b90062c22f4018b039b0062c2bcc018b06e90062c139c018b07ff0062c05e4018b01650062c2644018b046f024340236123e008d845d82d32010b01f70042c01f404110037800a800de003a0037804f800de012e0037858a800de1a8a00378008800de033e00378581800de03120037845c800de110a00378603800de158e00378077800de01ba00378475800de010a003781f0800de07ba003781ec800de0a4a00378291800de0c42003781b6800de069e00378683800de0112003783fa800de067a00378500800de15fa0037843e800de0fd60037855c800de0f8e))
def a16 : List (Nat × Nat) := [(4,0x15502020f107002ec15c084030013406002e00f807402200e), (8,0x15501c80ae04f026410806001800bc03a018), (9,0x6af2aa04781c006002f015007c02000f807401c004), (16,0xfe070028413206001f80bc030010), (66,0x7002e813c09003000fc05e010), (70,0x6b032e83c4132091), (98,0x4001fe0f107203801a80be0500264120084), (110,0x3801740b603000fc05e01f), (113,0x3c41c80d40500264122084), (128,0xd6055405d02d815006e01f00ec06e03001780b405201d), (131,0x70335819742f8178094039017c0b805b82c810007f03e81e40e403c01b00c0052011), (132,0x3801740b604f018007e02f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f854b8027e07d6009f81f38027e07c6009f81ef8027e013e00cd830f80336054a00cd8323803360e3200cd83bb803360ec600cd83e58033608aa00cd851e80336001e00cd81be8387a013f01c9004fc10f4013f0411004fc1194013f08b9004fc2214013f09c3004fc2294013f071d004fc28cc013f0403004fc2bac013f0b85004fc1454013f0903004fc0ddc013f083d025c4025e07ca009781f48025e0ace0097854d8025e14660097807c8025e0d06009783778025e15320097821e8025e0822009785748025e1a16009780738025e0782009785278025e019a009782a58025e16f2009782338025e0072009784ba813f2012b03e5004ac0fa4012b0567004ac2a6c012b0a33004ac10f4012b0411004ac1194012b0a99004ac0734012b090f004ac24c4012b0d9d03a9401ce07ca007381f4801ce0d0600738377801ce0ace0073854c801ce087a00738208801ce15d2007382a1801ce011a007384f1801ce136a007381f5801ce07ce007381f1801ce03da00738312801ce03ee0073822f801ce072200738633801ce180a00738023801ce1a8a0073858a801ce0ec6007383bb801ce02fa007381fc801ce1346007384c8801ce0db6007384a4801ce0afe007381d882432005703e50015c0fa4005706830015c1bbc005705670015c2a640057043d0015c104400570ae90015c023400570a970015c22e400570cb70015c18a40057002b0039c2fd400e70ec900f6400ae07ca002b81f4800ae0d06002b8377800ae0ace002b854c800ae087a002b8208800ae15d2002b854b800ae0ca2002b86a380c02001b08850006c159c001b08f30006c2404001b08ff0006c285c001b0a930006c3d5c001b07f90006c1b7c001b093b05e74002611720009800a80026136a0009800e800260ace000981f58002607ce000981f1800260012000d84508003613de000d860f800361696000d8006800ae0a36002b8191800ae0842002b8299800ae0da2002b818d800ae07c2002b8377800ae07b2002b81f2800ae1532002b854b800ae1526002b8046800ae1afa002b8312800ae07d2002b85f8800ae033e002b8518800ae18f6002b821e800ae0652002b8208800ae1392002b82a1800ae0022002b86a2800ae162a002b817e800ae05e2002b8003800ae0c7e002b8224800ae0f2e002b8039820820023090f0008c24c41ce1000d845c800361142000d85a580036001a001180cf800461dd60dbc8006c22e4001b08a10006c2d2c001b09ef0006c307c001b00110006c2bbc001b00e30006c2fc4001b00ef0006c005c001b00950006c3514001b0b150006c0034005703e10015c3ae4005703dd02924003611d6000d8077800360ace000d81f58003607ce000d81f18003607be000d81f2800361536000d854c80036152e000d863d8003607d2000d821e800360d06000d8208800360dde000d8232800360e16000d838e800360092000d873e80036001a002b804b800ae082e002b8182800ae06da002a804bc23ac012f0097004fc0c04013f06a101794025e06d2009784758025e0d06009783778025e0ace009781f58025e07ce009781f18025e07be0097821e8025e0822009783858025e00ea009780368025e00a2009782ad8025e06a2009787338025e09ba009781768025e0a96009782eb8025e0e5e009784108025e019e009781ac8025e0eae009782c8817fa005703dd0015c00ac0a49009584758025601de009583f380256039a0095848e80256121e009584988025612860095800d8025607c20095828f8025607ba0095828e8025600460095801b80256141200958543802561cce00958291802561d9a00958292802561502009581b4802560b4e0095863a802560cde0095868c80256032a0095803a82cfa006f0351001bc10f4006f0411001bc1194006f0543001bc1d4c006f03f1001bc0d8c006f00c9001bc1f44006f0b53001bc1aa4006f095d03224008e06a2002384878008e01de0023838e8008e18ae002381a48008e08ca002385a98008e0fa2002382088008e0b960023821e82822003700ef000dc159c003703eb000dc0f9c003703e5000dc2a6c00370a99000dc2a5c003703e9000dc10f400370683000dc1044003706ef000dc119400370543000dc1c74003703f1000dc342c003700f9000dc34340037041703b24005e01de001782b38005e042e001783128005e04120017822f8005e0422001781ec8005e0dde001781ee8005e07c2001781f28005e15360017854c8005e152e001781f48005e1466001785318005e087a001782088005e0cfe0017807c8005e0fa6001780e68005e1a8a0017858a8005e04020017856c807f2002308a10008c27bc00230c1f0008c22e4002305670008c2a14002309010008c23fc002308fd0008c241c00230a930008c328c0023043d0008c1a0c002306130008c11e400230c5f0008c116c00230bb90008c0f84002301850008c1044002306ef0008c0f140023017d0008c1aac00230d0d0008c298c002303dd0008c2ba4002304ff0008c0124002303d90008c3adc0023095b0008c17ec0c49000980c48002611720009800e800260ace000981f58002607ce000981f180026002a0009804f8002600220009828d8002608420009816d8002607c2000981ec800261936000981f28002615360009854b80026011a000983128002607d2000986318002600520009821e800261cfa0009820880026004600098013800260a860009800980026033e000983fb800260802000980048005e0636001780408005e1036001787a580ca20013051b0004c0f8400130c9b0004c159c00130a9b0004c2a5c001303e50004c0fa4001300290004c39f4001300270004c004c0013019f0004c2a640013043d0004c1044001304090004c0114001303eb0004c0f9c001303e30004c1084001303d90004c0c8c001306ef0004c26dc00130009000bc3514002f0b15000bc301c002f02fd000bc0bc4002f0329000bc0db4002f0daf000bc0d3c002f0e89000bc0c9c002f0317000bc0e540ff5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf9004fc0254013f0d45004fc21ac013f062b004fc025c013f03f1004fc013c013f00e9004fc01cc013f0dad004fc2c54013f0a9b004fc28cc013f0403004fc0f7c013f071f004fc1d4c013f0703004fc0324013f03c1004fc027c019b029f0066c1884019b02d50066c1e4c019b0aeb0066c191c019b0ddb0066c10d4019b00e1028a4027e07ca009f81f48027e0ace009f854d8027e087a009f82088027e08ca009f845c8027e110a009f84e18027e114a009f838e8027e1466009f83418027e0dde009f854c8027e15d2009f80158027e01f2009f80648027e0782009f82a18027e012a009f86a28027e10d6009f83158027e012e009f81f88027e1b5a009f858a8027e01d2009f80278027e009a) (ReplayFast.packedGroup 2 0x13f001d004fc0f94013f03e9004fc10f4013f0411004fc150c013f0015004fc0024013f000d004fc159c013f03eb004fc0f9c013f03e3004fc2a5c013f0c63004fc00ac013f0465004fc22e4013f0885004fc270c013f08a5004fc1c74013f0683004fc1bbc013f0a99004fc2ba4013f))))
def a17 : List (Nat × Nat) := [(4,0x55407202b813208403000c003a018), (6,0x3801aa0bb04c8180038018), (8,0x76b35819742020fe07881b8076037), (11,0x15501fc0f107203801a80ba05b024010806001f00c005e010), (13,0x1974aa80fe07e03901c00ba05b02b810006001f00c005e00e), (17,0xe7e10107f03c41c00b603f018007c03b01b80c005e00e), (21,0x32e955025c0f107203801a80bb04c82100c003e01800bc03800e), (27,0xd5e0fc07c038016c07f037018007c03b01b80c005e00e), (57,0x19742fc12807883901c00d405e02d815c0a004f026410806001800bc038010), (74,0xcba17e08083c41c008403f81b80c003e), (75,0x197425e0e407001fc0fa06001f00dc05e02d), (79,0x32e95501f00e405d82b814009e04c82100c003e01b80c005e018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad83a9802b6007200ad817a802b619d200ad8068802b6132a00ad81e0802b60a2a00ad80e4802b6170a07dc801cc159c0073034f001cc1a6c00730677001cc2de400730a3d001cc00e4015b000b0056c02b4090500c581c880316124200c581f28031607d200c582b380316153600c5821e80316082200c58232803160e3a00c58519803160d0600c5837780316153200c58574803160a8600c581f8803161a1600c5840b8031601ce00c5837c803161c2600c581e080316035e00c580c0803160a9600c5835680316019600c5817a803160c0e0b788036c159c00db03eb0036c0f9c00db03e30036c0f7c00db061f0036c0af400db02ab0036c0a9400db06470036c00d400db03670036c1e5c00db04c90036c112400db01bd0036c1a4c00db01b902434003e00d2000f82b38003e07d6000f81f38003e07c6000f854b8003e18c6000f80398003e1a8a000f81ef8003e07ca000f81f48003e087a000f82088003e1532000f83418003e0dde000f858a8003e19e6000f80368003e00a2000f80278003e15a2000f85748003e08ca000f80468003e1172000f80628003e17da000f837a8003e013e000f84908003e0722000f855a8003e073e000f83158003e1b5a000f80678003e1ace000f80bb8003e0ea6000f80078035605e600d5819580356069e00d583ce803560cee084e8007c0f94001f03e90007c1a0c001f06ef0007c159c001f0a990007c10f4001f04110007c2ba4001f000f006ac0b8c01ab0ad9016a4003e0072000f81f28003e07d2000f83418003e0dde000f82b38003e1532000f821e8003e0822000f85748003e07d6000f81f38003e011e000f820b8003e05ea000f82f48003e0596000f841c8003e001e00d5851e80356015a05768067c0e44019f09210067c2c54019f09e30067c22e4019f09b50067c137c019f07b70067c384c019f09030067c160c019f08770067c05d4090d009f81f28027e07d2009f83418027e0dde009f82b38027e1532009f821e8027e0822009f85748027e057a009f81558027e054a009f856c80ae200e703e50039c0fa400e706830039c1bbc00e705670039c2a6400e7043d0039c104400e70ae90039c119400e70a970039c070400e701cd0039c22c400e709310039c26e400e7001b0039c025400e700f90039c32dc00e70d0d0039c153c00e703050039c201405e9006981f2801a607d200698341801a60dde006982b3801a615320069821e801a6082200698574801a60a86006981f5801a607ce006981f1801a6152e00698631801a6011a006980f6801a60c4a006980fb801a6041200698490801a60cfe0069807c801a6009e00698028801a6008e00698039801a61a8a0069858a801a617da00698100801a60ebe0069801a801a606ce006980c0801a60efe00698398801a60f160069840b8396a005705670015c23cc005709010015c23fc00570a170015c2a4c00570f570015c1fe40057093b0015c044c179d000d8004800361172000d800e80036002a000d844280036001a002b8015801a6033e006984e1801a612f20069849d801a6011200698166801a6135e0d408015c0074005700090015c0034005700150015c00ac00d303e10034c0f7400d303d90034c187c00d30a4d0034c188400d30d790034c2e9400d30bf50034c301400d309370034c189400d3051d0034c350400d300ef0034c027c00d30d450034c2c5400d305250034c17a400d305230034c0b2c00d3034f0034c133400d303610034c05f400d305650034c014400d3006d0034c25f400d305c90034c061400d3035300344027e07ba009f81ec8027e0c42009f85818027e180a009f86a08027e1a0e009f80778027e17ea009f828e8027e126e009f83f38027e0e3e009f82ad8027e039a009f84878027e1262009f80668027e0bd2009f82918027e0e06009f82668027e01f2009f80278027e008e009f852e8027e0a86009f82088027e087a009f85418027e013e00cf85a48033e0cf20346804fc243c013f01cd004fc315c013f009f01a440336121e00cd848e8033617ea00cd86e580336120600cd84eb8033602d600cd84e68033602aa00cd836c8138a013f071d004fc1194013f0411004fc10f4013f0a09004fc0e04013f00ef004fc1474013f03dd004fc17a4013f0523004fc1334013f004f004fc01b4013f00d5004fc03b4013f0839004fc1ad4013f0667004fc2144013f0ac1004fc1a540b95002b800e800ae0012002b8006800ae0ace002b81f5800ae07ce002b81f1800ae07be002b81ed800ae002a002b81f2800ae1536002b854b800ae011a002b81f4800ae18c6002b80158027e009a009f80248027e013e00cd80c68033612f200cd85e680336159a00cd865a835ba013f0015004fc0074013f0009004fc0034013f0567004fc0fac013f03e7004fc0f8c013f0a97004fc318c013f002b004fc0144013f004f004fc03e4013f03e5004fc0fa4013f0683004fc1bbc013f0a99004fc10f4013f0411004fc2ba4013f0465004fc2a6c013f0403004fc0234013f09e3004fc2214013f08b9004fc26d4013f00e9004fc270c013f08a5004fc1c74013f0073004fc0254013f0d45004fc2c54013f086b004fc18ac013f009f0066c0ae4019b02f30066c0e44019b0c670066c0d3c019b00cd0067c0394019f0aeb0067c1d4c019f06e90067c1454019f03650067c376c019f06770067c2d04019f0b790067c28f4019f01a30067c00e4019f00ad0067c038409f900cd817980336069e00cd821e80336082200cd8232803360e3a00cd82a18033607e200cd8685803360d3200cd840b803361b4a032c804fc0054013f08b9004fc2214013f09c3004fc0074013f0009004fc0034013f03e5004fc0fa4013f0683004fc1bbc013f0567004fc2a64013f043d004fc1044013f0ae9004fc0fac013f03e7004fc0f8c013f0a97004fc318c013f002b004fc03e4013f0465004fc2294013f071d004fc0254013f0d45004fc21ac013f062b004fc150c013f0097004fc0fc4013f009f0066c1e3c1ae9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf80398003e1a8a000f858a8003e19e6000f80248003e001e006980c6801a6149a006985e6801a61b4e041e8007c159c001f03eb0007c0f9c001f03e30007c2a5c001f0c630007c01cc001f0d450007c0f7c001f03e50007c0fa4001f043d0007c1044001f0a990007c1a0c001f06ef0007c2c54001f0cf30007c0144001f004f0007c03e4001f04650007c0234001f09e30007c22e4001f09b50007c01a4001f000f0036c1c7400db006d0065c248401970ab50065c270c0197062b0065c02b4019700c50252402b6072200ad8490802b607ca00ad81f4802b60ace00ad854d802b6146600ad8341802b60dde00ad854c802b6087a00ad8208802b615d200ad8232802b6080600ad8046802b601ca) (ReplayFast.packedGroup 2 0x34c0e4400d308b90034c1ff400d309030034c1ffc00d301190034c2ac400d303a50034c26a400d3038d021b4003e001a000f800e8003e0012000f80158003e0ace000f81f58003e07ce000f81f18003e07be000f81ed8003e002a000f81f28003e1532000f854b8003e011a000f81f48003e18c6000f821e8003e0d06000f82088003e0dde))))
def a18 : List (Nat × Nat) := [(6,0x15501c80bb057027813208403000c005e018), (7,0x32e95501c80ae04f026410806001f00c005e018), (21,0x1c00d504c8180038018), (28,0x197425812807001e40c003001780b4052011), (52,0x3e01e20e407003501740b705682a014009e04e8264120084), (57,0x1974aa810107883901c00ba057026410806001f00c005e00e), (79,0xcba0e005d02d81580a804e018005e01c), (86,0x19742fc12c09403f41e20e407003501740ac054028013a09904201fc0c003e01800bc05a011), (98,0xcba17e09603f81f80e407003501740b7054028013a09904802100c003e01800bc05a00e), (102,0x8083c41c80e006a02ec1520a004f0274132084), (103,0x2000ff07e03d41e20e4070035014009e04e8264120084)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf83828003e033e000f860f8003e0196000f82918003e105a000f85468003e120a05188006c23ac001b09ef0006c2fc4001b00ef0006c067c001b06f50006c2634001b08b90006c159c001b03eb0006c0f9c001b03e30006c0f7c001b03e50006c2a64001b0a970006c01cc001b0c7b0006c0fa4001b0d450006c2c54001b043d0006c1a0c001b0ad10006c027c001b04110006c1bbc001b09210006c0e44001b0d990006c2ad4001b04650006c150c001b0cb90006c0e7c001b03f10006c18ac001b071d0006c137c001b00970006c211c001b04230006c046c12050003800e8000e0012000380158000e11720003800a8000e136a000382b38000e07d6000381f38000e07c6000380068000e0a36000381578000e08420003816d8000e07c2000384908000e1276000381c88000e18ce000385d28000e07b20003864d8000e152e000384e18000e040a000386318000e18f6000380078000e06360003806a8000e1a8a0003858a8000e05fa000381788000e007a000382528000e000600d1807280346064a00d181b2803461b9200d18481803460fba00d183ca81ba2000705670001c146c000703e10001c2a64000703230001c1bbc000703e50001c0fa40007043d0001c1044000703290001c272400070b150001c0bc400070d450001c0bf40007034f0001c319c00070ba50001c081400070c7b0001c22e4000709210001c24ec000709c30001c067c00070a970001c034400070e130001c0384000701a50001c1b0400070003042740386117200e1849080386127600e184e180386120600e185868038613ae00e180ac8038602860496801ec0c6c007b0d45001ec0bf4007b0367001ec2c54007b0ad1001ec0bc4007b051b001ec0f84007b0c67001ec2e94007b0205001ec31ec007b08b9001ec2484007b093b001ec270c007b019f001ec159c007b03eb001ec0f9c007b03e3001ec2a5c007b0c63001ec0f94007b03e9001ec2a6c007b0403001ec0b6c007b0c9b001ec1084007b03d9001ec0e44007b09b5001ec2fb4007b06f5001ec14cc007b039f001ec0d84007b00cf001ec359c007b0dc9001ec05dc007b0903001ec1f74007b003d0070c20f401c3081f028a40356063600d5828d8035607c200d581f28035607d200d5821e80356082200d582328035618f600d5845c80356124200d5849d80356138600d580cf803560ace00d5854c80356153600d5816d80356193600d58191803560dde00d581c880356038200d580e680356116200d5848780356126200d584c380356137200d5825280356064e00d581c08035619d200d584e48035606d600d582f68035601be00d5807880356020a00d5818f80356099e00d584c880356036200d583be8035614d200d580be80356030204be8007c146c001f03e10007c319c001f0ba50007c0814001f0c7b0007c22e4001f09210007c24ec001f09c30007c067c001f05670007c0fac001f03e70007c0f8c001f0a970007c318c001f02db0007c326c001f04210007c0f64001f0c050007c278c001f09b50007c2fd4001f0d410007c14cc001f000f006ac351401ab0b15006ac0bf401ab02f1006ac0d8401ab00d50070c2bac01c30dc90070c240c01c3031f0070c1dac01c3000b0070c18fc078900d581788035605fa00d582b3803560a3600d581f080356153200d58191803560dde00d581f28035607d200d5821e80356082200d5819480356139200d585fa80356040a00d586028035618ce00d5849d80356124200d58068803561b4a00d5870980356120600d5823480356070e00d5870b8243201a303270068c0d3c01a303290068c146c01a303e10068c0f9401a303e90068c10f401a304110068c150c01a305670068c0c9401a308170068c042c0fe1000f82b38003e0a36000f81f08003e1532000f81918003e0dde000f81f28003e07d2000f821e8003e0822000f86028003e1a82000f81948003e1392000f81f58003e07ce000f81f18003e17ea000f82998003e0e3e000f82108003e07b2000f830e8003e07ae000f845c8003e1242000f849d8003e1386000f80cf8003e18ce000f85d28003e040a000f854b8003e0722000f80e08003e039a000f84878003e1262000f84c38003e019a000f804a8003e0e06000f81938003e0702000f80648003e05e2000f807a8003e0206000f80828003e1006000f826a8003e0a06000f80d68003e147a000f85118003e0fb2000f81ad81f2a001b001d0006c0024001b002b0006c0054001b000d0007c003c00db006d0068c0fa401a303e50068c0f8401a3051f0068c0f7401a3007d0068c0f640c41006d8084801b6087a006d8208801b608ca006d80368034617da00d18778803460e3a00d1803f80b8a00db043d0036c104400db04650036c1a0c00db01c10036c22c400db09b90036c3bc400db007f01714003e001a000f800a8003e003a000f80048003e0056000f84f18003e1172000f84da8003e001e006d81f0801b60a3e006d81ee801b607b2006d830f801b6149a006d8310801b61af2006d8490801b60722006d85d2801b6126e006d8312801b600da00d186a280346162a00d18292803460a4600d180658034617da00d18077803460d4200d180c080346188200d183fc803460c8600d1821b80346071e00d185a0831fa019703e10065c0f74019705230065c14940197051f0065c3274019705e90065c14740197004f0065c0144019706e50408401b607c2006d81ee801b607b2006d86bc801b60056006d830f801b6174a006d8312801b61172006d8526801b61242006d84e1801b60c42006d849b801b60722006d828f801b613c6006d84da801b61162006d8487801b61262006d8077801b6094a006d826f801b600da00cb83de8032e0b7600cb879d8032e0a4a00cb832a8032e073e00cb80c78032e0bae00cb80c08032e188200cb83fc8032e071e00cb85a0831fa00db08b90036c248400db09c30036c0f8400db03dd0036c0f6400db06210036c24dc00db03910036c01a400db0f3b0036c2b44073d) (ReplayFast.packedGroup 3 0x2fd0007c0bc4001f09030007c0604001f0b1b0007c18fc0789000d84f780036131a000d838280036033e000d85f88003601c6000d845c800361696000d860f80036002e000d80068003e07c2000f81ee8003e07b2000f830f8003e001e003d86a2800f6162a00ca8007c366c001f03910007c2484001f09ef0007c307c001f03e10007c1474001f03dd0007c22e4001f0b4b0007c147c001f0bf10007c2634001f07050007c067c001f00e30007c005c001f08eb0007c03bc001f06f50007c1f9c001f090f0007c008c001f04df0007c00dc001f039f0007c063c001f000f001ec371c007b0e27001ec1494007b0527001ec002c0bad000f81f48003e07c2000f81ee8003e11d6000f84f78003e131a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc1f0007c2d2c001f00e30007c2fc4001f000d0007c146c001f02af0007c0c8c001f05330007c0c6c001f02050007c0ca4001f03e10007c2484001f0d990007c1bbc001f03e50007c2a64001f0a970007c31ec001f03e90007c28c4001f043d0007c1044001f05430007c2724001f00110007c39c4001f0d450007c2c54001f08470007c384c001f) (ReplayFast.packedGroup 1 0x1c22e40007001d0001c159c000703eb0001c0f9c000703e30001c0054000700090001c00ac000700030007c2634001f097b0007c27bc001f))))
def a19 : List (Nat × Nat) := [(1,0x2aa039015c0990420180060018), (6,0xaa80f107203801a80ae050027c13208403000c005e01c), (54,0xf107203801a80ba04f018007e02f), (101,0xcb855405d02d815c0ac05400f8060011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9970004c0074001300090007c278c001f000f001dc0f840077051f001dc1ce4007703dd001dc1474007703d9001dc188400770071001dc189400770935001dc019c00770d45001dc2c5400770ab5001dc283400770525001dc148c0077061f001dc06e400770007001dc0d3c00770361001dc006400770029001dc18ec007706b3001dc00ec0ac90067800a8019e003a006780018019e11c6006785e38019e1a7a006780048019e001e006781f08019e07ba006781ec8019e132e006784f18019e00e2006783128019e0c420067828f8019e0a3a006781a88019e0e72006785818019e0dea0067845c8019e0fce006783718019e03820067838f8019e039a006784588019e121e006784988019e1a0e0067826f8019e00de0067830f8019e149a006784908019e0722006781cf8019e00ce00a98208802a6087a00a98504802a6150200a980548037e01ae00df86428037e019200df82938037e12a200df84a98037e0a1600df84ee8214a01af0391006bc248401af09e3006bc34f401af08e3006bc2f1c01af0997006bc22e401af09b5006bc2b4401af0c87006bc1dbc01af0b41006bc240c01af06e9006bc123c01af0bd1006bc179c179d00c981c88032607c200c981ee8032607b200c983108032611c600c985e3803260a3a00c9869e803260a3e00c9841f80326190a00c985a880326120600c981fb8032613ae00c980c281efa015308e30054c2f1c015303d90054c0734015308b10054c243c015309310054c29340153061f0054c0e44015300670054c10440153043d0054c2824015307210054c22e401530d3d0054c1bd4015309210054c137c0153039f0054c0d44015307e70054c315c015303490054c0e04015303630054c104c015300a90064c201c019305cb0064c1e84019300d702f7402a607b200a98310802a6160600a98683802a60c3e00a98602802a611c600a984cb802a613c600a98038802a60c4a00a98543802a6124200a981b5802a6117200a9869e802a6178e00a9837a802a6126a00a98205802a6079200a981e5802a6079e00a98213802a606a200a981b1802a6085600a98217802a607a600a98219802a607aa00a98212802a6150600a98540802a6141200a980c7802a6072200a98526802a6136a00a9820c802a6138e00a98218802a6085a00a98214802a607a200a981e6802a6082a00a98054803260a4a00c9856880326102600c98643803260ede00c982ed80326036e0e248054c28240153018f0054c3014015303910054c2484015309e30054c238c015309b50054c380401530c850054c148c015305270054c30fc0153058f0054c04ec015305cb0054c02a40835006781a88019e08ca006782a18019e0e3a006783a98019e07e2006786528019e0192006781b18019e035a006785b58019e17620067807d8019a00e308bb05fd401be0a3e006f800c801be06d2006f8747801be0052006f8589801be004e006f8038801be1482006f8318801be00de00df85238037e087a00df82088037e08ca00df82a18037e137200df806f80fc2001f09e30007c34f4001f08e30007c2f1c001f09970007c26d4001f05670007c0f94001f03e90007c10f4001f04110007c1194001f007b0007c003c01c300d50070c285401c30a0d0070c36a401c301bd0070c06e401c300170070c01cc007900d58471803561a7a00d584f18035607ca00d581f480356087a00d582088035608ca00d5803d803560a8600d58341803560dde00d582b380356153200d5854d80356178e00d5837a80356117200d581f580356038200d580e680356116200d5848780356126200d584dc8035609be00d583a98035607e200d5851980356139200d581c0803561b3a00d580818035601aa00e1815e80386065600e1849080386127600e181c8803860ef600e183a7803860b7200e181cf80386037200e180d68038607f200e185a180386132200e183b7803860caa00e1861f8038602260ad0806ac0f9401ab03e9006ac10f401ab0411006ac1a0c01ab06ef006ac159c01ab0a99006ac070401ab0465006ac26e401ab09c9006ac073401ab08e3006ac34f401ab09e3006ac01ec01ab0931006ac2a6c01ab0a33006ac243c01ab0753006ac367401ab0105006ac150c01ab03f1006ac0e0401ab04df006ac22c401ab0bc7006ac1bd401ab08b9006ac004401ab0dd9006ac170401ab02b9006ac213c01ab032d006ac06f401ab0921006ac24ec01ab0391006ac068401ab0c85006ac2be401ab039f006ac1c5401ab0131056840346116200d181f28034607d200d1821e80346082200d182a1803460ace00d18104803460022045e803dc2f1c00f70567003dc0fac00f703e7003dc067c00f70e73003dc26bc00f7071d003dc1cec00f70417003dc020400f7007b016f4003e0ace000f878a8003e13c6000f869e8003e11c6000f85e38003e132e000f80cc8003e136a000f800780346142a00d18506803461b5200d180de80346037200d1800b80346007a0073845781caa007b03e5001ec0fa4007b043d001ec1044007b0543001ec0fc4007b0465001ec1d4c007b0381001ec1a0c007b06ef001ec159c007b0a99001ec2a6c007b071d001ec28cc007b09c9001ec205c007b0d0b001ec0414007b0637001ec17040655001784f18005e136a0017858482c32001f03e50007c0fa4001f043d0007c1044001f05430007c1194001f06830007c1bbc001f05670007c2a5c001f0a990007c0704001f08b10007c26e4001f09c90007c0254001f00f10007c003c002f0a31000bc39f4002f0029000bc0b8c002f0011016f4003e07ca000f81f48003e0ace000f854d8003e1466000f854c8003e1df2000f81048003e1c92045e8004c0054001308e30004c0074001305670004c06a400130a850004c23f4001309070004c2a4c00130efd0004c00ac0013045b0004c0f84001307390004c0634001308bb0004c0f74001303d90004c1884001306250004c32f400130cdd0004c2e5400130b130004c336c001300270004c177c1a3d) (ReplayFast.packedGroup 3 0x7cb0005c002c1c3d000f84428003e0c46000f81ec8003e07ba000f81f08003e0ace000f800a8003e11b6000f80748003e110e000f84df8003e031a000f86d38076a0013001d0004c000c0013028f0004c1bbc001305670004c188c001303d90004c0f74001303e10004c2a64001303e50004c0fa40013043d0004c104400130ae90004c2a5c00130a630004c150c001304650004c0054001301c10004c26e4001300470004c0224001300f90004c32dc001306290004c153c001302590004c09dc001306fd01274000e002a000384da8000e1172000380018002611c6000980048003e1142000f86088003e17aa000f86048003e1a66098c8004c0054001300030004c34f4001308e30004c2f1c0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xccd0004c26d4001303eb0004c0f9c001303e30004c0f7c001300090005c351400170b150005c301c001702590005c191c0017024f0005c0a54001700890005c1c2c001700490005c013c0017000f0005c09dc001706410005c1ddc001700970005c06e4001702810005c28f4001702930005c121c00170bdf0005c06f4001701db0005c369c0017) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5670004c188c001303d90004c0f74001303e10004c2a64001303e50004c0fa40013043d0004c1044001302690004c2ba400130a970004c298c00130a930004c00540013) (ReplayFast.packedGroup 0 0x13001d0004c000c0013028f0004c1bbc0013))))))
def a20 : List (Nat × Nat) := [(1,0x15501c80990420180060018), (4,0x55407202ec15c08403000c003e018), (11,0x3e41e20e90720350160084), (30,0x32e83f81f80f807203801740b603601a00c003e), (56,0x3901a80d0058026412208e), (57,0x10007f83f01f00e405802bc11c084), (61,0x3a083901c00d406802e81600af04f02100c003f), (100,0x3b49970aa80fc07c03c41c80d405782b414009e04e826410808003f81b80bc004), (104,0xcba10107883801740b604801b80c0010), (106,0x32e84041e20e4070035015e09e04c82100c001c), (107,0xf807883901c00d405782b014a0a004f0274132084)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c30004c187c001308a50004c0e4400130633038a4001e197a000783418001e0dde0007821e8001e08220007828d8001e15d2000785318001e07ba000781ec8001e01e60007807c8001e001e07648001c0074000705670001c0054000700030003c05ec000f0a110003c287c000f0a210003c3144000f09290003c259c000f08930003c21e4000f0a950003c2a9c000f0c7d0003c0f84000f03dd0003c0f64000f06230003c22e4000f00350003c0024000f01990003c238c000f0c650003c3c6c000f0a310003c336c000f0007000cc116c003300190013c1884004f0a490013c2274004f07150013c243c11a5001980bd8006614620019850f8006614420019863e800661422001982b380066197a001980148006600260019858980066004e0019852083582000f08e30003c10f4000f04110003c150c000f04650003c1a0c000f01c10003c2214000f08890003c30a4000f09c30003c22fc000f0c230003c001c0033018d000cc0734003309b9000cc0fc4003304ab000cc03c41a150009800e8002600060009850f8002618a2000984b38002611260009843c800260ace0009854a8002607c2000981ee8002607b20009801a800260c460009845c8002614220009821e80026082200098232800260d06000983778002614420009863e80026154e0009800a800260a3600098574800260012001980198006608b60019800c800ee1142003b8729800ee1af6003b859d800ee1726003b82d0800ee0c4a003b803b8032a00330a1f000cc28840033045b000cc05ec00330567000cc2a54003303e1000cc146c00330a63000cc0f74003303d9000cc284400330683000cc1bbc0033043d000cc104400330c7d000cc2a9c00330c51000cc01b400330621000cc01040033004d000c400d60c3e00358526800d61242003586ab830fa00330a11000cc32f4003308b9000cc0064006b0c99001ac12e4006b018d001ac0614141d0033800a800ce003a003382b3800ce000600338508800ce0d060033850f800ce14420033863e800ce087a00338208800ce08ca0033854a800ce07c20033828d800ce0dde00338553800ce15d200338004800ce02f600338531800ce07ba003381ec800ce0c460033845c800ce18a200338603800ce130a0033838e800ce0c4200338616800ce011200338020800ce009a00338007800ce0ed2003380c6800ce00260a4c8007c22e4001f0bf50007c03a4001f061f0007c063400250009854a8002607c2000981ee8002607b2000983118002611720009851080026143e000985088002602f6000980e080026121e000984dc800261b120009851980026117600098526800261492000983128002619b60e848001c0054000709b50001c0074000705670001c000c001306230004c0a3c001303d90004c0f74001303e10004c0f9400130ccd0004c2a4c001303e90004c10f4001304110004c1194001300090007c238c001f09970007c2f1c001f0d3d0007c09dc001f027b0007c002c001f0a150007c305c001f0a0d0007c36a4001f01bd0007c01ec001f01b90007c005c001f0073001e4002e0a86000b82328002e1532000b83778002e0382000b84588002e1372000b84e4800420013001d0004c000c001306230004c0f64001303dd0004c0f84001303e50004c0fa40013043d0004c1044001305670004c2a4c00130a990004c0a3c001306ef0004c0054001309b50004c0fac001303e70004c0f8c001303df0004c0f6c001302690004c2ba4001300090005c062c0017000b0007c09ec001f000f0019c351400670b150019c09640067024f0019c2b64006702770019c2fcc006707af0019c2fe40067018d0019c2fa4006702950019c01fc1b59000f800e8003e051e000f83778003e0ace000f83118003e07b2000f81ee8003e07c2000f854c8003e07ca000f81f48003e087a000f82088003e15d2000f854b8003e14c6000f82328003e1536000f800a8003e0382000f80e68003e1262000f84dc8003e0526000f803f8003e1466000f82a88003e01f2067e8005c0074001705670005c000c001706230005c0f64001703dd0005c0f8400170a930005c00240017098d0005c27bc0017018b0005c2a5c001702690005c298c001700150005c3334001709b50005c0fac001703e70005c0f8c001703df0005c0f6c001708850005c31ac00170bd30005c35040017022d0005c06340017089b0005c2fa4001702950005c39f4001700330005c0114001700490005c002c001f0d450007c2c54001f02590007c093c001f00390007c28dc001f02910007c373c04ed000b800e8002e0006000b80048002e110a000b82b38002e0c46000b81ec8002e07ba000b81f08002e1526000b84c68002e18d6000b81168002e17a6000b844d8002e0316000b81f58002e07ce000b81f18002e07be000b81ed8002e17d2000b854b8002e04d2000b85318002e031a000b873e8002e01d6000b80698002e008a000b80198002e01e2000b81f28002e07d2000b854d8002e002a000b86a08002e052a000b85198002e09c2000b844b8002e136e000b854c8002e087a000b82088002e0812000b81478002e0dde000b80e08002e039a000b84878002e1262000b84c48002e1282000b81498002e09be000b85a48002e06e2000b813b8002e072a000b84c98002e020e000b80c78002e0fc2000b83d68002e0d3a000b81fd8002e07fa000b80938002e0cbe0b9e8004c0074001300030004c0a3c001306ef0004c159c001306230004c0f64001303dd0004c0f8400130a990004c0f94001303e90004c10f4001304110004c09a400130ae90004c150c00130a930004c2a5c001300150004c3334001309b50004c0fac001303e70004c0f8c001303df0004c0904001300090005c09ec0017006d0005c3434001700f90005c013c001700510005c011c00170d450005c2c54001702590005c191c0017024f0005c0d9c001700350005c1324001701bd0005c11fc001704870005c247c001701b90005c076c001706930005c16240891) (ReplayFast.packedGroup 3 0x3d90003c188c000f0c530003c2584000f095f0003c258c000f099f0003c29fc000f087f0003c266c000f01b50003c0edc000f00150003c001c001306210004c292417a50007828d8001e087a000782088001e08ca000783418001e03820007800380026011200098041800260e3a000984dc800260a3a0009845b80026135e0ca68003c32f4000f08850003c1a0c000f06ef0003c10f4000f04110003c146c000f0ae90003c159c000f0bb90003c298c000f08b90003c0f74000f03d90003c150c000f00070004c011c00130d450004c2834001305250004c22340013091f0004c1534001306250004c0134001300490004c336c0013000f0004c3754001302cb0004c0634001300290004c05f40013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x582a18001600fa000586868001601f2000580278001600a20005803a80016008e000586a280016141a000582fa800160a4a0005844680016123e00058291800160ec20005831280016069e0005862080016000a000980c3800260892000982b28002608a6000980168130a000f001d0003c159c000f00030003c2bec000f03e10003c0f74000f) (ReplayFast.packedGroup 0 0x1607c20005828d8001615d2000581ee8001607b2))))
def a21 : List (Nat × Nat) := [(1,0x5540720180060018), (2,0x3ab1c0ccb855407883a01a80ba057026410806401d80c003e004), (3,0xaa80bb0570180060018), (5,0x70335819742020f107201c8076037), (7,0x6af2e8155023c0f107003501760b704c81800bc05401f007c01c004), (26,0x5d007003501980940460220038018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f831b800be01f6002f8081800be0372002f801780106037a0484801fc0f64007f0525001fc01540c49003b822f800ee00aa03008017c0e04005f03e50017c0fa4005f05670017c2a6c005f0a330017c2a5c005f03eb0017c170c005f05b90017c06b4005f0a3d0017c0fe4005f0b430017c1174005f03c50017c152c005f002f035a400ce002a0033845c800ce110a003384e1800ce033e00338074800ce001200338071800ce000600338003800ce116200338077800ce004e00338498800ce121e003380e6800ce0ace003381f5800ce07ce003381f1800ce0336003386a3800ce0ce2003381f0800ce07ca0033854d800ce152e003381f4800ce18c60033821e800ce082200338232800ce0a860033838e800ce0ea6003381f8800ce14660033804a800ce07020033807f800ce020600338082800ce005a0033857c800ce03720033831b800ce08be0033802c80bca005b03810016c0fa4005b0a330016c10f4005b04110016c1024005b06830016c1bbc005b05670016c06f4005b016f0016c05b4005b04010016c1b9c005b03fd0016c1174005b01b70016c036c005b096f0016c152c005b07d90016c1254005b00c70016c0d5c005b094b0016c1354005b0373047c40026002a000980138002611620009800180026000e000982b380026150a0009847e80026120e0009854980026087a000983418002618be0009862a8002607c200098208800260dde000984e4800260012051a8013c22e4004f08a105a54002611fa0009800a80026000600098003800260ace0009848380026177200098531800261526000981f08002607ba000981ec80026150a0009821e800260822000982a1800260352000984588002618aa00098519800260056000980cd800260c420009877680026008e00098079800260026000980c68002617360e608003c066c000f08c90003c2334000f0a130003c26d4000f047f0003c11f4000f00090003c0634000f08c30003c2344000f08990003c233c000f00070013c2f1c004f0d3d0013c1bd4004f00270016c3c1c005b0bc10016c354c005b0d710016c3514005b04e10016c24b4005b09450016c2b44005b04df01cf4009e0c46002781ec8009e07ba002781f08009e119a002784648009e153e002784798009e11fa002784838009e11f6002785038009e15260027801f8009e13ce002782768009e07c60027820b8009e19be0027853c8009e089e002781b48009e158a002781ef8009e1462002782a18009e07b6002781f88009e07e6002782d78009e185e0d008003c2324000f08cd0003c066c000f0a130003c26d4000f047f0003c11f4000f00090003c2264000f08d10003c230c000f00070013c009c005b0d450016c34e4003300190014c00a4005b00550016c0164048d002980ea800a600a601d28013c188c004f03d90013c066c004f08cd0013c2324004f0a130013c26d4004f047f0013c2a7c004f08ff0013c23f4004f09070013c23ec004f0a070013c0f8c004f0a790013c0f7c004f04210013c0154004f00590013c107c004f041d0013c260c004f0cb10013c222c004f06f10013c04f409490009855e801e2000f019b0003c2324000f08cd0003c284c000f09b50003c11f4000f01b90003c11fc000f08850003c0014000f00070004c057c0013004b0004c354c00130d710004c351400130d390004c01e400130ec10004c1384001304df0004c2b44001309930004c0064001300270004c226400130ed90004c0024005303df0014c2aa407c5002780cd8009e119a002785098009e0096002783118009e1192002781ed8009e1b3e05b0800cc075c00330255000cc017c0491000983118002607b2000981ee8002607c2000981f28002607d2000986848002600ca0009802a8002600a601d28003c066c000f08cd0003c2214000f00050003c188c000f03d90003c2324000f0a130003c26d4000f047d0003c2a7c000f08f30003c2404000f08fd0003c241c000f03e30003c2abc000f03df0003c1084000f0a790003c0164000f00550003c1074000f041f0003c059c000f03930003c11840dcd0005845c8001611a2086a8001c00540007001d0001c159c000700030002c06d4000b099b0002c21fc000b0a7f0002c267c000b09630002c257c000b08750002c2bec000b0c530002c10f4000b06830002c0f84000b04110002c1bbc000b03dd0002c1194000b05430002c0f64000b06230002c22e4000b00050003c0664000f08e30003c23bc000f0d370003c2b2c000f0bad0003c284c000f0a7d0003c1c74000f07530003c1894000f01cd0003c24c4000f08d90003c28cc000f03f10003c338c000f03810003c1884000f00070004c116c001300810004c28ac001300f30004c040c001301050004c3a3c0013058d0004c187c00130a4d0004c357c001309210004c270c001305b9053d4001e003a000782b38001e00060007857d8001e07c2000781ee8001e07b2000784b18001e000a000784af8001e0c460007800a8001e10ea0007843f8001e11c60007853e8001e11b2000786718001e0c420007853f8001e18a60007821e8001e0822000782328001e1a6e0007838e8001e1466000785098001e039a000785d68001e0c4a000784778001e1596000783a98001e132e0007845c8001e1336000784cf8001e1772000780da8001e110a000784448001e0f46000784e18001e0a3a0007839d8001e031a000785268001e1a0600078079835da000b001d0002c159c000b00030002c2bec000b03e10002c0f74000b03d90002c188c000b0a7f0002c10f4000b04110002c1194000b06830002c1bbc000b099b0002c267c000b0bb90002c314c000b095f0002c258c000b087f0002c06d4000b00150002c146c000b0a630002c2ba4000b00070002c116c000b00050004c188400130a490004c303c001309ef0004c2fc400130e550004c067c0013071d0004c1474001307650004c28cc001300f90004c1f4c001301cd0004c351400130a0d0004c35ec0013088d0004c032c0c49) (ReplayFast.packedGroup 3 0x41857c801061a8e004184f180106136a0041844280106136e0041845c80106072a004186638010601fa004184c880106112a004180b280106105e0041837380106073a0041809a801060b0207808019c0054006700090019c278c006709b50019c2214006708b90019c000c006700070019c159c006700e30019c03a4006709c30019c067c0067002f0019c351c006700330020c19c400830a9901f0400be002a002f8001800be000e002f8458800be01de002f8498800be121e002f80e6800be0ace002f80cd800be0076002f801f800be07ba002f81f0800be07ca002f854d800be07d2002f821e800be0822002f8232800be0a86002f838e800be0ea6002f81f8800be1466002f804a800be0702))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x18d0022c03bc008b01cd0022c066c008b00950022c03cc008b00ff0022c040c008b01050022c00b4008b0af90022c06e4008b06370022c0104008b02df0022c004c0571) (ReplayFast.packedGroup 0 0x22c2a64008b09470022c24ec008b))))
def a22 : List (Nat × Nat) := [(1,0x2aa0180060018), (2,0x10007082f0160099), (3,0xaa80f10708210062018), (4,0xaa810107203541760ae04c82100c0018), (12,0x2b81580a804c0240062018), (19,0x7882ec13e099), (20,0x2b015009804800c405e018), (22,0x1a1c2f81780a703c41da0e407002b410007f03e81e40dc064030015007c00e), (23,0x55408083b81a00b6056026412008403000f805e018), (25,0x15502020e405d82b8140099042018005e018), (29,0x7002d815809003000d806202f), (31,0x5f8056024006202f), (32,0x3c41d80e406a02f81760b705802b815a09c04c8240108036), (34,0x1ac0d5e68732e95502020fe07883901c00d405d82b815a0a104f026412008403f81f40f207403001780a803e01880bc01c004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1979 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1979 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1979 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1979 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1979 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1979 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1979 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1979 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1979 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1979 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1979 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1979 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1979 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1979 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1979 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1979 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1979 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1979 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1979 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1979 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1979 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1979 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1979 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1979 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1979 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1979 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1979 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1979 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1979 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1979 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1979 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1979 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1979 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1979 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1979 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1979 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1979 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1979 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1979 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1979 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1979 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1979 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1979 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1979 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1979 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1979 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1979 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1979 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1979 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1979 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1979 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1979 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1979 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1979 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1979 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1979 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1979 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1979 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1979 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1979 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1979 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1979 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1979 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1979 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1979 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1979 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1979 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1979 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1979 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1979 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1979 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1979 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1979 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1979 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1979 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1979 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1979 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1979 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1979 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1979 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1979 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1979 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1979 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1979 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1979 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1979 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1979 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1979 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1979 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1979 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1979 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1979 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1979 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1979 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1979 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 59, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1979 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<6139) : outRef i%2≠0 → outRef i/2<1979 ∧ newAt (outRef i/2)=i := by
  by_cases he0_48 : i<3072
  · by_cases he0_24 : i<1536
    · by_cases he0_12 : i<768
      · by_cases he0_6 : i<384
        · by_cases he0_3 : i<192
          · by_cases he0_1 : i<64
            · have h := routePg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases he1_2 : i<128
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · by_cases he4_5 : i<320
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
        · by_cases he6_9 : i<576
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
          · by_cases he9_10 : i<640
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
      · by_cases he12_18 : i<1152
        · by_cases he12_15 : i<960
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
        · by_cases he18_21 : i<1344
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
    · by_cases he24_36 : i<2304
      · by_cases he24_30 : i<1920
        · by_cases he24_27 : i<1728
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
        · by_cases he30_33 : i<2112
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
      · by_cases he36_42 : i<2688
        · by_cases he36_39 : i<2496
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
          · by_cases he39_40 : i<2560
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
        · by_cases he42_45 : i<2880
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
  · by_cases he48_72 : i<4608
    · by_cases he48_60 : i<3840
      · by_cases he48_54 : i<3456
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
        · by_cases he54_57 : i<3648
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
      · by_cases he60_66 : i<4224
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
        · by_cases he66_69 : i<4416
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
    · by_cases he72_84 : i<5376
      · by_cases he72_78 : i<4992
        · by_cases he72_75 : i<4800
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
          · by_cases he75_76 : i<4864
            · have h := routePg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
        · by_cases he78_81 : i<5184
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
      · by_cases he84_90 : i<5760
        · by_cases he84_87 : i<5568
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
        · by_cases he90_93 : i<5952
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<6139 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<6139 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<6139 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<6139 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<6139 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<6139 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<6139 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<6139 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<6139 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<6139 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<6139 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<6139 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<6139 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<6139 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<6139 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<6139 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<6139 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<6139 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<6139 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<6139 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<6139 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<6139 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<6139 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<6139 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<6139 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<6139 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<6139 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<6139 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<6139 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<6139 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 59, newAt (1920+i.val)<6139 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1979) : newAt i<6139 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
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
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
      · by_cases he19_21 : i<1344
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
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
