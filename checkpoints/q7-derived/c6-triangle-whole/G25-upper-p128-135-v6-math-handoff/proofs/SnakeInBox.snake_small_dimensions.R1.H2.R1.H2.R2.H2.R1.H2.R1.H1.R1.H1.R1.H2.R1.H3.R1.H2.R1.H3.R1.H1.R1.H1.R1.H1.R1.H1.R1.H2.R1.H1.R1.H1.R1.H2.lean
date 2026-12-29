import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x841a0cc35c07831dbd08439b0f4a393ce4e3f84e5b3968f353cd0e3b84160ed832e0b23f98fe084120df3ae0eb10ad4eb90ad0eb53acc2b13ac8d8a05d0d963630170362c5b324220dd82be0c782b82a3261c2a226107331ec01671e90165059209210a414f0a1441b105034c08d0139 else (if page < 2 then 0x4f653d64f542bf517e0cf09082414f3417c05e53f64fd41014f813d803f13d14f3e13384b2122845e10883c20e3833a0b52ee4bba40ccbe32ef10883115079313507c313d07e4b64fef2dd8ff52da51313fa4b7b3ff11583fb92332dd4ff444c2121845a107838a0cd48d895e3a6a120 else 0x40855285490f5d3da94ac3da166e5990e813a00e8a5134e87512ce865129657859a15684d60e68344b8a543d5122e2551354395112a8ca975288a962a855c752755b724c093c24bd44524b944424dc61353f143b50ea13e54004064fc440c11144445459401518444254054fb8390359)) else (if page < 5 then (if page < 4 then 0x4df9385588938858916255aa218d863218a860214384e613284a611f843e0f883560bd862e18985fe142843a0e9576d250494925e57352514975262573d673862215885060d345a5171569916845c15a556a165d85f6167855e14084da126847210c839e0d2403500a548d00b549500c else 0x6afdabe6a79d9b6abdd0364a5928649d92675f992475f58c262fd83e60ed83a73f5a4f6939a626985a6f69b9b836901bfb6969bdf6f6dbda6459bd66449b3b60a98296cc1b2f6a118ae62858a06631998663998963c58ef62998a8629d808601d37b4df1383588137d4e116214e1d6a5) else (if page < 6 then 0x7e4d9e7535953554fd53955059a4668df416689f3f7cf99a17cf5f3c7ced92f64b5f827e058c7631984561118437d5d3ee4fb1c784e9d3ae4e8d3ab4e913b54e953ad7889e1e4ec9c51715dddc7139c5a7155c607141e527159c59442d112443110d78c1e456b31aa26a85ab76ad9a9a else 0x1f0874c187435e0b0424805fa03080c5f2780d606c80c9f2880da03781ba0808089eb57ade017805a019802e0587965ffe7969ffd78aa05377c9def77ddfc977c5fcc7f21fca8185db976e1fb17ec1faf7df204a71b9c6d7efe01c7085c207e960076f0dbb96f01adc6b7dade7db5add))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x213884d210483f20dc83220ac8252088814203c80e1fe07d31abc6b11ab468f1a2c68419fc65913cc4ca7cb93c35bbd6ed5b9d6d95b556c15af56b35a3967d59d16695979649589d5f357795d056fd5a955814ad51a544f50212f34aad1c142990273db0ec83698d553218b9b2a9099c else 0x3724dc736c0dab3414d033384ce33360cba32d4b432d00b452d04b3a2cb0b0e2c04afb2b6cac228f8a3d28f0a312860a10283ca0e2844a0c2828a0728109fa27d09ef27949e027609d627489c927109c0226088e223488c222c88321c086d21a4864218c861219885f217485a2158852) else (if page < 10 then 0x3eecfb83ebcf9f3e74f9c3e64f923e44f903e50f8e3e34f8a3e0cf7e3dd8f713cb0f293c90f233c88f193c40f023bf4efc3becefe3be8ef93be0ef53bcceeb3b84ed43b4cecf3b2ce223880e1f385ce103818e053810e0237dcdf637d4df937d0df337c8def37b8de63794dd93760dce else 0x50b5428508132b4ca13274cbd32d4c953294c8131f4c793214c713184c5d3164c693154c4d3044bf12fb4be92f94be12f647f11fb47e51f347d11ed479d1dc474d1d247251c8471d1cb47151c4470910143f10f343ad0df43610da43550d443410cb43210c73f28fc43f0cfc23f04fbd)) else (if page < 13 then (if page < 12 then 0x4f786c357395a15630a923d4ca892a40f524874a8e3d3921b24a0e72245d1b8249ce712480e6e44b474a355074046ccd4d43050c03510cb11cd469d197464f19382a70a1816804ec0e0033a1cd871d6db5b2d6c85a5d6955a79614584960e5811603580960552c948d523148a51e542e else 0x703dc1776b5c14756de8d6eadd5a791dd547919afc7395b0d7385b107381e8a78d9b0f737dcd66c1991763c983f603d80d60298105ae96b15ab4ec73b1566f3684da5501d4055960d504f913e34f8963f33f167233ed65c33e9643590163c266c99826655c957187c11efd5a04f853df) else (if page < 14 then 0x44457ff6ab195579b09626761fae2f40bb573acfdc7db0fd94188c270b98d693088dff50e607c78d607381c6070762dd8f7e39d8e7e3605d7636059743dd127d79d118139d107d7204b812605e813e04c810dbed7e25b4a6d19f5b6d25ffc7d69ff87d1e0187ffdff97fa97827061dae else 0x4490fd03cb8e2d4d91214587956c56754f3226d65558e963957115c3560558052416915a9166c59ac04c50cd6cd5b256cf5aad6aa5ab13677c1930c53a5e9e486112a5bad6e387321ca87161c486f61bc86ee1b986e21b786da1b586d21b386c56dd00d11be50c9986714ded448b40e9)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x29258ac677d58f3d5da544e44c365b8956200c089a5bfd62881e5ed82a8158b4ca8be27be15205640b8c54296f52d220786fccf543f3102f57dd0564a2ce8e54746273328c8d2de92103ce0f6486fd01024c981e257006c7865d517bd91bc717dbf46398631003064718f87161c4c71b else 0x6d5db5607e15ad66e5849674d9d4615984864e1847726de1a7861e807bcdef766f99b666dd9c6600587872edf63747dd1d747996d65a1964765dd927f15eed638601a5ba57d7079e1c800d8d23460dec749c11ae657d9181e716f4711da9f2591dca6b214a758be1c16c4d78938d8a47) else (if page < 18 then 0x579128d0f7803e309554430b0d0e349431607c41ee0c711a546b433512f52c74b243b70f643d8419506841a43ec0b2c1c407002e01bdc2e766cc4ad6b1da6979dddcb6cadca17f341c77c1d94b7c29f0980bd88761e5cf763a196375ddd1465fde8979fde816f3e0237b55ef97b65ed7 else 0x359c8ca1bd5029497119c09907961e507933ab478e3aa593f306d2404ae9ca0698d2566545394642ccbe6ae9117615da570739c8e67099da7a3de435fe18de75e98e379018da7a6de995d55fe02ee19332f2873839d09001bc105a40047bd468505d0abc296349c706070410908311a9)) else (if page < 21 then (if page < 20 then 0xb156335a86d35ad21c94aed0af767d629559956954303c254152544955c9e5931570542093f57e5fdc3df163b3f45365485543453d14923cc0e2f53d561d571536648591263f4943555b4dbf57ed5c047311cd0779ebd55a156f6a0cfe54a3c2ef3ed096c5f68e9c60b93b7073d6d1 else 0x3d44e4075c504554340f946d91146f853b96dad52a540d11858ca07668b5506256d1525a8908649210503f8d62e41703e7494d6531bac199420d1490aa8d9f3678120148961c4ad150917ec07c1600f66716d416505dbfe04401ed65808ba871913f019c2dd446d62d1b5c07b29e5521) else (if page < 22 then 0x419c29a497c700493ce793d59c5d4478b91648816b4470e234de0e4307ec8a35b7169f4c8da5d13d07fe26c87e574c169c3890fc67eadfaa78b8d0a76443e91e050300bb41bb01883cd0fe02062ed8ebd4ae5ae748c523229d83bc0bd0e920fe4e773044bfb1c0c3a0491c1f234b4d2b else 0x4b911a6425119253f559211181606d65c793b25e9324b010729c420723c406f66c83242f5522a411d04830315073568da74b019cc4b612db546d52774f53965a4162b58cc1e224753720b38d0f2594bdb0874bf30930d783448bdf258c5a405fc1e367142eb259877150988cb0c1523f))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x559cb4a2928a137831d5077d1fc63284ca275a5fc777b96fc80e5637773883e7a584030df198071718d639a5a2c4240ba27045bd01bd867a2fd184b23fce4507dcc1924d10926f15e0449f016f468c61541796312edd4ff648d6265b15f347d80d715650772592950218512e51ba4105 else 0x2ef52a4424480142083d02e6900334c94c52a519c42f3ce7c673919933695986a4df2134348a16c91a755a8de17040962a0e1dcd578e53986f5055c7b489596990a6e3c7910e4dd95930ba102e2f940a409e07de2f20bc3717977e27a9009547c9333069a2a7b88bc4148d2fd4c3889d) else (if page < 26 then 0x3f14f953c7d5ea5cb886768c59bc62697345f9972c5ded75f71bd7387945e4c66b1ee464d57361935c705fed73a5cd59af71a9fdb5bd914e04193dc3028be06ca987061519735c20e9d7ba13b873c94fe0e912bf5ca1ef44660da2414819a0f8470240c9fe175e123e5940d5657e15b1 else 0x40b084040e522c63e152b542d91b54b5c2f586d257489c9093f58c4840acc704e65a394dbc19825a503f5b79e655c959bd566877f5d49aeb4ee92285c599575c401cd5bc17695c1d7175d257005cc193e5d397115a80b4c012989b5d357315cbd9e45328bd237599b1320da6d66b9a70)) else (if page < 29 then (if page < 28 then 0x18283ed4e252ad1675dc917a900e4e2c3c858696e14dfd52e44251910c4d5d1593d5951b4607754992cf429c30135d0b8b0a7dd166344e9b7f0d4934d74099751d6ec4614b846a75dbd5f6e07a1b418515a8518856cd51a38b1de3486404b57b094b401cc8770c13970cb551740f902d else 0x74a1a5f546504a2a106f87a5518c7c41ee95d41ac565d88b9493037e6578feb5d9101b36801b16ab891420a806d72f110740192d76971504390537a3d948c369d1a9c2321dc070c56cc5a6521e4b892a64848a3f4c896066b612a8582d2a73e24e4a5b51de23d113b124f96ce451c4f6) else (if page < 30 then 0xf2527344f90db48e88f649c5b6018cc96e44ec2f92d7d0ab0fd52c324a503d2f303784af4bdc618913d07d48a223bcb4b4da9d60706491e40d4e65410020022dd43c07f4e3a079513c281570127b122164f12245ddd76268d420307b08f54410ff77a19eef39e08b822801d43cd9238 else 0x8739f6555855f481ca07581d0b7400c58f93fb56a7015df2614ed3dd53dd3db01e1235461d1845b4d1335ba84104e3d70523f9723301007f2ef903c4105142)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x4109bfe6aed06207312f620950765ec214f24757a4631429b3b8d26a57e99df643970324b1827404614f40ad7b149a49626ed0914409102639190962fa91ee394d2a54088c513568f823958fcb57b81125aed06f000169f72d8eac00cd6f44254104081017568118775b9ce826801ffa else (if page < 2 then 0x74be14f450502f7b09e7b50fd669082d082466894f49b09202e7da0252fcc0a2fc9021569409e853d03149d86e03ebd9fe5b09ac823b1d0665c214f1fd08b8072881665716e34d793477f212b54d8ca6c6574b7c6ae88a93f912a2853d4dd636d02845c41ea853d6e2318a14f3774202 else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f2720a614cfd6ec5bb951c50d55f24d855326744bfa30396a685016b5)) else (if page < 5 then (if page < 4 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f) else (if page < 6 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853d899853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853db2f853e14f853e14f853e14f853e14f))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f) else (if page < 10 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f)) else (if page < 13 then (if page < 12 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f) else (if page < 14 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f) else (if page < 18 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f)) else (if page < 21 then (if page < 20 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f) else (if page < 22 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f) else (if page < 26 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f)) else (if page < 29 then (if page < 28 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f) else (if page < 30 then 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f else 0x853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f853e14f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x137094cdc2333605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d8070037019009802d0207102080c788104062029e204101880b7880c405a0298203101680a78810406202fe203101780a6080c405e029e203101780b6080c405e02dc405e02d014cbc2532f08fcbc2332f088f103780c405f0407e031017cb42532d08efe03b01780af101780b4057ac05e02b005eb01d80bc057d80bc05600bd603b01680af580bc05a02bbc05a02b005f602f01680af101780a404f9c05e027003e701b80bc04f9c05e029013de029013801f701780a404f84082021008e102080840331f08ec7c2231d08cc74223d807c03600bb603b00e806ed807403600bec03e01d00dc201900b8056b80dc03e017ae01f00b801eb80dc032017ae01900b801f700c805c00f0f086cf017807c01f3c05e00f003cf017803c0173c05e011007cf00f804401f3405a01d006c9014806401348064012007,0xadd0ac70ab10a4d09e909850956092808fa08cc089e08700842081407e607b8078b0775075f07490733070506d706c106ab067e0651062305f505c8059a056c053f051204e504b70489045b042e040103d303a5038f03790363034d032002f202c40297026a023c020e01e001b20185016f0141011300e500b70089005b002d0000) else (if page < 2 then (0x36817409a045da0510268116e814409a045b604f025802f5816c09e04ba484674812408a009b2049022802748144092045ae04f023801e7812408e007ce04f024811eb813c092047c5032811400b8a06502a8117140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0070020a0030010004101e00e0060020c1040810406382041018808704082039018e0810407a021c102080f40638204101f80870408203f018c081fc08203ffe03f01b80bff80fc07601ffe03f01d80bff01d80bc03ffc07e03b01bfe03b01b80bff810407e01ffe04101f80bff810407e0378203f01b80bff810407e03b8203f01d807e080fc07602f8203f01d80de7612f9d84b6761299d847676119fe07b01f80ee740ba01f00f0076032015006a740ba03d00f807803b01900aa6e12f,0xb860b580b2a0afc0ace0aa00a8a0a5c0a2e0a0009d209a409760948091908ea08bb088c085d082e0818080207ec07d607c007aa0794077e0768070406a0063c05d805740545051604e704b80489045a042b03fc03ce03a003720345031702ea02bc028e02600232020401d601a8017a0164014e01380122010c00de007a00160000) else (0xfe07103780bff81c40de04fe206f035813f881b409a02dfa07103680b7e81c40da04de206d03580b7e81c40da06b8103c81c40d3e40d2049014f10348124053e40e2069014f903881a4093e40d2067014f9034819c093c40d2067014f1034819c093e40e2069033d8429f610a4d842776108ed84233fc0be04f00fff02f815c09ffc0be05b027e102f813c03ffc0c205f027e102f815c09f840be05b027fd030817403b840ba04d00efd030817409b740b604d00ee102e816c03bf40c205d02de102e816c09b020790308167c8164092019f206102c806708164092019f206102c8126c815c092019f205902b8127081640ae019e20510278047881840a204fe205102781270814409e049a78507881bc0a204fa701b80bc050027812808c00ea703380dc05e028013c094046a703380dc05e028013c08c00ecf037813c01f9e05f027803f3c0de05f027e781bc09e047cf02f813c0979e051027803f3c0de051027e7817c0a204fa68476e813408a00d,0xb840b560b280afa0acc0a9e0a700a420a1409e509b70989095b092d08ff08d108a3087508470831081b080507ef07d907ab077d074f072106f306c506970669063b060d05df05b105830555052604f804ca049c046e0440041203e403b60388035a032c031602e80284022001bc018d015e012f010000d100a200730044002e0000))) else (if page < 5 then (if page < 4 then (0x4081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20618103f81f40c30207f03e81c6fe17dbf85e6fe171bf8586fe141bf84eefe137bf84befe12dbf84a6fe11fbf8466fe111be85e6fa171be8586fa141be84a6fa11dfa07b03a8177d81ac0b603bfe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbc85c6f2149bc8506f2119fe07702b80dff81dc0ce037fe077033815fc81dc0ae037f207703380dfc81dc0ce057fe07903b815ff81e40ee067b88586e214fb88526e2141b884eee212fb884b6e2129b88476e2119fe06f02780bf7819c09e02ffe06f033813f781ac09e02ffe06f035813f881bc09e02f,0x86f0840081107e207b3078407550726071006fa06e406ce06b806a2068c06760660064a0634061e060805f205dc05c605b0059a05840556052804fa04cc049e04700442041403e603b803a2038c037603600332030402d602a8027a024c021e01f001da01c401ae01980182016c01560140012a011400e600b8008a005c002e0000) else (0xf105882bc123820b10578246c415e0a9048f882c415e0adb105782b41237e0af055829fac1760ab045f582bc15608bbb05782ac117d60ad055822fac15e0ad055d782b415608bbb05782b4157d20b90548227a41520a7044f382dc14e087e7054829c10f6e0a9053821f9c15e0a9053f08284132091c10508264123c20a104e82470414209d048f0828413e091c1050827c123c20a104f82668413e099048f0828413e09da104f8274123be0bf04f826efc14209f04dee82f413a09bdb04f826c1177609f04e826e7c13a09b045eb82dc13e097d704f825c10f6e09f04b821f5c13e09904bdb827c132097c10588284123a20b10488226c412208d044d0824411a089b1056824411b9a0ad04e82373415a091046e6827412208dcd04882341173a091046822e84132091044e48264122089a904c824411352091044821e64122089043c081c40c20418103c8184083020790388106040f2071030c081f40c20418103e81c40830207d0388186040fa079020c081f40f2071,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x3841a20cf066f703781a00cf065031811dbc0d0067832818c08e0276f833c11e04fef067832c09f9e0cb063813fbc1a20cf027f6833418a08ddd066831411bda0dd06683174419a0c5046f6834419a0c5dd068833418b9a0cb0628237b419a0cb062ee83341960c5d1066832c18bd60cd065822f3c19a0cb045f5833c19a0cbdb0678334197d20c90628227641920c5044f3835c18e087e7067831c10fae0cf063821f9c1ae0cf063ea833418a045d5064831408b0006082f81780b80580282020c10508106020c10588107041720a1020e082e4162041c105e82840830106082fc083820bf05081070417e0b1020c041820bf058e082fc1720b1c105f82f4083fe0bf057827ffc17e0b704fff82fc16e0afbf05b82bc13ffe0bf05d827efc1760b704fff830417e09fc105f82bc13ffe0c105f82df0417e0b704fe082fc17609fbe05c02dc1640a604b00dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f705f82dc167ee0bf05c82dfc41820b1048f882c4152091c105882a4123e20b10568247041620ad048d882b4152091,0xcd60ca70c510bfb0bcc0b9d0b6e0b3f0b100ae10ab20a830a540a2509f609c709980969093a090b08dc08ad087e084f082007f107c207930764073506de06ae067e064f062005f105c1059205630533050404d504a604770448041903ea03bb038c035d032e02ff02d0027a022401ce01780149011a00eb00bc008d005e002f0000) else (0x12e0179500ac880463401b1600b89004c3801e020f90788386020fd0788386020fd07c8306020fd07c8386020fd07c83c6020ff0788386020ff07c8306020ff07c8386020ff07e8386020ff07e83c6020ff07e83e6020fd07d8377ec1d60db05dff83ec1b60bbff07d83ac1b7fa0fb075836ffc1fa0fb06dc041f20e906cc041f20f7074fb839c1ae0b7ff07b839c1aff20f706b82dfe41ee0e706bc041e20e9058c041e20ed074ff83bc19e0afef073833c15ffe0ef07382bffc1de0e7067f883bc19e0afff07883bc19fe20ef073833fc41de0eb067c041fa0f1076fe83b419a0adf1076833415bfa0f10768337f41da0eb066f883b41d60cdf1074839c193f20f1074839ffc1be0cf04ff0837c19e09fff070837c19f0107e83841bbfa0dd0668277841ba0cd04efe83841ba0cd8083e41c20d9f90708364133c20d90648267841b20d704cf88344192091f10688334123c20d10668247841a20cf064e8833c19a091,0xb1d0b080af30ade0ac90ab40a9f0a8a0a5a0a2a09fa09ca099a096a093a090a08da08aa087a084a081b07ec07bd078e075f072f06ff06d006a106720643061305e305b405850556052704f804c9049a046b043b040c03dd03ae037f0350032102f202c3029402650235020601d701a801780149011a00eb00bc008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xc805d026009003a00c6002e813004001d00630016c09802000d8031740b604c00e806c018f005702600e002e00c6002b81300400170063c015809803800b0031800ac04c0100058018ae056026005c02c00c6002a01300400140062b815009801700a0031580a804c00b0050018f004f02600e001e00c60027013004000e0063f018007c020004fcc180040009f803000e0040009f802b00e002c009e002b008002c009f802a00e0028009e002a0080028009fc02600f0018009f983001200400087982b012002c008714189c5022404103fe07ffd03efd81efe40f3ee077f503af981cfbc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f440a39a04dcb025e481271c08f7e03fbd01edc80e6c40635e02fad016d580ae9c04f4a025a1010cf807e7403b3601b,0x994094b090208b90870082707de0795074c070306ba0671062805df0596055a052b04ef04b30477043b03ff03c30387034b0335031f030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x6002b815004001700a2d815c0a801b00b80516c0ac05400d8058028ae05602a005c02c0147f03cc0fc023f807981e0047f80c003e0100047e60c0020008fc017407001d008fc0158070016008f00158040016008ff81f809e03f01f003dfc0f804f01f80f001efe07982780fc01ef807982780f001ef307802780e001ef007002780e006000f79830013c04000f7982e813c03a00f7002e813c06001d007bcc15809e016007bc015009e03800a003dfc0f004e01f80e001cfc07802700f807000e7c03c01380780380073c01c009c0380180039e00c804e01c009001cfe06002700fc04000e7e030013807c0200073e018009c03c0100039e60c004e0100039e00c004e01c008001ce006002700c004000e6403001380480200073cc17409c01d00730017409c02000e8039e00b604e01c006c01cc005b027008003600e7802b813807001700730015c09c02000b8039e00ac04e01c005801ce005602700c002c00e6002b01380400160073c015009c03800a0039800a804e010005001cac054027005802800e7f03cc13007e00c7f03c013007e0380063f01e009803e01c0031f00f004c01e00e0018f004c01cc0e0018f007002600e006000c7f032013007e0240063c019009803801200319c0c804c0138090018fe06002600fc04000c7e030013007c0200063e018009803c0100031e60c004c0100031e00c004c01c0080018e006002600c004000c6403001300480200063f817409803f00e8031e00ba04c01c0074018,0x112f10e6109d1054100b0fdc0fad0f710f420f060eca0e8e0e450dfc0dc00d840d480cff0cc30c870c3e0c020bb90b700b270ade0a950a4c0a0309ba0971093508ec08a3085a081e07d5078c074306fa06b10668061f05d6058d054404fb04bf0476042d03e403a8035f031602cd0284023b01f201a9016d012400db009200490000)) else (if page < 10 then (0x1f00e005701e00c002ef007002b80e006001778033815c07002700bbe01900ae03c012005de00c805701c009002ee006402b80c004801766032015c04c02400bbf81800ae03f010005df80c005701f008002ef806002b80f004001779830015c04001778030015c07002000bb801800ae030010005d900c0057012008002ef005d02b80e003a0176002e815c04001d00bbc016c0ae03800d805d800b6057010006c02efe07982b00fc02cf807982b00f002cfe07802b00fc0700167e03c015807c03800b3e01e00ac03c01c0059e00e005601c00c002cf306602b009802cf006402b00e00480167f030015807e02000b3f01800ac03e0100059f00c005601e008002cf306002b008002cc005601cc08002cf006002b00e004001670030015806002000b3201800ac0240100059e60ba05600e8059800ba056010007402cc005b02b00800360167802b815807001700b38015c0ac03000b8059800ae056010005c02cb605702b006c02e0167f03c015007e03800a3e01e00a803c01c0051e00a803981c0051e00e005401c00c0028f006702a00e004e0147f032015007e02400a3f01900a803e0120051f00c805401e0090028f006402a00e00480147f030015007e02000a3f01800a803e0100051f00c005401e0080028f306002a0080028c005401cc080028f006002a00e004001470030015006002000a3201800a80240100051e60ba05400e8051900ba0540120074028c005d02a008003a0146002d815004001b00a2e816c0a801d00d8051e00ae05401c005c028,0x11b11168111f10d6108d10440ffb0fb20f690f200ed70e9b0e520e090dc00d770d2e0ce50c9c0c600c240bdb0b920b490b000ac40a7b0a3209e909a00964092808df0896084d081107c8077f073606ed06a4065b061205c9058d054404fb04b20469042003d7038e034502fc02c00284023b01f201a9016d012400db009200490000) else (0x7e03e019007c03c0123e01e00c803c01c0091e00e006401c00c0048fe07e03000fc07c0207f03e018007e03c0103f01f00c003e01e0081fc0f306001f8081f80f306001f0081f80c003e01cc081f00f306001e0081fc0f006001f80e0040fc07803000f80700207c03c01800780380103cc1e00c00380103c01800730380103f81c00c003f0180081f80e006001f00c0040f807003000f00600207983801800600207003000e60600207803801800700300103cc1980c00260103f81900c003f0120081f80c806001f0090040f806403000f00480206403000e60480207803201800700240103801900c00300120081fc0f305d01f8075f80f305d01f0075f00f305d01e0075fc0f005d01f80e003af307802e80e003af307002e80c003af007002e80e006001d79833017404c01d7c032017407802400ebc01900ba0380120075fc0c005d01f808003afc06002e80f804001d7c030017407802000ebcc1800ba02000ebc01800ba0380100075c00c005d018008003ac806002e809004001d7f03cc16c07e01b7f03c016c07e03800dbc01c00b6038018006de00ce05b01c009c036f006402d80e004801b7e030016c07c02000dbcc1800b602000dbc01800b6038010006dc00c005b0180080036f305d02d8074036e005d02d80c003a01b6402e816c04801d00db001740b602000e806df80f805701f00f002efe07802b80fc0700177e03c015c07c03800bbe01e00ae03c01c005de00ae03981c005df80e005701f00c002e,0x112f10e6109d1054100b0fc20f790f3d0f010ec50e890e400df70dae0d720d360ced0ca40c5b0c1f0be30b9a0b5e0b150acc0a830a4709fe09b50979093d090108b8087c084007f707bb0772072906e00697064e061205c90580053704fb04b20469042003d7038e0352030902c00284023b01f201a90160011700ce008500490000))) else (if page < 13 then (if page < 12 then (0xb2055022db009f302ddb02bf302afd01e8077e80f405be80b403b0407a01d8203d016fd01e80efd01d8077d01d80b6080f4077e4072019f2039014f202900cf902080e6080e403304072029e406e019e406e0298203901bf500af5012ca015f4073980979019f6037019da029012d6023e806402b9804f6013b804ea0139601b005cb007802e700b801e7004801e2805400b1401a005ed4757e2c703fe07e03cc0fc07cfe07c03cc0fc078fc07c03cc0f8078fe07c03c00fc0780387e03e01e007c03c01c3f81e60f003f01c3f81e60e003f0183f01e60e003e0183e01e60e003c0183f81e00e003f01c00c1f80f007001f00e0060f807803800f00700307983c01c007003078038019c070030013bf81e60cc03f0133f01e60cc03e0133e01e60cc03c0133c01c00cc0380180099fc0f806401f80f0048,0x9bc099b09870973095f094b092a090908e908c808a70886086608460825080407e307c307a2078107600740072006ff06eb06d706c406b1069e068b066b064b06380619060605f405e205d005af058e056e054e052d050c04f404dc04a00464042803df0396035a031e02e202a6025d021401cb018f0146010a00ce009200490000) else (0x17a0ad04ee082f413b820bd056de82ec13bf20b9054fc8304173820b904ce082e4153f20b905bdc82dc153820b905bfa02f01700b20520253d414b4a095bd052dc8256e414b7a0b9f5059d98256cc14b5a0a9052ce826412b5609b045cd82341178e0a7043e3822410f4e089043cb822410f16087fa07903afb039f5039fb03580af681ac057ec0da06bce047013f7033809fb819c08fa40ce047ee069033e50228097a819408bb40ca045d2065022f503481975808f981af3808f9819f2808f981975819738197d816c0376c09601bba05b00dfb02e816ef81740b7dc0ae017b205700bf702c815fa815408b740aa045,0x781075f073d071b06f906d706b506930671064f062d060b05c205ad05980583056e05590544052f051a050504e304c1049f047d045b0439041703f503e003bf03ab0397037603550334031302f202d102b0028f026e024d022c020b01ea01d601c201ae019a01860172015e014a0129010800e700c600a500840063004200210000)) else (if page < 14 then (0x3cc1700b7057825806dcc0d6064031c10de20cf05f02bc154091dc05c827413408c8003e41ec0e506282e27407a01f00f007602a00d7702f81600af053023b8a0e5066d0018008002080f8060020a0030010004101e00e005e020f507402c01520a6b802000e206c030813c06002fe283341937004001c40d004f02480c005f7003c81c40dc06803081400616004001840bc05c0280082000c205c02c014007802000e80500192e03700f806002f015009ac006102f01700b00500105a00e00690330190090028e28134093fa0f907af982cfec1e7ee0f3f5079f5832c157f60eb055fd83ac197de0eb055f783ac197f60ef075f683ac157de0ed075f3831c14fee0e7053fb839c18fde0e7053fb83bc1cfd20e7053f4839c18fee0e9073f783a41cfe60ebf3073f5839fcc1cbf60db04dee836c197ee0d704beb831c12fee0d7063ef835c12fee0df06bef835c18fee0d906bfa835418be60dbf306bed835fcc1abc80d4066032018a084fd05e8277f417a0ad,0xb9a0b510b150acc0a900a4609ef09a60983092c08c8088c0828080507a1073d06e60669061205bb05640541051f050a04f504e004cb04a9048704650443042103ff03dd03bb0399037703550333031102ef02cd02ab02890274025f024a0235021301f101cf01ad018b016901470125010300e100cc00b700a2008d004400220000) else (0xc6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403ae046ed07001836d1abc1ac0d402b01536c1b0c1ac056d60687067013ad415fc130018e58717073019b961c0c1c8064e2c6ed0720193811b641b405add86c306d016b6d1ac41a8054db06af06a0153581a1c19804ced473f07903c00e4070eac74107801c3ab1cb41d406ae8071707501aaaa022810800a00268832e8320091da41fc0f803f01e3b483f01f007c03c76b07c01e3b51d041e4072ed073f07901cbab83c80e5c506701038a0ce06071409c040e2830009dc405d710075c401b76b07f01fbb583f00f9da0e83cf8e2fc50ddbc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698affda41fc0fc03f01f2aa02181080060027c03cc16c04101cf98320091e60c806282e8136091046ff83cc19e0af04ffe83cc1d80dc05e5f810007f03e81b80bc03e01dc7008a03c0100074034005,0xb340b020ad00a9e0a6c0a3a0a0809d6098a0958092608f408c20890085e082c07fa07c807960764071806e606b406820643061105d20593056e053c050a04e504c2049f047c04590443042d041703f203cd03b5039d0385036d0355033d0325030d02f502dd02c502ad0295027d0265022601e701ab0189013300f700bb00570000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x169813801ce406a033018a0a90488227b817c0b005782a811dc507c03cc0f0055f807982f4102041016c001c20de0648264123f00f307002040fe041e006f030017c09f04e02681300960105a707e03cc0f9e60e003001680ac054aa800a0030012e803cc130018d006602801380910470228110084f307801c00d40660326b1079fe83cc1d80e105e6af07981f40ba05600ef141e60f00380156020ff07e83cc0f0040a003000e204101f00f0070020ff07983b81c20bee060f303f81bc0c804fe283f81e607e02af0236183cc0be04f00feaf07981fc0be054027e403041720890430212e803cc13c01ee046af079f983801ba0cc04e6700f405bf00da06b035015c07801750018008002080f80760380187983800d40660320182e008003881b80d004d0185f010007d03a01b00b803c9601c40ca03c01800b4055d58e06071037819009fc80c005d02d01580a804c00e004a5c06e01f00c005e023fc07c03d81a80cc06402d008afc08003f81f40dc05e01d807fcc17c0bc05d82a80752c038819407602f016f5638183900e206d03300b7761abfa01c5c0de04f017de00fa0790388124033e20cd056825c122087f406e01f00f007603001780a804c01aaa8084027807c01e004f907883b81d80d00587883b01ce0d006782c0153fe0f3078837817df00f304c0104073fe0f3078833c17c09ffc07003741b40d404e7503681980cb0457203501980c805a02b0150044012e405a02b015004401200500180096903901680ac0540094c40e405a02b01500252903a00f007003201200523207401e00e006402400a5040e803c01c00c8048014,0x12a51280122a11e111a4115b111110c8104b10190fd00f9e0f6c0efc0eb30e9b0e5f0e130dd60d8c0d280cec0ca00c630c170bcb0b820b500b2b0aef0acd0a770a1309ca0973091c08c50879080a07c0075e06fa06b10667060e05f605b7056d052404a8045c041303bd0381034502fc02b3027702080199014f010500ae00570000) else (0x7c03641ac0d40640263801b20d606a03201312803400c00520260045e010007903b01a00b1bc0be04f826812c08ed0058024411c08c0445f02c015e0aa053023bb81600af055029811da00b0050024411c088d0050024411c08c0446802c01400910470232c01400910470230111c20de06e03601a00a08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e2000ff07b03b81bc0be8003fc1f40f606f02fb7817c0a004f825811d7c0a004f826812c08ede050027c1340960476f02f814009f04d023b1814c096047022010f700b00548298148088e805c02c01520a60527c03c01d20e60720323e01e00e90720320151e00e907303901900a8f807483981c80c80547602f01600ad0550233b01780b00568290119d80bc05682a814808cfc07803b41d40e40567803b41d40e406602b3fc1e60f1070833e000ff079833c17dd40ba05602ac1150007e83e81d80dced610007d03d81dc0de03f7141920858c01d40b002000c8023a01c0e50072035019006e03001680a402400a00400125804d01e00c005a02a01271416e0378003f41f40f40668314179c505d80eef008003e81e40ec06801c7a837014009d0467702f81600af04d822ef816c0a004f826813008e045805b201500980448218109e20cf05f02bc1540a604ff7033c17c0b705782a41233a05d01e807c03b015006a000fd07983c415b0007883b81d00e105782478a065026f4037681a80cc064e046b1e4066032018a095f107203501a20cf06282125c06e01f00dc06002f01500a6e803cc13801c,0x11e3119a1151110710bd1074102b0fe20f990f500f070ebe0e750e2c0de20d980d4e0d040cba0c710c280bdf0b960b4d0b040abb0a720a2909e00997094e090508bc0873082a07ee07b10775073806df06bc0672065a05c2056b054804f104ce0477043b03f20382033902e3028d023601f901a2017f0140012800ec009600320000)) else (if page < 18 then (0x5f810007f03d01d80dc05ebe02000fa07a03a01700792e03700f806002f013003a1804c00e004001a00a00258010006102f01600a0020b002000c205e02e01600a16004001840bc05c02c00825006801c00c00520260124b00d803c01800b40540249601b007802d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc02000f207403401600717804001e40ec07403400e29806c02e014009a04a0064c00e004001880b8058010bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e01a0074b80dc03e01780a804c00e9701b806002f015009801d7003881b80d806802800c2e008003881b80d00500185c010007103701b00a00309701b807c03001780a801d1002800c004001100700323005801c008003201400446007002000c80580280088e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a01400676833418a0b0050024411d3002000c405c02c0140042000f1076033c15e0918003841bc0cd04e8246000f907b03d01920b8fe06002fc1740b60577b03781b00d7063025a000e106f03701a00a08003841bc0dc06c034230058010006402c0088083f01f00f00700303701780a004e82501190107f03f01f00e00604041fc0fc07803801810107f03f01f00f00707402e01600a90530223a01600a90530290111ec0ee074039c18c0a6ca055026811c08c045f602c015a0aa0520233e81dc0ec0758328155e00c005882b81580a8ec06e034019a0ca0464001f20f607a03a0171f20f607a03a01b00b88003e41ec0e806c02e3e81bc0dc06d83281350007f83e81ec0ee06f7e83e81e80ec06e02f2000ff07d03d81dc0be8003f41f40f407602f2000fd07d03d01b80bc,0x142b13d4137d132612cf1278122111ca1173111c10c5106e10170fc00f690f120ebb0e640e0d0db60d5f0d080cb10c5a0c030bac0b550afe0aa70a5009f909a2094b08f5089e0854080a07c00777072e06e4069a0650060605bd0573052904df0496044d040403bb0372032902e00297024d020401ba0171012700de0094004a0000) else (0x4b809e03e01800bc054026fa079030812408a01d00cc7009a03c0100074034014a0030010004101d80dc0617c04001f40e807103580eef008003c81d80e804901c4bc09402a00d003801800ba481d80bc05802b811802d3b03b01780b0057023005a6e07602f01600ae04600b5fc0f406e03601ac09402a8c81d80bc05802b811802d6103d01b80d806b02500abcc19e0c5058028012208cb001fc0e206102c013c0417e03f81f40ec05e02080eefc07f03b01c40c204f01f7c83841bc0dc0680283b015e0ad05202741237c03f81f40f205c01df0833417809d04c8233f81f80f80700204083760b0056829012208b9601b0078030016808e000f1077033415a091f305f02dc13e09901b78833415a09104702237019a0c104e82681231802c010403a0190044001c20db0678334141bc0c105b827c13208ec105b82bc1540a90474001fa0fa07602e7f81f00f707302db9816c0a8053821ae815c0ac055822ba81740ae05602afa81740ae055822be01ee0e606b02db6817409c04d822bf81f80fb06d02ebf81f60ea06d02eb5013809804a8213f01f00f50720352000fe07a037017808203e01e00e0060020d006403141820a004c025c12208e0466002000c205e02e014008203e0180082e810007a02080f8076030010006802b8008003881b80a004902080f8078029b002000c205e02781240400198c01a409204501c0080032014b8033c100071036017c09e030b801c40d0061027810405f7804001e40e805701c005ef008003c81d00be05701c5c010007103601a009e0309701b807c03001780980171c02e00f004001d00a002e5807103600ec05e02d0124700f605b01e008003a0148c016007001900b00500110e027007802000f005001a9006802c01400920460045e010007903b01d00b0038,0x149f144813f3139c134512ee1297124011e91192113b10e4108d10360fe00f890f320edb0e920e490dff0db60d6d0d240cda0c900c470bfe0bb50b6b0b210ad80a8f0a520a1609da099e0962092608ea08ae0872083607fa07be073406b7063a05bd054004dc0478041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 21 then (if page < 20 then (0x6af07901c80d406603200880140060026af07001800b405602a4b809e03e01d80c005e02d013702357804f811abc0e7da8e077e04001fc0e604f01f4e817407f02e816c07c03c01d80cbc41d00cf06682bc15bda8d5e07203501980c9c081e605a02b01535881680ac054e046af03f817c0a804f8f016c09e03e01d808003e00ee046af030817c0a804fbe02000fa07103581700777c04001fc0fa06c02e00eff41c20de06c0340141ab838a065d620d702d01535883500fe05f02a013f6c03cc0f205900cf4007001a80cc0640306ec06d03581a98d816c0ae01b00bb8a03900c97ec15c02ec6e0c002063705d00eb2f8320091a2419c04ed5c0cc0265f805600b2fc02a0051ab819c04edb60e00306db06d016b2e030008197017403ac680b601b63405700bb430320091ac41ac0d402b0152fd02b015002c01471607203800c8060db20e006d01800b58d41800ba02000eb2f030017404001d70235784600c205a01b8080032008ff07e83e41b80bbe046af02d01580a9c08d5e0d702d0153f41e20e106f0370140091f005602a0082031017df010007d03d01e40b803c8e00f004001d00d0064019ac019c0ae02700bb8a13a03d00f807803b01b806b8a0cd042d8417408003e81e80b803e01d80abb81bc0d0067832812e087e203040831803c818408201d00c8023cc19e0c005f02040fa079,0xfab0f2b0edf0e7b0e560e310e190dcf0d5e0d150cc90c8a0c580c0c0ba80b5c0b050aae0a650a400a0e09c209830937090508c608a1087c08570832080d07e807c3079e07790754072f070a06e506c0069b06760651061205d305940555051604d70464042803e903aa0354030b02b4025d021e01ba0197012600d000ad00560000) else (0x2f808003e81e40d603b016ee03600ec06e02f01680a7f81f40f007603ac19c0ca05702aae008003881b80d804902280c37601fc0be054027cb00d804501e00c005a005f005b02600e004101ce3407b02f81700b204b00dae815c0ac055826f8a0f90798107f41e60cd062828013a099eac71707503980e206f027f0207981840be054027ff83cc16e09f04c80db8183f01e607103681980c9c5838a0f3e106682f013a094048eb1030817c0a804ff407103580f807603001680900357e04001fc0e206702f00f806fac41e0070bf40ac05401c4082031ed46af03d81980c805602a00eee008003881b80ce06102480c3f01e00a803e010406202fd6206a0330192e008003881a00ce06102780c25c07103700f806e02f014803bab1c0c2f808003e81c40cc05c01df5638181f40e206d0334001840bc05702800dc04001900a5001c00c004001900b005002200e0047f03c01580a803f01c0082031bf01fc0f406e02b813c07c037f405c01f00ec05a02000e802f1a02b8150037013e362e882b8150037013d5408e00ec05a02b0100074034006afc0900086b10700182fc08003f819c0ae04f01f6af07001fc0be054027dc010007f03881b009e030008d540a7044010806e02f013c09a0450180080022004aa8110027812406002000e8047a01bb40fa06d03300b7e81bc0dc06d832817609fd6065d0e28130091ab838a04c0247f03f01e00e1067833418009f04ef400e283200e405a02b015002400a0034a0070030014808c011d80e1067833419409d0464700fa05b01d808003a019e7c6edbf02000fe06e0358178076037aa804f008803c00955022005002781140600200088033d81760b805b829813e036ed46af03501980c90006102f01600a0038010006402c014aa8110027813408a0300148080022004b002000fe06102d816004001de806ed03f81bc0c804f,0x1566150f14ba144a13e613a71350130712ae1272124211ec1193114710fe10a5108010370ff80f890f250f000eb40e4e0dea0d940d620cfe0c9a0c270bdb0b6b0aef0a8c0a2809c60987093b08c808a3087e082707db077706d0066a061e05c80589055704e70467041d03c70370035802f402b5024201ec01ad013000b0004c0000)) else (if page < 22 then (0x5c00fa07103701a00a00308e013407602000e80640177c04001fc0fa07403600ee3807d02680b404001d00a5f010007d03a01840b603bb801e40e206c02781040537003e81c40d005002080b7fc1b80db06502ec13fe60be05b82bc152036d5e0e003f817c0a801feb06682c015a0a4045c600ae049010006400ff20d705d82dc13e036bf45a707802a00e0028bc01f40f207602c01065006801b80bc05a0299400dc05e02d01480223805c0208074034019e7e0fe07e01f80f9cfc1fc0f003f01c3a083c01800700207101e409f04e82472f03001200400085d204f026003c018ba409e04e007803974813809800e0063341760af05682a79f83f01e007c03874107802a00e0028e820f005701c005dfa0fa078838419bfa0f3078838419be40ba05b02cf81808ff81f80f807703b41d40e807203801800b00566002000dc04101f00f007003001780a801d6c08003f81d80dc05e01f00e006e03200b6002000e206e036014008203e01e00e0061b00bc03e01d80c005a02000f807402c00caa8110042014009e0450180080022008aa812e037019c07c03b01800bc01c004c004001b808203e01800bc04c0200074001f40e807103580f8076030017803af012804001e40ec06801800a4011e40e204f024810407c03c0178082000fe07103581780a003e01800aefc08003f81f40d605e02780fbc81be0d405c028013609904a5f810007f03b01b80d603e01ddf810007f03e81d80dc03e01dd800fa07103081600a002000ec780bc03e01d808003e01d0074001f40c205e028007403200cbf82000fa07a03600c005a02a9701c40d603e01d80c005e00eb802000e206e0280124082029b002000fe06102c013c092020fe07603881840b004f01f00823806102d80ec04001d00a4780bc03b010007c02c00ebe02000fe07d03a01340772803c812406002901200225807d03580ec06002d0124b00e206b01d80c005a024,0x15fb15a4154d14f6149f144813f1139a1351130812bc1273122911e01194114a110010b6106c102d0fee0faf0f720f330ef40eb50e760e3a0dfb0dbc0d7d0d410d050cd60cbe0c270b9d0b130a890a0009800900088308060795072606b6065205ef058b052704c3045f03fc0398033402d0026c020a01b3015c010500ae00570000) else (0x6f82d815c04101fde010007d03c81a00b0038c680ae05601040637e0bc02000fe07903a019c0bc03e01c6b032e87140c2051027eb032e87140abc5060014401f1802c00e004001900a001fe01c00d90640263fc1fa0c105f02e01600a0cb80ba05702b00570007f83f01f20ea06f035c17c0baf207403401840bc050020806757071400bac42c0080030815009e049022808003b0007103701a00b00500248118060008d0058028012408c030014808003355009e02f0078013641920c5058028012208e9601b007803001680a40197f04001c40dc06102f013408a0300107403811abc2fc08003f81b80c805e02a00f80777004001c40ca05002280c2e008003881b80ca04501858010006102a814008a020dd806102f815009f280328114070030014809b1a02d815c0a8013f4035785f810007f03e81b80c805e02a00fb641ae0be050027c11dfc0e005b02b80c004101fe3605b02b80fe04101feaf07f01c40de064027f1507f03f00f8071037813f4419a0c506082b4153cfc1fc0fc07903c0102041ed071507903c00e4070e060ea07303900d406603275638183981c80660326002000f206802c010407c03c010006401180080030817809e04902080f005e019e046350bf02e80fe07d03701840a8041bc05c01f00f004001f00e806801c00cc004001a008203e01e00c00520260127a03701b00d605e02e016c09402a00d7f03e81b80c205e02e0140076037010554028013c07603000e80640220098003e81d00c205e02d8140076020aa812801c00c005202601200440150007903b01b80d006702c011804d2903580f807803001780b404c0248003c81d00c205e02e015c06e0208003e81e80e806c01f00ec05401aaa8110027812406002d0100046aa04600b00370100064014008f2071030817809202000c8023c81a80cf05f028013e09a0477d03081780a004100e80500193a03f81ac07c03b016806a6c0b602080ec06e02600b7803200e006a03301900916004001840aa05000e80663805c01d808003e01d0065f80fe07d037017808203b,0x17a31767171016d11653160715d515a5154e151214bc147d140c13aa138513051288121911da1184112d10af10150fbe0f670f100ed10e7a0e3b0dae0d650d0f0cc30c770c1e0bd50b7c0b300ad70a8b0a01098409040888080b078f071306a0063005bd054d04dc046c03fc0396033002ce026b020901b2015b010500ae00570000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x76a2d381680ac054ba009e00f5d004e0072aa830013804000e4001f20f207883b81c80d006682c2000f207883b81c80d006682c0153e40f1077839015fe40f1077839019f740b4e022ba45a90114001f20f607903a81b00a9ff07903bc1c80cff2077839019e0afbb04f826c10c084f207503981c9fc0ce05701c40de064fe07803bc19c0aebf40d806082b014009403881040620188003f81fa0f406f83701820bacb812e05d02b815806e01f00c001d10027813406002000e804401dfa0ec06d834019e0cd0467e83781b80db06502ec13fba0ba04d82541157004001e40e206e02800c0053fa0cd0500274128091bf00ac05401040636009602000c205e026811407803001680a40410007e83d019a0ad04efe83e81bc0db06783341350006102f01700a003c01000740340148f017807c02000f804e800c003c818408203e01e00834018209104702301116004001840b804f02480800332c03e81ac05e02d014fd03881b80d005001800a404c008b002000c205c02c013c0416004001840bc05c02800671a02b8150041018e8833418a0bc05002741350007883b81d80c906282c2f808003e81940b804501e4a00f204901800a4048007bc02000fa079034015c071ab838a05102780475707142e008003881b80d804f01873e03501980c940060010407c03c01b80c0041ab838a061028813fc81c80cf05802bc15a0a6045f3f07e03c010207f030f6b076037018207c03c4001f20f607a03a01c00d6064031758197438a0cc0644d816c07601f00ec0700370136ae0e281566c0b603b00f806e02600b6b032e87140cbac0cba1c5038814409fac0cba1c5028813c0230007f83d81dc0b6057010407f1802c012405202000c805358197438a005,0x13eb13ac13871362132312b21241120511c911a4117f112810ec10b0107410450ffc0fc00f400edc0e690e050daf0d590d1d0cb90c700c310b990b4f0af90a7c0a3209ce0985092108d70868081107ba077b072506ce0677062005c9058a051704e50481044203df0393034702d602970233020e01b70185013900ed008900320000) else (0x1f40c205e02c014008203e01c00c0041f80ba04e010407b8d8ba20ae054010406374813c09c04c0104042018f006702b815804e02080c65c03e01800bc04600ee041c506703300c205f00ff030b803f81e006c034010405f970c6812c05d02b815806c02080f0049c507f033814207e0275800fa06102f016008201dde05b828013e09a0476002000fe076037017808203e01800835881c40d406902280a7b81820b005782a813e08ebc02000f207603281140713a05d01e807c03c01d808f2f87140b4056f507883a01520a6048fe83e41ec0e8060c001c40dc06802800e006002901300923804d01d808003a01a00cf141ec0b805b82c814c0968003841b00cf04f82478183c00e1fa0f107703a01a00b0e2813400bc0c0e406a03301922005002680c005a020008803b9018a0ac0540296000fe07c83d01d00e605c02dbb583f81f8081020e582e813809bd5c5540e2844009e03001000640230007e83d01d60dc05e4e817403e01e00ec04601ae406a033c1980c906282bc15209d048fd03c81c40c204901c008003bc00bf05882b00c002cf605f02dc14c09601b6002fc0c2055020e5f0e281563805c020808003a01400650018006102080f80760380186001f40c205c02c013c08203e01c0083b51abcaa812e039019009e03e01d80c005e0049d02e807c03c01d80c801a00bfe07982540fc01c00c6002000c2055028011408203e0180083c81840bc058028010407c03c0180083fc1e60ee06782f813fe20ee07603a01c80d40678314160084c680de06782f813e0960170073ab1c0c0de06402780bfab1abc1e007f037819009fc0c2f00fc07c03c00e404900ceb032e87142c008003081780b004f0106e02b414009d04a0247fc1f80fa07c03d81c00de067830017d4003c818408203e01e00c0041740120010aaa0c806001200815541c00c00300150081740130018,0x157514f914bd1471141813c21378131f12b9123911ef1198114f10d2108610300fd90f820f500f070ecb0e4e0df70da00d560d310ce80cc50c860c220be60b820b430b140aa10a570a000983092108d8088f0853082e07d7077306f6065c05f805af053204b6046d03f0038a033e02e5027f01ff01b6013900d500b0007100250000)) else (if page < 26 then (0x31b15541e00ae03800baaa830015c04001755507002b00c002cd600ce04f01fc0c205ff2078839017c0af054823810955418009802000635019e0c105f027c12c091f7070035017c0a004f825811d8a0a904882281133e0910478213b01760b0056823010de40ee07202f81600af0548238109e40e406f034019e0ca06302bc109e40d406782f814009f04e8213c81c20df06a027f3c13e08f0427f83e81f20f207082f816f0007f83901a80cf05f02df4019a0b0050026412208eff07c83b81c80de06a030417da00cd054828012208e04667824411e084afc5550097f83c81be0d404ff141e40e606682bc156086cf057823c1095e09104782134019a0b0054828012208ef206f835019e09ff206d03581a9140860426b10bf02000fe06e03201780a803e01be5f0e280172f83140e205102781172f95501f00e406403141700b0054829010c08404001c40c2054028013c08a020a0030010007f02080ec070020ff07383781b00d7063025b6014009904b0223c01a00c005702a01400910470223f41f40ec06e02c015a08ccf06682c014009104402138a16104001f40f405c01f00ec055fe0fd07c83c81c80d406782fb2f8304083c507b02f81700b7059029b2f87140c2051027c780c205e02080f803e0160076b10bf035010007f03c81b80c805e02a00fbc81bc0d405f02ec14009f0470213fc1f40f9077037817d7804001e40ca05802280e2f008003c819c0b0027b802000e206b0278134061600a0038018008003201400880380112e03700f805e02a014803a000c205e02d814007602000e8052800c0030810407c03c01c00c36107141a9f40ee07603ac19e0cd0555d008e027813809802e010407797c38a06a0335fa2e882b0150025d5e0e003501980c8060e040f303c81840b4059,0x147e143213f313b41368130512c61270120d11d111a2115910e9107910160fda0fab0f550efe0ea80e450def0dc00d9b0d5f0d080cd90caa0c540c180be90bc70b470b220ad609d40970091a08de086e081807c2075106ee06c90672063305cf054204d20489043203e80391031502be024e01ea01c5016f010900d70098004c0000) else (0x7020e283cc18008003f81b80a804101f00ec070030f305f02e813e03a01b00635787141e60c005d01fc0dc05402080f8078030e0617e07982000fe07903701900bc03e01def035816c0a004f827413008e045f5638b83cc0fe06f027f0207981fc0be054027ee03341780a004f8274117c507f03cc1e006f027fe83cc1e20e104eeaf07983800c1dac2f80fc07c01fc0b803be0617e07e03e01e607f032017809e03e01ddd204f027008202100ce5c0e283001740ae05602000fa07102080e006002fd6065d070037c19a0c105f027c11c06002080e8043d58cba1c507f03d81c00c104001c40dc06403001780b604f02480f806e030d6065d2fc071419a0c1058827c13009102080878a0cd060828013e099048821c083c5066830414009f04e8264123ac0cba1c5066830413e09d04881380839701740b605702b015000c0046362e883f819c0c105d02c415009102280f807803b01c00dc06001aeac65d0e283f81c008003e81c40dc06002780f8061dac1f20c105f02c014007c8003f41f20f206f83501780b8de06d82f814009f04c8238109b60be050027c12c08edb41c506b03500ca056e2830010007602080ec06e03000b7903901bc0d406783281900c606282bc122084d806482a414009904a65f0e281072f87142fc08003f813c07c03bde06b828013e09c0470228109b60cd050027c13a08cd706402a013e097044821230061024810403a0190047c83c81c80de068033c19a0c805802b413008e0448218109e40e406782ec1600af04f82133c1920ad050027412208804274031416e0b00548244114084e406a033c18a0b00548280122084cf066828012208c0440213c81dc0e405f02dc1600af04702134019e0c5058028012208cee06802f81600af05002441098a0b0054828013e0910460228109abc1e00da06b03500e17401fe0f206f835003d740130037011005c014004c904882281139e0cd05802b41400910427903b81c80be05d82c015e08e0427903b81c80c105f02bc15a08e0427141e40ee06682f816e0b0057823bc81dc0e406f035019e0c9048821009df80f9078030408203001055505702a005c028d006482c015a0a0048823ae80270130061010f883341520a004f82474015a0a9050024411dc20cd05682a413e091,0x19ff19581902186817db176b171f16d3167d163315f715c5156c14df149313ec1345125011b6114510e110610ffb0f200e790e200dbc0d590d100cc40c530bbc0b730b4e0ae80a850a3c09e6098f08d1086e080b07a8073806e20672061c05b9054904fd04b10458042903d3036302f30282020501af0170011a00db009200490000))) else (if page < 29 then (if page < 28 then (0x1c508803cc19e0ac04e01fc0de04f02080478b84b81fc0f302780f805e02a0077f03cc15a08103c81078a0fe07983c01800ae03c81c00dc05e02080faaa03fc1f80f306783000fa079027810407c03c00f8047fc1fa0f307882b72e955038a110079813c05a011eac71707981bc09e02fe7e0fe07e02040f2041ba05550a083cc07c02f00f803ae815541e60e003055507e03cc0f9da41f80f8040818408397438a17007981fc0f2071027e3407982f817008701b7142820fe07983c419e0a004882000fc07d03c80f0071e606c02e00e405a01d0067c03cc1980c005e02b815808103f81e00d805ccba1c507981a80cdc507981a80cc05a02b702079804f579740aaa0f3cba1c50b803cc10007903881b809fab838a0f306002000e206e03600fbcc0630006102f01700a002000e80680196c07f03c81b80c205e01d80dc04db0c1fc0f302f813c03f3a05d00f80760320168068017c507c03cc1e20cf06682bc15a0a8ee07502c015e0ac05302381153a05d01fc0fa03e01d80c8055fe0fd07983b81c20cfcba1c50b003cc1c008003c81780a004f026ff83cc19e0c005b82bc0811e079833c18a0c005802440bc054027810007c03b00f80138a0f305f02dc15e0a9ed66ae07983c419e0cd06002c015e0ad03fe340bc04e81dc0ba05782b415208e04202000fe07d03c81a009203e01e00ec071abc1e605f02a013c03ffa0cd05682a4123fa0f3078837015be6085e800f3d5e0f3009f8833c15e0910460222e815541e60f00386af07f03cc18008003e81900a804f02080ec071abc1e60e003c81680b3c0c1e6071037819009f69c1e60a80147f83cc1c20cf05f02be580fe079833015c0ac05401f807803bf3035019006e02f013802800997438a0f306001840bf6104001f40f40610100074035c0c1e606f032013c05fe6021ff07e83cc1c209dfc07c03cc1e0081020f141e60f105882440fe04001d80b4019c507983800fe05f027f141fc0f3070828013e09d04881fc08203e0187020e283cc18009d03f81b80a804101f00ec070030,0x177116e61673162a159214de14a2143c13f013a4133e12ff12cd1281121b11cf111d10c710300ff10fa70f820f500edd0e6a0e550de50d750d290cc50c540bf10b8d0b440ab70a6109a2095808cb07c9077d0741070506f006d806b3066a062b0591054504f904c7047e0400039d035102ed02a1028c025002070189013f00a70000) else (0x3cc1e20cf06602bc1580a9f306783141600a004e82478a0fe07803800de060027dc0100071033813c0920309601b009a03001680a403b1c03e818404001d00d0053f81fa0f906e03681820baa002fc14208002080f00710007e83e41de0e40648306000ff07e83901a80cf05f7f83901820af0548244109fe0fd078833c19a0af048c001fa0ec07582c015a08c8e018409a02d01000740337c03e81d00d806102d80ee2005002080b403a0110074001fa0ec06e028013a08ce284e80fa06b01d80dc05fbc0cf05d82dc14009f04273f07f03c019c06f03200bef007d03c81c40ce038013f603701780b405200e0047603341760b005782b412328038812406002d0148066b013006a0330190058018ba40f3048013c03e00f00277839c1700b005582a4149ec0b7057827c10e036f307801bc0c804f017f983801800b702000ff3c19a0b004f8274123abc1fc06102f815009f2802480dc05e02d014df00fa0790360170083abc1f8071036819805b18030812405201d00cf083701b00cf04f8247f419a0bc05682a41231c030816c07601d00cfe83cc1e20e1056c001fa0f307082779f83f81f007e03c73f07c03c00f0070c0056027007a03bba05b02b808203ffc05d02b008203df305f02ec15a03aaaa0f004e01c00395541e00c00380102aa83c01c007003079834419e0c5048fe03cc08203dd5e0e00398183cc15804101ef982b807402eb8834014009104701b00d003c01c00c005a029f305d81e7fc1e60de06782f815fab838a17004001e40e206e028013c06002df305d81076d1abc1e607902c8066aa83e01e6078d5e0f306001fc0f206402a013c08203c01bf141fc0f307882bc15808103f01e4082010,0x1382132c12d6127f122811d1117a112410cd1076101f0fc90f730f1c0ec50e6e0e170dc00d690d130cba0c630c0f0bb90b620b0c0ab30a5d0a1409cb0982093908ed08a30859080d07c3077a073106e706ab066e062f05f005b40578053c050004c104820443040703d803a60377034802b0028e024501b80196014a0118008b0000)) else (if page < 30 then (0x38104781e605e02a013c07603700f803b8a0f30780380180079038017807c03ce0617e07982000fe0710320178076037d5e1c50bf03cc16c07f03c813c082036d5e17e07981fc0f206402a013c08203bf207103601840bc05001800a4040019e283f81e60b105482440fc04101f00f3f01e60e106f033c1980c5050027013397438a0f303f81e40e204f01f00ec025c504001fc0fa06e02f00f007603700d6b032e87140fe07d03c81b809e03b01bdd00f807603001680a804001d00d00330010006e030813c082030017809803f7809b02d810007d03c819c07c03701963405b02b015006801d80e006002f00774035785f80fe07d03701900c205401f6002000c205e027812408203e01e0067000fe07d03d01b80bc05c02080f80618007f03881ac0bc05002080f8060020dc05001f00ec05e02d010007402200ecba1c50bf03cc10007f03e813c07d8007f03c81b80bc04101e00dc041e60f1067833015e0ac0540244111abc2820f303e81e40c205e01d80dfe81c409e04901800bc05202600440017008203e01e00c003a01a00cd401fc0f204902080c005202000cdd008003fc1f20ee072035017c01ec103c81d00e206e03081780920418003fc1fa0f907703781ae0c5054ff03f41f40f807a038019a0c004ef903b01d00c204101f00f0060019c003e81e40ec05802080f8070030fa07a03c81c40dc06c01e00c0053fc0ec07103701b00c204f01f00c3b51abc25007103500e005e0290047f030816c07c03b015008003a019e2e17007f03cc100071034013c093e007d038814009204101680a4011fc0d004f01d80dc06002f01680a6000f206803081780a002000c8022fc08003f81e40bc05b01d80df8a0f3078030015c09c01f00734016e09d04c824411c0880427141fc0f3060027008203000e7f03e81e40dc05e02680f8077e60cf06603141400990488232fc08003f81c40b604f01f00efc81c80cf05f02c015e0ad04277037817c0b0057828013e084e2837419a0b00540280130091a082000f205802480c0052008c004001a008202d01480800115008003c812406002901000675016e0af050027c11c08701b7f03e81e40dc05e02e00ec05f0007f83f41f60f907783901710007f83e41dc0e406f035017d7007801c40dc0610248104053f40b603e01d80a804001d00ccf026810406e01f00e806803341034016006002901000640119e07f03e81c409e03b01780b7cc1800a104881fc07e03b,0x1bf61b761af81a7819f8197818fc187e180117811703168316061589150b148b140b138e13111294121811a5113510c510520fe30f730f030e900e200daf0d3f0cd00c600bf10b820b0f0aa00a2d09bd094e08de087a081607b3074f06ed068a062605c3056004fc0498043503d2036f030d02a9024501e1017f011d00b900560000) else (0xed61c507f03f01f20f307803841b80d8067832418008003f81b00bc05d0278134080030f90798323e41e6051f9079817e000f9079f101e761079f022aa071423c0f302a00f807601faa812e07982dc13e06e01d80d805e00e0030013841bc0be04f827411c08be284b81e606e02000f806e02fcba17007982000f2071aa811e02f00ec06e02000f8038009e60c18e017009a03b0100074032011e0617007982000fe071036014008babc2c00f307002000f205c028013f8185c01e608003881b00a004f022d5408803cc09e04d00e80440097402000ff079838408203f01deaf07982000fe07d027811408203b01c7982e815c08003f81f409e04101d00e35783cc1e20cf04081f40f3c50be05e026c0ff079833c0fa07903501900a804101d80dee815541fc0f303f65c09703cc1700ae05601b801dfc0f807982040fa041de06b03401980b6050027c138098048822010997c2c00c504001fc0c2054028013c08a02000cf2035019e0cd064031c18a0b0050024411c084e046af0b0035010007d030815009e04902280832e955038a17107981b80bc05002780440098007903401840bc05002481040700300106002000f207103701840a004902080f80618d016c0a803f81e40e206e02f014007c030e0617c0bc03cc0fa0790388190076037,0xf080dec0dca0da80d860d630d4d0d370cc40c2a0bd40b700b240ab10a9c0a3809c5095208df087908130793071606bd05fe05bf05590510047903df034802ae02210197010d00800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1956 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8654 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000052090002110082010000000000000001800010006000a0010001000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8655 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8655 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8655 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8655 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8655 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8655 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8655 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8655 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8655 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8655 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8655 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8655 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8655 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8655 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8655 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8655 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8655 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8655 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8655 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8655 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8655 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8655 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8655 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8655 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8655 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8655 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8655 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8655 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8655 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8655 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 36, refAt (1920+i.val)<8655 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1956) : refAt i<8655 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8655, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1956) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8655, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1956
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x363843680d8e0c9e0c6880c7c021c031f0f2d00c7c15b4031f020100c740c661e5a0319879e80c660e7e0319818c80d8e0ae60363841c80d8e0732036383f180d8e136a036385c080d8e1b560363839080d8e0e4a0363839380d8e0e46036383bb80d8e0e320363838a80d8e1baa0363839d80d8e0f3a036385c580d8e0f92036386ce80d8e010e036382b680d8e1c1e0363829680d8e1b9e036386c680d8e1c5e0363840080d8e003e036386df80d8e067e0363846c80d8e09d60363802e80d8e155e036385498376a06330f2d018cc021c0633056d018cc383c0633052d018cc0f84063309b5018cc3cf40633073b018cc02ac1ddd01cd80d2807361e5a01cd84da807360e4201cd8392807360f9201cd84fa807360fc601cd8393807360e4601cd83bb807360e3201cd838a807361baa01cd8043807360ada01cd8707807360a5a01cd879e80736170201cd839f807360e7601cd86d5807361b1a01cd836880736107601cd839980736039a031982b880c661c5e0319856180c6610220319840080c661c52031982aa80c66098a0319800280c660632036383e580d8e0f3a0363805580d8e003e0b2a818cc3cb4063306d1018cc2b0c06330555018cc2044063304c5018cc1f8c06330727018cc1c8c06330777018cc1c6406330715018cc38bc06330801018cc0014063309b5018cc3cf406330b93018cc021c0633056d018cc383c0633052d018cc38a406330721018cc1c94063307c9018cc27d40633073f018cc20ec06330733018cc0f3c063306a3018cc36ac06330687018cc201406330471018cc2fbc06330713018cc375406330b81018cc1cec06330d8d018cc33840633031d018cc0c44063307e9018cc16fc063308c1018cc009c06330f23018cc28cc06330c51018cc094406330d8705ad40c46061a0311812682772039b0f2d00e6c3cf4039b073b00e6c26d4039b072100e6c1c94039b07c900e6c1f8c039b0b8b00e6c27d4039b073f00e6c20ec039b073300e6c1f54039b008700e6c15b4039b0e0f00e6c14b4039b072700e6c1c8c039b077700e6c1c64039b071500e6c2dd4039b0dab00e6c3634039b06cf00e6c1a34039b068b00e6c1a1c039b0f1b00e6c2564039b0eeb00e6c3a44039b01bd00e6c0734062301f10188c1464062309af0188c23fc062308db0188c1ebc06230ccd0188c068c062303990188c1174062307710188c0c740623094d0188c3924062309b70188c1fa406230cc30188c285406230f350221406961e5a01a584da806960e4201a58392806960f9201a584fa80696010e01a582b6806961c1e01a58296806960fc601a58393806960e4601a583bb806960e3201a5838a806961e7a01a585c58069616ea01a5839f806960e7601a586d5806961b1a01a58367806960d1a01a58345806960d0e01a581e580696034a031182b280c4606ce031181b780c460e660311839880c460faa0311877580c461ad20311874880c46037a0311828c80c46039a031180f880c46135e0311847f80c4611b6031183d780c46199a031180d180c4607320311822e80c460ee20311818e80c46129a0311872480c46136e031183f480c4619860311850a80c461e6a044280d2c0f2c034b0f2d00d2c11c4034b07e300d2c1c9c034b072300d2c1ddc034b071900d2c1c54034b0bef00d2c1c4c034b09b500d2c1c84034b072500d2c1f24034b09f500d2c3754034b008700d2c15b4034b0e0f00d2c14b4034b0f3d00d2c2e2c034b0b8100d2c0f84034b073f00d2c1cec034b0dab00d2c3634034b068700d2c3674034b0b8900d2c374c034b018d00d2c07b4034b0f0900d2c28cc034b0cd500d2c063c034b057100d2c0c64034b036100d2c1ccc034b0eef00d2c3bec034b039900d2c02ac034b00a900d2c3a04034b051900d2c1174034b09af00d2c3a4c034b0db700d2c0c74034b0e3700d2c216c034b094d00d2c1c3c034b09bd00d2c0e9c034b037f00d2c1fa4034b000104564063e010e018f87968063e0ada018f84da8063e0fc6018f879e8063e1716018f839d8063e0e42018f83928063e0f92018f86ce8063e1ba6018f80ea8063e036e018f87078063e0a5a018f85ba8063e0d1a018f83458063e0d0e018f83218063e0bd6018f84f08063e11fa018f83dd8063e1bb6018f80e08063e02ea018f80ae8063e136e018f85108063e0ee2018f80948063e01d2018f80d28063e19320b1c8043c3cb4010f0f3d0043c1cec010f03cd0043c3cec010f07e30043c1c9c010f07230043c373c010f0d8d0043c29b4010f09b50043c1c84010f07250043c1f24010f09f50043c3cfc010f03cb0043c3d04010f0f430043c3d14010f039d0043c2884010f008700c7c1b84031f055b00c7c0d8c031f036b00c7c0dc4031f073300c7c1cc4031f056500c7c05d4031f0f2900c7c063c062301ed0188c064c062301d50188c3b5c062309df0188c0e64062309a10188c388c062304c50188c17cc062307bb0188c1744062305cf0188c2be4062308ef0188c110c0623038d0188c19e40f590087879e8021e1e5a008785368021e136a008783f18021e1e8a008781ce8021e1442008783738021e1e86008787a08021e1e7e008781e58021e0e42008783928021e0f92008784fa8021e16ea008781e18021e0e76008781e68021e1e76008783938021e0e46008786e78021e1b1a008783548021e0d1a008783458021e0d0e008783518021e0756008781888021e1ad60087847b8021e027e0087809b8021e0282008782b88021e136e008782218021e0fb6008781b48021e0ee2008783418021e0e66008786b78021e0aca008783028021e0e0a008785ab8021e12be0087847f8021e107a008781cc8021e010e0f4787118268206230f3d0188c3cb406230a6d0188c26d4062307e30188c3d140623039d0188c2884062303cd0188c03fc062303ab0188c3d0406230f3f0188c0f2c062307210188c1c94062307c90188c27d40623073f0188c1cec06230dcf0188c0d8c0623036b0188c0c441e8f037107a3c3d1c0e65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x71500b7c375402df07c900b7c021c02df056d00b7c383c02df052d00b7c3cf402df0b8b00b7c2e0402df073f00b7c1cec02df0dcf00b7c363402df06d100b7c1b3402df01a500b7c073402df056500b7c367402df0b8900b7c063c02df057100b7c38bc02df031900b7c200402df045d00b7c0d8c02df03d300b7c283c02df0f0900b7c374c02df0de500b7c05bc06cf057301b3c234c06cf083901b3c1c1c06cf03b901b3c0e6406cf04eb01b3c220c06cf0ed901b3c1a0409890363879680d8e1e7a0363839f80d8e063a036386d580d8e19c20363871780d8e079e036383f180d8e0d160363870d80d8e18a20363812880d8e11620363818980d8e17260363818680d8e05a60363878880d8e0fce) (ReplayFast.packedGroup 2 0x1358043804d61e5a0135879e804d60e760135879d804d61b1a013583f1804d6136a013582b6804d60e4201358392804d602de013586b5804d616ee01358370804d6026a06da80b7c3cb402df09b500b7c1c8402df072500b7c1f8c02df072700b7c1c8c02df077700b7c1c6402df))))
def a0 : List (Nat × Nat) := [(67,0x1f20f3), (154,0x7981780b8040), (392,0x3f41c20de068032413e099), (396,0x8003f41e60e1038817808001f), (433,0x19742000fd079838413e091)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381063440f0e1e5a03c3879e80f0e0e7e03c386d580f0e079e03c3834380f0e0d4603c3834280f0e060603c3818e80f0e06220ef081b8c3cf406e3082701b8c0e8406e300cb01b8c033406e30dab01b8c363406e3068b01b8c1fa406e30f1101b8c2bf406e305bf01b8c0dd406e30d1b046340dae1b56036b879680dae1e7a036b839f80dae19c2036b838c80dae0e2a036b84d880dae054e036b863480dae129a036b81c080dae15ba07e881b3c3cf406cf073301b3c27d406cf07c901b3c2d9406cf071901b3c1c5406cf0f1701b3c021c06cf0da901b3c1cbc06cf074d01b3c02bc06cf00cb01b3c033406cf0f2d01b3c1cfc06cf0dcf01b3c36ac06cf0d8d01b3c1b3c06cf068d01b3c0e6406cf009701b3c024c06cf009501b3c1f2c06cf09b101b3c26bc06cf0ce101b3c0c7406cf0e4901b3c253406cf0db701b3c330c06cf070f01b3c1fa406cf09bd01b3c3cd406cf000101b3c3a5406cf0ea701b3c251c06cf0a1f01b3c315406cf09d501b3c008c0ec500af82f2802be010e00af8796802be1b5200af8397802be1b9e00af86c6802be0dde00af805f802be013200af82ee81d32004f01650013c1c74004f07190013c1c54004f01350013c3824004f09b30013c1794004f00870013c3cb4004f0f3d0013c1cec004f068b0013c1a1c004f068d0013c2744004f0a130013c373c004f0d8d0013c1b44004f03cb0013c05bc004f09f50013c1f24004f0b650013c0d9c004f00af0013c1774004f01f90013c0834004f0dfb0013c37bc004f0f170013c2b64004f04db0013c38bc004f0ac30013c1fdc004f0ea70013c2704004f07e10013c0014004f03b90013c0da4004f00c50013c0e64004f00970013c024c004f00950013c1f2c004f09b10013c26bc004f094d0013c3804004f07e90013c3c8c004f0027079540da61b9e036986c680da6019a0369806980da61856036982e68239a015f00870057c3c4c015f03cb0057c1c54015f0f2d0057c3cf4015f073f0057c1a2c015f06870057c1a34015f09d10057c284c015f0dcf0057c3634015f06d10057c11d4015f05a30057c1684015f0bef0057c07f4015f00af01b4c38bc06d307ff01b4c38ac06d30ac301b4c204406d309c101b4c136406d307f701b4c001406d307e101b4c0ee406d30ddd01b4c377c06d30e7f01b4c031406d309bd01b4c034c16b10367879e80d9e026a036780b280d9e0e3a0367870480d9e1366036780b780d9e13ea036783e480d9e16ca036782d480d9e07960367838c80d9e0e2a036782f280d9e010e0367879680d9e0e7e0367839d80d9e1b9e036786d480d9e1b1a0367836880d9e0d9e0367834680d9e0d160367834380d9e10760367818d80d9e11120367879080d9e0eae036786c480d9e07760367819f80d9e041a0367871780d9e0f860367875580d9e1c0a036785ae80d9e031e0367806a80d9e00ba0367806280d9e173e0367854c80d9e0f2a0367838680d9e14ca07ca80c7c3cf4031f09f500c7c1f24031f0b6500c7c3cb4031f073b00c7c2d74031f05a900c7c2984031f0dcf00c7c1aa4031f06a700c7c2a4c031f0aaf00c7c1d540ed1016f81e5805be0e32016f838a805be0bca016f8043805be1e5a016f879e805be0e7e016f839d805be1b9e016f86c6805be0d1a016f8345805be0d0e016f83a4805be0bba016f8101805be03f2016f8106805be0e62016f8399805be1076016f86df805be1e42016f868f805be1b46016f81dd805be067e016f8062805be13b6016f85b2805be135e016f806a805be16ba016f8557805be119a016f802481f9202cb013500b2c021c02cb0f2d00b2c3cf402cb073f00b2c1a3402cb068b00b2c1a1c02cb072100b2c1c9402cb07c900b2c27d402cb074900b2c05bc02cb0d6b00b2c0594031f01f900c7c0834031f073300c7c20ec1a3d01658390805960e4a016580b7805961ad60165809a80596010e016583e48059613ea016583a4805960bba01658704805961e5a0165879e805960e7e016583f1805960e4e01658391805961b9e016586d5805961b1a016580b28063e039a018f83778063e017e018f81cc8063e0bca018f82f78063e034a018f83ba8063e1c5e018f86c58063e031e0367839980d9e19c20367818e80d9e1e6a0367804e80d9e013e0367860b80d9e19860367811a826c2039b008700e6c1c84039b072500e6c1f24039b09f500e6c1d24039b07e300e6c3cf4039b0b8b00e6c2dd4039b0e0900e6c3cb4039b073f00e6c1cec039b0dcf00e6c3634039b06d100e6c1a34039b068b00e6c1a1c039b00cd00e6c0664039b01e900e6c3cc4039b0d1f00e6c20ec039b036f00e6c35b4039b0ac300e6c2044039b073300e6c0694039b0ea700e6c1d6c039b07d500e6c380c039b0d7b00e6c3bdc039b039900e6c0284039b04bb00e6c116c039b000500e6c35f4039b05bf0615405960e42016583928059602de016586b580596026a01658043805960f92016584fa805960e92016582ee805960fc60165879e805961716016585ba805961c1201658796805960e7e0165839d805960e4e01658391805961b9e016586c6805960d1a01658345805960d0e01658398805961c320165832180596017e016580cc805960366016580e88059603d201658798805960f76016584c9805961a3e0165831c805961076016586ed805960e66016586d0805960342016585bc805961c06016583ba805961e3a016584718059607320165877c805960e32016585778059602ca09bc80d2c3824034b05e500d2c17bc0875018f80438063e0e42018f83928063e0f92018f84fa8063e0e92018f82ee8063e1c12018f87968063e1e7a018f839d8063e1b9e018f86c68063e0d1a018f83458063e0d0e018f81b78063e06c2018f868f8063e0e66018f86b78063e1ba6018f80cc8063e0dde018f865c8063e0142045a80b7c021c02df072100b7c1c9402df07c900b7c27d402df074900b7c04d402df0f2d00b7c3cf402df073b00b7c3cec02df0d8d00b7c1f8c02df0b7700b7c083c0dc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1a780678069e0e6601a784fa8069e1e2e01a783e98069e06ce01a7879c8069e0f9601a7818e8069e1b5601a786708069e0f9201a785b28069e08ee01a785f78069e0e2601a782d48069e010e01a786d48069e0e5e01a783a68069e0bba01a7806c8069e01aa01a780648069e019a01a782f28069e14c201a7839d8069e1b9e01a786c68069e0d5201a783538069e1d4e01a781b88069e138201a7850f8069e0dce01a7817f8069e144e01a785198069e04a201a781428069e06d601a7842b8069e06fe01a786a28069e034e01a980d480f0e0ed203c384f580f0e0eaa03c3801180f0e0392098c81b5c3cf406d706e701b5c034406d700cd01b5c0f3c06d70dcf01b5c363406d7068d01b5c0e0406d7070901b5c24c406d708c301b5c335c06d7037701b5c173406d709bd01b5c2ea40fd5028586d580a161e5a0285879e80a160e7e0285867080a16026a0285870480a1602ca028584d980a160bca0285838e80a1614c20285839d80a16079e028586e780a161b1a028584d880a1606d60285863480a16135e0285838480a161be2028585ae80a16154e028584b280a161bf20285814282f6206e30f2d01b8c3cf406e3073f01b8c0c7406e30dab01b8c338406e3071901b8c1c5406e30bef01b8c1c4c06e300c901b8c179406e3073b01b8c0f3c06e30dcf01b8c1a1c06e306a301b8c0e8406e30f2301b8c1a1406e30a3301b8c0c0c06e3025101b8c0f0c06e307e901b8c0dc408770ecd021dc26c40877) (ReplayFast.packedGroup 1 0x1a787968069e1e7a01a7839f8069e02ca01a7838e8069e0e3201a7838a8069e026a01a787048069e136601a780138069e015e))))
def a1 : List (Nat × Nat) := [(19,0xf307082040bc05c), (87,0x2800fe079820008203b), (178,0x32e83cc0bc05c), (183,0x1dacc680f3070820408203b), (199,0x76a2aa04b81e607103700f807602f), (210,0x79827008203d), (211,0x3f81e60e104e01f80bc05c), (230,0x32e85041fa0f307082000b8041), (435,0x63407f03cc1c208003f010407e03b), (436,0x14107981b00b804101e00b403a00c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b84f28006e1512001b84db8006e0036022786a38089e0ede022783b18089e13ea0227878081cc20013071d0004c3824001309b30004c3cb400130f3d0004c1cfc0013083b0004c0c6c001301a90004c06ac00130dcf0004c3634001306ef0004c0664001300d50004c1c64001307150004c17940013073b0004c0f34001306a90004c1a9c001306a30004c26bc00130aa70004c06040013070b0004c2d44001307b30004c2fbc001307130004c071c001302270004c1cc400130d8b0004c0d840013022b0004c05a40013015d0004c26f4001300090124c2f6404930a930124c1a0404930b350124c1f84049307c90124c0ee41ba100098796800261e7a0009839f80026107200098181800260dce0009818d800260e76000981e7800261b5600098345800260d0e000983518002600120249800780926180e024983e5809260fea024983fe8092604a20249815583c4204570f2d0115c3cf40457073b0115c1c74045709af0115c060404570dcf0115c2444045708d10115c0ee404570b730115c1f840457068105ec4089e1e7a022787968089e0e76022786c68089e0bca022785538089e0e16022783738089e1b9e022783778089e0332022781e68089e0302022785a88089e0bba022780e88089e0366022783548089e0d4e022783518089e13c20227871e8089e02ea022784e08089e0f920227859a8089e02ba0227872b8089e11a2022785b982ab2038f0f2d00e3c3cf4038f073b00e3c0604038f09f500e3c063c038f0dd70669406ae010e01ab8345806ae0d0e01ab8346806ae13a201ab8509806ae02f20e2a80d4c3cb403530f3d00d4c1cfc0353039900d4c025403530e0d04d7405e60d5201798353805e61e5a0179879e805e60e7601798043805e60e92017982d4805e614c201798534805e61c0a0179838c805e60e2a0179839f805e61b9e017986c6805e60dde01798067805e601aa0179808e805e6031e017983e5805e60e0e09ae8070c009c01c301350070c382401c301650070c26cc01c3071d0070c021c01c30f3d0070c298401c306a90070c1a9c01c300af0070c032401c301d10070c07a401c301790070c026401c300e100d4c06a4035708db00d5c2374035701a700d5c071c035701c500d5c1fe40357074900d5c16a4035709f500d5c1d54035709eb00d5c06ac0ed101a9838c806a60e2a01a98043806a61e7a01a98530806a61e5a01a9839f806a60e7601a981e7806a61b5601a98343806a60d4601a981dd806a61aea01a980c5806a61ade01a982d4806a6135e01a986b4806a6158201a981b7806a61c6201a98342806a61bfe01a9873f806a6180e01a98769806a605aa080e80d3c3cf4034f08db00d3c2374034f01c700d3c0714034f01a300d3c06841bb100e1809a803861c1200e180b280386136600e180bc80386013200e1801380386015e00e180f48038603a200e18067803860e3a00e1838c803860e2a00e1879e80386044e00e1846d8038611ba00e180708069e038e01a780e28069e0f9601a7808e8069e034601a780d083762023b0087008ec3cf4023b0e05008ec1fe4023b0749008ec27d41e7100e1809a803861c1200e180b280386136600e1801380386015e00e180e88038602f200e1811380386013200e180f480386033200e1808e80386019200e1838e803860e3200e1838a80386010e00e18796803861e7a00e1839d80386079a00e186e7803861b5600e186c680386049200e186c180386180e00e180d380386035200e1862580386145200e1807083812044f00870113c3cf4044f0a610113c3cb4044f073b0113c35d4044f0d6f0113c16a4044f0d6d06b440386026a00e182ee803861e7a00e1840680386079a00e181e78038601c2022787048089e02ca022784d98089e0132022787968089e1b9e022786bc836020353008700d4c3cb403530f3d00d4c1cec03530dcf00d4c1a340353068b00d4c1a1c035309c100d4c16140353095900d4c161c0353068300d4c35b4035307e100d4c347c035303b905154069e049201a787968069e1e7a01a7839f8069e063a01a7809a8069e1c1201a780b28069e136601a780bc8069e013201a780138069e015e01a780f48069e03a201a780438069e14c201a7839d8069e079e01a781e68069e1b5201a783978069e1b9e01a783458069e0d0e01a783738069e05fe01a7818a8069e0e1601a784338069e01ba01a7806d8069e10fe01a785358069e1ace01a786b48069e0b5201a786ba8069e160201a786c08069e0bba074a80bcc04d402f30e0900bcc059402f309b300bcc009c02f300af00bcc033c02f300c900bcc1c7402f3071900bcc1c5402f30f2d00bcc3cf402f3073b00bcc0f3402f30dcf00bcc363402f3073300bcc3c5c02f307d300bcc27d402f307c900bcc2d9402f3036700bcc3ce402f307cb00bcc069c02f3038300bcc092402f3017900d4c301c03530ba500d4c283403530c3d00d4c0de4035307e900d4c3084035301a90113c2704044f0a1f0113c255c044f0b150113c19fc137d01a98796806a61e7a01a9839d806a6079e01a981e6806a61b9e01a986d5806a61b1a01a98343806a60d4601a981d0806a6140a01a98342806a6137a01a981868350202f3071500bcc02bc02f300cf00bcc3cf402f3073300bcc27d402f30f1700bcc1f4c02f30f3900bcc1f2c02f3024900bcc3cb402f3073f00bcc0c7402f307c900bcc021c02f30da900bcc1cbc02f3074d00bcc034c02f305e500bcc0f3c02f30dcf00bcc39f402f30ef300bcc26f402f301a900bcc0e8402f3036b00bcc0de402f3022700bcc08ac02f304db00bcc365c02f30ed300bcc2d6402f3017902cd40dae1b56036b879e80dae079e036b834380dae0d46036b834280dae1e5a036b839f80dae1c36036b867080dae0d16036b875180dae10da036b868c80a161aee0285811d831a20353024900d4c3cb403530f3d00d4c1cfc03530dcf00d4c36ac035309c100d4c287c0353031500d4c088403530e3700d4c34a4035303a700d4c0dd41d31) (ReplayFast.packedGroup 3 0x9855c80026155e0009802481f92000f01350003c0594000f071d0003c3824000f09b30003c009c000f00e10003c3cb4000f0f3d0003c1cfc000f083b0003c0c6c000f01a90003c06ac000f0dcf0003c3634000f06ef0003c0744000f01b30003c0664000f00cf0003c0334000f07190003c1c54000f073b0003c0f3c000f0dab0003c1a1c000f06a30003c0024000f07070003c3664000f033f0003c1f2c000f02a90003c36fc000f09b10003c006c000f01090003c044c000f00070113c2344044f0bcf0113c301c044f01670113c26f4044f070b0113c09ec044f06e70113c34ac044f0c370113c09641911001b83438006e1e7a001b86468006e1e5a001b839d8006e1b1a001b83468006e0d16))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x787968001e1e7a0007839f8001e0e76000786e78001e1b1a000783468001e0d16000783438001e004e000780708001e10760007818d8001e0352000783778001e019e0007806a8001e0356000782ee8001e000e000986d1800261a3e00098627800260fba000984ed8002616ca0009879c800260f960009838380026135e000987238002616ba) (ReplayFast.packedGroup 0 0x780b28001e0e3a0007838c8001e0e2a0007809a8001e1c12000784d98001e0bca))))
def a2 : List (Nat × Nat) := [(3,0x7983840bc05c), (142,0x23c0f303c00f807601f), (188,0x63407f83cc100078038810407c03b), (211,0x17e07982000fe079037017807c03b), (212,0x18d01fe0f306f010407e03b), (227,0x3b515f825c0f303880f807602f), (322,0x6f035814009f04e826011c08b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7150049c0c7c0f95003981d7800e61e5a0039879e800e60e760039879d800e61b1a003983f1800e616ee00398607800e61b7a0039809682882005703af0015c383c00570f2d0015c1f8c005707270015c1c8c0057002b001cc1ddc00730e45001cc14b4007300a504d8400ae1c1e002b81cc800ae1e5a002b879e800ae0e76002b879d800ae1b1a002b83f1800ae0132002b804e800ae0142002b84d9800ae08b6002b8607800ae02620d7c8004c383c001303990004c3cb400130f3d0004c1cec00130f3b0004c3634001305730004c151c001307330004c025c001300930004c27d4001304650004c1494001307c90004c253400130b9d0004c108c00130131047b4001e010e000787968001e1e7a0007839f8001e1e76000786d48001e0e5e000786c68001e026a000787048001e02ca0007838e8001e13660007838c8001e0e2a00078003800260012002b81cc800ae0132002b804b800ae0126002b804a800ae0f96002b84d8800ae135e002b84a6800ae0e0e002b83f4800ae0e9a002b82cc800ae0262002b8107823ca001300070004c04d4001300870004c00240057002b001cc00e401c3020f0070c1fcc0b310039809a800e61c12003980b2800e61366003982f2800e61e5a003986e7800e61b1a00398015800e60bba00398062800e603d200398004800e6000e0039879e800e60e7600398345800e60d0e00398346800e613a20039801c803861ad600e183b9803860b3200e184ed803860faa01a6801cc04d400730e09001cc0594007309b3001cc179400730f2d001cc373c00730d8d001cc00ac007305dd001cc0314007301e9001cc002400730f3d001cc1cfc0073073b001cc248c00730b9d001cc041c007307c9001cc069c0073073304fa400ae0012002b8003800ae026a002b8043800ae1e5a002b879e800ae0e76002b86e7800ae1b1a002b83a4800ae0b46002b82ca800ae13ea002b83f9800ae1246002b83e482e72001300070004c04d400130e090004c0594001309b30004c1c74001300870004c00240057002b001cc05e40073021102ca400ae000e002b809a800ae1c12002b80b2800ae1366002b82f2800ae1e5a002b879e800ae0e76002b86e7800ae1b1a002b82ee800ae041a002b83ec800ae0332002b8013800ae024609228013c3cb4004f0f3d0013c1cec004f068b0013c1a1c004f068d0013c2744004f0dcf0013c35ac004f07730013c276c004f0d9d0013c006c004f07bd0013c2344004f0121050f4006e1e7a001b84ed8006e1e5a001b839d8006e1b9e001b81de8006e02ce001b80ae8006e143e001b864b83122001300070004c05940013071d0004c1c64001307150004c04d400130e090004c26cc001305e50004c3cb400130f3d0004c1cfc0013073b0004c3cec00130dab0004c363400130009000dc04240037001b0013c3bf4004f03350013c009c005706e10015c3c9c00570deb0015c2d940057079d0015c2d74005707cb0015c1c1c135d002787968009e1e7a0027839f8009e0e76002786d58009e0da2002783678009e0796002781078009e1112002786b58009e1bd60027818f8009e16ca002783ce81f2a00370f2d000dc3cf40037073b000dc1cfc00370009000dc042400370007000dc05940037071d000dc1c6400370715000dc04d400370087000dc1a2c00370687000dc1a34003709d1000dc284c00370dcf000dc36ac00370d8d000dc1b44003706cf000dc381400370749000dc38ac00370595000dc27d400370335000dc248c003707c9000dc0f2c00370b65000dc22240037079d000dc0c7c0f95000980038002602ca0009838e800260e320009838a80026026a00098704800261366000982f280026010e00098796800261e7a0009839f800260e76000981e7800260d1600098343800260d1a000984e8800261426000986d4800260e5e000986e7800261b56000986c6800260da200098367800260d9a00098351800260012001b83a48006e1c56001b82ca8006e13ea001b84028006e066a001b83e48006e173a001b84918006e0796001b86f38006e1112001b86fa8006e063e001b817c8006e09b2001b83e58006e0fee001b808e8006e104a001b84408006e019e001b80158006e0b0a001b83428006e0f8e001b80628006e188e001b83ca8006e0e1a001b86038006e04320ea88004c001c001301650004c1c74001307190004c1c54001301350004c3824001309b30004c179400130f2d0004c3cf40013073f0004c1cec00130dcf0004c3634001306d10004c1b3c001305dd0004c3bf4001300c50004c0cd4001300cf0004c0024003703cb000dc083c00370889000dc35ac00370deb000dc0c7c00370b8f000dc2d94003707cb000dc279400370a89000dc2364003707ed000dc00940037001903f540026026a000987048002602ca000984d9800260bca00098796800261b9e000986c6800260bba0009806280026019e00098003800260e3a0009838c800260e2a00098343800261e7a00098646800260e7600098346800260d16000980048006e0f96001b84f28006e1512001b846c8006e004a001b800d8009e1ad6002786f58009e134a002785b28009e0ede0027800c81faa00370007000dc3cb400370f3d000dc1cec00370f3b000dc3634003706e1000dc23cc00370d9f05ce400261e5a0009879e800260e7e0009819a80026000e000980b2800260e3a0009809a800260e760009879d800261b9e000986c6800260da200098367800260e0e0009818f800260f26000984d7800261112000981558002606be000984d8800260012001b80838006e030a001b80c48006e1e4e001b84918006e13b607be8004c04d400130e090004c0594001309b30004c179400130f2d0004c373c00130d8d0004c1774001300c50004c0744001300070004c3cf400130a610004c0f34001306a90004c1a9c00130aad0004c2ae4001300390004c0124001307690004c1d54001305a90004c1cc400130bab0004c190c001309930004c0704001307bf0004c2c641bb1) (ReplayFast.packedGroup 3 0xdcf0049c36ac01270d8d0049c1b3c0127068d0049c1ccc012700990049c02740127009f0049c0284012707750049c144c01270e130049c116c012707190049c36dc01270ccd0049c392401270d7d0049c0c74012707150049c122c01270cc30049c3b2c01270dd50049c3cd401270a210049c1c3c012701a50049c3a9c012700bf0049c04f4012705bf0049c032c012709b70049c381c16e1002b8796800ae1e7a002b839f800ae0e3a002b84d9800ae0e32002b804c800ae012e002b804a800ae0e2a002b84d7800ae0f96002b8383800ae06ce05988004c383c00130f2d0004c3cf40013073f0004c00ac001300090049c00e40127071d0049c26d4012709b30049c1c64012700970049c06a40127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9386c68024e0d1a009383458024e0d0e009382ee8024e0056009383908024e0e4a009386b58024e0126009f841d8027e1072009f868f8027e06c2009f87988027e1c32009f80cc802fa012707210049c1c94012707c90049c27d401270f3d0049c1f8c01270b810049c177401270e0f0049c0e6401270f2d0049c1cfc012707270049c1c8c0127) (ReplayFast.packedGroup 0 0x9387078024e0732009387968024e1e7a0093839f8024e1b9e))))
def a3 : List (Nat × Nat) := [(3,0x3cc0bc05c), (4,0x1e608003c81840bc03f), (13,0x3819ab82e00f304001e40e2069), (19,0x5c01e60e004001e40e2060), (21,0x19701e60ba040018008203f), (28,0xcba0f304001e40c205e), (73,0x3cc100079030017408203f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d50052c38541af5009f81e48027e0002009f87968027e1b9e009f86c68027e0dde009f80f48027e01b2009f80688027e019e009f802e8027e0bba009f87078027e000e009f879e8027e0e7e009f839d8027e1b56009f83678027e0bca009f80d38027e0316009f80c38027e0306009f80898027e1ade009f86ed8027e0e3a009f838c8027e135e009f838a8027e013e00a582fe802960c1a00a583078029613ca00a584f8802961d5a00a5862f802960dea00a583e5802960b9200a584d8802961c9200a585f780296071a00a58153802961b6e00a58661802960e2600a5840b802960df600a584de8029606ee00a5866980296071600a5858f8301a013f0f2d004fc3cf4013f073b004fc0004013f0dcf004fc3634013f06ef004fc07a4013f005d004fc069c013f018b004fc061c013f0183004fc376c013f071d004fc26bc013f0719004fc2984013f0d75004fc16a4013f03c9004fc35bc013f073f004fc041c013f05e5004fc06cc013f00d3004fc1774013f03cd004fc001c013f0601004fc0eac013f068b004fc1a1c013f068d004fc2744013f0dd9004fc068c013f0961004fc3184013f0731004fc3bdc013f07d5004fc027c014b036f0052c1dcc014b0c81060e4027e1b5a009f84df8027e1e5a009f879e8027e0e7e009f86e78027e0da2009f83668027e106a009f84408027e0772009f81948027e0d06009f84e08027e1cfe009f87538027e1cee09bc802ec000400bb0f3d002ec0f3400bb0007002ec180400bb03ab002ec021c00bb0a61002ec3cb400bb073b002ec36a400bb072f002ec373c00bb0d8d002ec1aa400bb06a7002ec15b400bb0749002ec382400bb05a9002ec27d400bb0543002ec179400bb0009002ec1d3400bb0d75002ec0174013f06ef004fc35fc013f00d9004fc07a4013f05c7004fc236c013f09f1004fc0714013f09eb004fc1d54013f0a2f03b440176010e005d86d4801760e5e005d83a6801761e5a005d82b6801760d16005d8343801760d1a005d84e8801761426005d8368801760d9a005d81e5801761e26005d83f98017603fa005d82d0801761c56005d8440801761c62005d83fb81362001300870004c1d24001309f50004c1f24001307250004c1c840013071d0004c1c64001307150004c3cf400130b650004c3cb40013056d0004c3824001305430004c1794001305a90004c381400130a610004c1cfc0013073b0004c373c00130dab0004c3634001306a90004c1a340013068b0004c1a9c001306870004c002400bb07cb002ec047400bb079d002ec033c00bb005d004fc1bbc013f00c5004fc0f2c013f070d004fc20e4013f02a9004fc1f0c013f0df1004fc2abc013f08cd004fc1da4013f004903aa400261e7a00098043800260e92000984fa800260f92000985b2800261e5a000982b6800261c12000982a1800260b52000987028002614c20009839f800260e76000986e7800261b1a00098354800260d1a00098345800260d4e00098343800260e0e000983e18002616ba000986f8800260012009f81e58027e0dde009f806a8027e155e009f84668027e0ed2009f802481d5200130f3d0004c298400130f2d0004c1cec001300870004c1d24001305a90004c1a34001306870004c1a2c0013073f0004c1c1c001307c30004c37c40013031f0004c27d4001307c90004c1c94001307210004c1c740013056d0004c3824001305430004c179400130e050004c274400130a130004c373c00130d8d0004c1b44001306cf0004c20e4001308890004c0aac001303350004c26c400130e2b0004c2e7c001300d500c740006010e00018796800061e7a0001839f800060d1a00018345800060d0e00018000800260ada00098704800260a860009804c80026012e0009804a800260b4600098231800260e0e07c28000c0e64000300070000c0eac00030f2d0000c3cf40003073f0000c0024000303cb0000c2604000308390000c024c000305730000c07dc0001009381e58024e010e009383458024e0d0e009383468024e13a2009385098024e0da2009383668024e03f2009386fd8024e1bde0093826d8024e0fee08808000c0e6400030f2d0000c3cf40003073f0000c20e400030e0f0000c1cec000307e30000c1c9c000307230000c373c00030dab0000c3634000306d30000c1b44000306cf0000c1b34000309b50000c1ddc0003052d0000c156c000305710000c15cc000307210000c2e04000307190000c38bc000308810000c0294000300a90000c02ac000307250000c1c54000304430000c1974000305190000c13ac0003045d0000c375400030de30000c0a5400030db70000c2534000303630000c1c3c0003037f0000c12540003040b0000c0f4c000300010049c1784012705bf0049c2e1c01270a0f0520400261c1e000981cc800261e7a000981e680026000e00098300800261e5a0009839f800260e76000983f1800260e4e00098391800261b9e000986d5800261b1a00098367800260d1a00098345800260d0e000980048024e0126009f84da8027e0eee009f82968027e0ab6009f83908027e1702009f838c8027e0e4a009f838a8027e1baa009f80278027e0ae6009f80528027e0152009f80558027e0a32009f82758027e08ba009f86db8027e199a009f87248027e063a009f84a68027e092a009f86618027e0e1e009f82058027e0bc2009f879a8027e1d2a009f82218027e1442009f809e8027e0b7e009f84db8027e0ee2009f87038027e0346009f80768027e002a009f84b482dc2009f0f2d0027c26d4009f07210027c1c94009f07e30027c1c9c009f07230027c1ddc009f07190027c1c54009f0dd50027c3cf4009f0b810027c383c009f052d0027c0e64009f073f0027c1cec009f0dcf0027c20ec009f08390027c3664009f07d70027c1594009f03610027c13ac009f03bb0027c3cc4009f05710027c028c009f00a70027c013c013f0b5d004fc0654013f01d5004fc190c013f0977004fc1464013f045d004fc2354013f0ddb004fc00ec1e6d) (ReplayFast.packedGroup 3 0xab85b9802ae194600ab83e5802ae05560c1a8053c0174014f0f2d0053c3cf4014f073f0053c1c84014f00390053c1c94014f07c90053c35ac014f09f50053c20ec0e6500a5802e802961c1e00a58796802961e7a00a5839f802960d1a00a58345802960d0e00a584d9802960a8e00a5839080296007200a58798802960e4a00a5829e8029610760d1e804fc0004013f0f2d004fc373c013f0d8d004fc1bbc013f01e9004fc0664013f005d004fc383c013f0f3d004fc0f34013f0007004fc1804013f073b004fc1f8c013f068d004fc1a2c013f0687004fc027c014b09b30052c1c84014b0b8b0052c00e4014b0ed70052c3cc4014b07250052c14f4014b05450052c347c014b07c90052c38c4014b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab84fa802ae0e6600ab838c802ae0e2a00ab8000802ae1e5a00ab86e7802ae1b1a00ab8377802ae033200ab8052802ae019e00ab802e802ae0bba00ab879e802ae079a00ab8003802ae0c0200ab839f802ae1e7600ab8346802ae0d1600ab8343802ae1da200ab809c802ae136200ab84db802ae1b3e00ab83b8802ae11ee00ab875f802ae0c12) (ReplayFast.packedGroup 0 0x2ae1ad600ab804f802ae0f92))))
def a4 : List (Nat × Nat) := [(0,0x3cc0bc03f), (4,0x7f83cc0f003e), (39,0x3fc1e60e104001e408003f), (46,0x3cc0f005e), (73,0x1fc0f306e02040f2041), (79,0xf304001fc0bc041), (82,0x2e00f304001f80bc03a), (83,0xcba0f307882000fc05e), (85,0x6af31a03cc1dc0e004001f40bc041)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab81e6802ae000e00ab8300802ae0e7e00ab839d802ae1b5200ab86d5802ae138200ab850f802ae015600e180b38038601de00e180b68038601e600e18627803861b4600e1877e80386137a00e18558803861e7200e186038038608c200e18383803861a0200e185628038616d600e185ae803861c8e08cc8055c3cf4015709db0055c003c015700010055c3cb401570dcf0055c3634015706ef0055c06640157073b0055c02ac01c30c4f0070c367401c301210468402ae0e4a00ab8390802ae0e3a00ab838c802ae0e2a00ab879e802ae13b600ab8000802ae1e5a00ab86e7802ae1b1a00ab8377802ae033200ab804f802ae001e00ab8012802ae014a00ab806a802ae019e00ab802e802ae0bba00ab81e6802ae000e00ab8300802ae0e7e00ab839d802ae0d1600ab8343802ae0d1a00ab84e8802ae015600e1808380386022600e18723803861e0e00e184d7803860ee600e186cc803860e0e00e18154803860f9600e1877f826c2015707250055c1c840157071d0055c1c64015707150055c3cf401570b650055c276c015700010055c0f34015700070055c180401570f2d0055c1cfc0157073b0055c373c01570da90055c02ac01c30da30070c3ce401c304610070c1c1c01c30ac50070c2d7401c308cd0070c2abc01c3004903f2402ae1e5a00ab879e802ae0e7600ab86e7802ae024208d08012c0174004b00070012c3cf4004b0a610012c3cb4004b073b0012c0f34004b0dcf0012c1ccc004b059b0012c35bc004b09f50012c1f24004b0ba30012c03fc004b0a1f0012c059c1d69000f80008003e1e5a000f86e78003e1b1a000f83778003e0332000f804f8003e014a000f82f28003e0366000f80648003e00ba000f82ee8003e000e000f879e8003e0e7e000f839d8003e079a000f86d48003e0e5e000f86d58003e0da2000f80538003e0e3a000f838c8003e0e2a000f80558003e001e0025841d800961e2e0025801280386180e00e185d280386156200e1850680386020200e184e080386143e00e185618038601e600e180788038616fa07108012c3cb4004b0f3d0012c1cfc004b083b0012c0004004b01990012c0294004b00a70012c1c74004b07190012c1c54004b0f170012c033c004b03cd0012c001c004b06010012c1ccc004b09f50012c3ce4004b04650012c0c74004b005d0012c0eac004b02510012c3784004b099702d24003e0156000f80008003e1e5a000f86e78003e1b1a000f83778003e0332000f804f8003e014a000f82f28003e00ba000f80038003e1e7a000f839d8003e001e002582cc800960e66002585ce80096183a002584fa80096025a0025864080096026e0a1e8007c02ac001f009f0007c029c001f071d0007c1c64001f07150007c0004001f0f2d0007c373c001f0d8d0007c1bbc001f01990007c0294001f05e50007c0174001f00070007c3cf4001f073b0007c0384001f000f0012c26bc004b00250076c37ac01db0b9d0076c307401db013f0076c04b4143d0025804f80096014e0025838e800960e320025838a8009601da002583e580096078e0025879e800960156002585b280096000200258796800961b9e002586c6800960dde002580cc80096014a002582f280096019e0025802e80096000e002581d5800960e7e0025839d800961b56002583ce800961e5e002586fb800961532002585448009611b2002584d880096180e002584008009606fe002581c080096004a011d837f804760ea2011d810e81be2001f00010007c3634001f0f2d0007c373c001f06ef0007c033c001f009f0007c029c001f071d0007c1c64001f07150007c0384001f00ed0007c1f2c001f0bc10007c0174001f06430007c3cf4001f00ab0007c2d94001f09db0007c0664001f00a50007c06cc001f00d50007c1774001f03cd0007c001c001f06010007c1cec001f03bd0007c003c023b09e5008ec2a24023b08d9008ec31d4023b0ded008ec2454023b0025008ec3ce4023b07ed008ec1e2c023b0d8f008ec16c41dcd00ed8796803b61e7a00ed839f803b6066a00ed8055803b613b600ed804f803b6014e00ed838e803b6000200ed86e7803b61b1a00ed8377803b6033200ed8052803b603a200ed80d9803b601b200ed806b803b600ba00ed81e6803b6000e00ed8300803b60e0e00ed860d803b6055600ed84d7803b6136200ed872e83c6201c30f2d0070c3cf401c3073f0070c0cd401c300ab0070c027c01c300a70070c1c7401c307190070c1c5401c300010070c373c01c30d8d0070c1bbc01c301990070c029401c305e50070c034c01c300cf0070c017401c300070070c1cec01c306d10070c1b3c01c300e10076c1f2c01db031f0076c222401db035f0076c165c01db07310076c2e7401db0c1d0076c27d401db012d0076c320401db0137050f403860e3200e1838a80386000200e1879e80386079a00e18003803860c0200e181d5803861b1a00e185e08038601c200ed854c803b6100200ed8076804760e62011d86f48047613ea0f388076c1b4401db06cd0076c0d7c01db06830440403861e7a00e185b2803860e3200e1838a80386000e00e181d5803861e5a00e1839f803860e7600e181e6803861e7600e183f1803860e4e00e18391803860e3e00e1838d803860e2e00e186e7803861b5600e186c6803860f3a00e18007803861c9a00e186f4803861bd600e1866980386135e00e18734803861b5a00e18389803861cfe00e184e080386137e00e185e48366a0157009f0055c029c0157071d0055c1c64015707150055c000401570f2d0055c373c01570d8d0055c1bbc015701990055c0294015705e50055c034c015700cf0055c001c015703ab0055c3cf40157073f0055c1cec015703cd0055c36ac015706d10055c1b3c015706cd0055c1f2401570dd50055c27d4015707330055c20ec015703350055c02ac01c307310070c0d7c01c30dad0070c20d401c308810070c20cc01c309bf0070c0ee401c306830070c0c7c01c30a750070c200401c307cb0070c1e741531) (ReplayFast.packedGroup 4 0xab8000802ae1e5a00ab86e7802ae1b1a00ab8377802ae033200ab804f802ae001e00ab8012802ae014a00ab82f2802ae01aa00ab8067802ae019200ab802e802ae000e00ab879e802ae0e7e00ab839d802ae079e00ab81e6802ae1b5600ab8343802ae0d4600ab8392802ae13b600ab8390802ae0e3a00ab838c802ae0e2a00ab805580386074200e1807d80386020200e1807f803860d0a00e18070803b6022600ed8723803b6119600ed84d7803b6180e00ed8383803b60f9600ed854c803b6100200ed861b803b6137a00ed857a803b6000200ed879e803b6079a00ed8003803b60c0200ed8627803b61b460f388070c1c9401c307210070c1c7401c307190070c1c5401c30f3d0070c2d9401c3005d0070c383c01c300010070c0f3401c300070070c180401c303ab0070c3cb401c3073f0070c1cec01c303cf0070c373c01c30da90070c36ac01c30d8d0070c2e8c01c30c4f0070c368c01c30efd0070c3ce401c30a0d0070c0c0c01c304610070c301c01c30ce10070c1c1c01c302510070c38dc01c30ac50070c0b4c01c30b5b0070c2d7401c30cb30070c0a0417b100ab8392802ae0e4200ab838e802ae0e3200ab838a802ae1e7a00ab85b2802ae13b600ab8000802ae1e5a00ab86e7802ae1b1a00ab8377802ae033200ab804f802ae001e00ab8012802ae014a00ab82f2802ae01aa00ab8067802ae019200ab802e802ae1c1e))
def a5 : List (Nat × Nat) := [(7,0xf307882000bc041), (18,0x5c01fc0f307802000fc05e), (85,0x6ae07982000bc041)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf83ea8033e00ba00cf87078033e0a5a00cf87528033e144200cf82f58033e0c8600cf80d38033e03de00cf80f38033e007200cf81f08033e079a00cf80038033e0c0200cf81de8033e034200cf80b18033e12ea00cf843c8033e0b8e00cf80948033e13e200cf83ef81ed201570f2d0055c3cf40157073f0055c003c0157002d0055c1594015703370055c36ac01570ccd0055c26d4015707e30055c00040157073b0055c1c84015707250055c1f2401570b8b0055c0064015700a70055c1f540157005d0055c383c0157052d0055c3a9401570a210055c1554015701a70055c07c4015706430055c2bec015705eb0055c07bc015701e70055c1c9c015707230055c1ddc015700870055c18ec01570a7f0055c3704015704c50055c171c01570dc50055c27bc015703b506d9400b60032002d8796800b6001e002d84da800b60e42002d8392800b60fc6002d8393800b60e46002d83bb800b60e32002d838a800b61baa002d83e4800b61e7a002d85c5800b61702002d802e800b61c1e002d8296800b607c2002d8000800b60e7e002d839d800b61b9e002d8798800b61dde002d86ce800b6032a002d80db800b603aa002d82b9800b6005a00ab82b8802ae0c8600ab84bb802ae1e0200ab86ed802ae0a3200ab86dd802ae09d600ab85ae82aba005b0f2d0016c003c005b07e30016c1c9c005b07230016c3cf4005b073b0016c26d4005b0b8b0016c1c84005b07250016c1f24005b0d9d0016c2e24005b0b810016c1ddc005b07190016c1c54005b0dd50016c0064005b005d0016c3cc4005b0f090016c2b4c005b00010016c383c005b052d0016c0f84005b0eef0016c15cc005b00390016c156c005b03610016c0c64005b0363022e400661e5a0019802e800661c1e00198007800660a5a001981f080066136a0019800080066000e001981d580066010e0019879e800660e7e0019839d800660fc600198345800660d0e001981e5800660032002d82b2800b61dde002d8105800b60402002d85c4800b60ae6002d82ad800b60ae2002d818d800b61b7e002d818c800b605e6002d822e800b61162002d8457800b6014a002d8126821fa003303cb000cc3cb40033000f000cc26d400330721000cc1c94003307e3000cc1c9c00330723000cc1ddc00330719000cc1c5400330dd5000cc3cf400330b81000cc017400330e0f000cc14b400330001000cc0f3400330007000cc1804003303ab000cc1cfc0033073b000cc0f3c00330dcf000cc36ac00330d8d000cc1b44003306cd000cc1a340033068b000cc1a1c003306a3000cc201400330f1b000cc15c400330dad000cc20d400330881000cc1314003303b9000cc0ca400330683000cc155400330b93000cc110c003300fb000cc040400330141000cc04f40033055b000cc26dc00330771000cc02940033045d000cc1e740033001f000cc2acc00330a99000cc3ba4003300190016c00b4146900a58007802961e5a00a5800380296075600a58368802960d9a00a58440802960d0600a5822180296136a00a58390802960e4a00a583f1802960e4e00a58391802960eee00a5838c802960e2a00a586ea802961e7a00a585c08029600ba00a58707802960a5a00a5839f802960e7600a586e7802961b1a00a5818e8029606c600a5845780296062200a581e980296074e00a5820580296141e00a58591802960bc600a582df83252001f005d0007c383c001f00070007c0eac001f00870007c3cb4001f0f3d0007c1cfc001f06d10007c1b34001f000f0052c0f2c014b020f0052c080c014b020d0052c024c014b00250052c1c94014b07210052c1c74014b09b30052c1c64014b009f0052c20ec014b05970052c36b4014b08810052c1fdc137d009f86d48027e0b1a009f83ab8027e02de05a88012c3cb4004b0f3d0012c1cfc004b068d0012c1a2c004b06870012c347c004b083b06b54003e00ba000f87078003e0002000f80038003e0756000f87968003e1e7a000f839f8003e0e76000f81e78003e1b9e000f86d58003e1b1a000f83468003e0d16000f83438003e0dde000f806a8003e0332000f804f8003e001e0025801280296015600a583e4802961a3e00a58798802960e3a00a5838c802960e2a00a5806780296074600a585b980296024600a5809080296023600a5809280296014a00e186b5803860e1600e18603803860f9600e18128803861c6e00e1866a803860e0e00e181698038616b600e185ec8038605020cb28067c001c019f0f2d0067c3cf4019f073b0067c0f34019f0dcf0067c3c94019f0b530067c3674019f00ff0067c3cf4019f03cd0067c3cb4019f073b0067c3c94019f03b90067c0174019f00070067c0eac019f0dcf0067c0ef4019f0b510067c2344019f01670067c0574019f070b0067c298c019f0c490067c1b9c019f07050067c05cc019f068102674029600ba00a58000802961e5a00a586e7802961b1a00a5837780296033200a58346802960d0e00a58007802960d1600a58055802961a3e00a58798802960e3a00a5838c8029601c200a584de802960e2a00a583e48029613ea00a5804f80296004a00a580528033e019e00ed82ee803b61c1e00ed879e803b60e7e00ed839d803b6079e00ed86d5803b60d4600ed81d1803b616e600ed8091803b6024200ed8092803b6153200ed86b5803b60e1600ed8603803b6100200ed812a803b61b1600ed8373803b619aa00ed861b803b61a0600ed8398803b61ac609ae8070c017401c300010070c3cb401c30dcf0070c363401c306ef0070c066401c3068d0070c1a1c01c3000f0070c1a2c01c300ab0070c347c01c30f310070c1c7401c307190070c1c5401c307c90070c27d401c30da70070c027c01c300250070c029401c301b30070c033c01c305dd0070c3cf401c303cd0070c001c01c306010070c1cec01c303bd0070c2bd401c301690070c18a401c300ff0070c367401c308d10070c2dcc01c301230070c2a6401c309e50070c35ac01c308010070c1ed401c30d8b0070c2e9c0e61) (ReplayFast.packedGroup 3 0xa581dc802961cee00a5807d80296014a00cf85698033e137a00cf822e8033e05120db88055c3cb40157005d0055c383c0157000f0055c14b4015700190055c26d40157002d0055c1594015700a70055c000401570f3d0055c1cec015707210055c1c94015707c90055c1f8c01570b8b0055c1f54015701a70055c07c4015701e30055c00e4015700250055c1c9c015707230055c1ddc015707190055c1c5401570dd50055c2e0401570a610055c190c01570afb0055c033c01570ddb0055c18ec015700ab0070c13ac01c30b5d06fe4033e1e7a00cf87968033e001e00cf84da8033e0fc600cf80008033e0e7600cf83908033e0e4a00cf83e48033e171600cf800c8033e005a00cf82b28033e014e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x198390800661702001985c5800660e3200198392800660e2a001983e4800661baa0019800c800b60072002d82ad800b6005a00a582b280296100a00a58053802960faa00a580d38029603ba00a580ec8029603c200a58055802960ae200a586d68029606de00a5871780296158600a5826280296106a00a58221802960aaa00a585c9802961be6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x18391800061b9e000186d5800060da200018343800060d460001800380006075600018300800060002000f802e8003e1c1e000f800780066136a001983bb800660a5a) (ReplayFast.packedGroup 0 0x18796800061e7a0001839f800060e76000181e780006079a000183f1800060e4e))))))
def a6 : List (Nat × Nat) := [(0,0x1e605e), (18,0x6af07f83cc0e0060), (79,0x31a03cc1e0081038018008203b)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4786278011e0fa2004785338011e0ee6004783e58011e06c2004783838011e1072004784d78011e05560047855c8011e155a004784d88011e0092004780238365200bb000f002ec000400bb03ad002ec3cb400bb0f3d002ec1cfc00bb06d1002ec1b3c00bb0335002ec0d7c111100598003801661e5a0059879e801660e760059839f8016600020059808280166079a005986e7801661b1a00598346801660d160059834380166004a005980a380166183e005980a280166136e07708016c001c005b00190016c1794005b0f2d0016c3634005b0dcf0016c1774005b00bf0016c0664005b00010016c3cf4005b07210016c364c005b0f310016c00940e490019800780066000e0019870480066000200198043800661e7a00198796800661b9e001986c6800660a86001984d9800660bba00198390800661b2600198392800660a7a001980128006606c200198717800661e62001980d280066033200be8007c001c001f0e090007c0004001f00870007c3cb4001f0f3d0007c1cec001f0dcf0007c3634001f07e30007c3864001f000f000cc150c003309b3000cc1514003305dd000cc1c8400330b75000cc364c00330203000cc02fc00330725000cc0664003307cf000cc3cc40033002502a34003e000e000f870c8003e0002000f81d68003e010e000f87968003e1e7a000f839f8003e1b9e000f86d48003e1b1a000f83468003e0d16000f83438003e001e001981cc80066012a0019800c800b60352002d841c800b60f2e002d8706800b60e3a002d81e5800b60f86002d8562800b60bba002d8798800b6033200be800cc001c0033000f000cc026400330e09000cc000400330f2d000cc3cf40033073b000cc1a2c00330687000cc1a34003309d1000cc284c0033004f000cc1f4c00330733000cc37bc003309f5000cc1f2400330a67000cc1c940033072100154003e000e000f870c8003e0d16000f83438003e0d1a000f84e88003e1426000f8007800660e3a0019800c800b6009e002d802c800b61bde002c802cc000400b30687002cc3cf400b30c8d002cc3cb400b3073b002cc1a3400b3068b002cc1cc400b305a5002cc27d400b3014d002cc053c00b3076303b74013e0002004f80438013e1e5a004f879e8013e0e76004f83fc8013e0e92004f82d18013e13ea0d728016c3cb4005b00070016c373c005b0d8d0016c1bbc005b01e90016c0744005b01b30016c0664005b07190016c3cf4005b073f0016c1cec005b00010016c0444005b010f0016c1a1c005b0c8d0016c0f34005b068d0016c1a2c005b05dd0016c190c005b00390016c244c005b076f0016c1d8c005b09f50016c1ccc005b0f1f0016c2a74005b0a870016c2bec005b002d0027c0684009f09c10027c313c009f0dd90027c18ec009f0a7f0027c2ae4009f09bf0027c26bc009f027906da40066000e0019800480066009e0019810180062009f0f2d0027c001c009f0e190027c373c009f0d8d0027c0024009f05dd0027c0314009f00d50027c003c009f071d0027c1c64009f07150027c0004009f06870027c3cf4009f0c8d0027c1cfc009f073b0027c36a4009f07310027c1fbc009f05a90027c27d4009f07130027c1f24009f07d10027c2e3c009f07cb0027c299c009f07070027c165c009f09af0027c20ec009f01c703ab400661e5a00198003800661c32001986e7800661b1a00198004800660bba001980628006603a2001980d98006601b20019806b80066001e0019838e800660e320019838a800661e7a0019839d800660e7e0019800080066020a001981d680066010e001981e6800660da200198367800660d1a00198345800660d0e001983218006612260019801c80066136e0019800c8013e1a8e004f81d78013e0296004f86058013e0f96004f81558013e0e0e004f84d88013e135e004f872e8013e183e0f18800cc1a340033068b000cc1a1c00330f3d000cc323400330007000cc0024003305dd000cc3cb400330e19000cc373c00330d8d000cc0314003301b3000cc000400330643000cc244c0033076f000cc1d8c00330199000cc1cfc003300190027c00b4009f09a50027c20ec189d00398305800e6038209928016c3cb4005b0f3d0016c1cec005b073f0016c0004005b010f0016c0414005b0dcf0016c2e8c005b08d10016c05d4005b0167050f400661e5a00198003800661c32001986e7800661b1a00198004800660bba001980628006603320019879e800660e760019839f8006600020019808780066020a001981e6800660f92001980128006616a60019855a8006611a2001980ae8298a001f00070007c3864001f00010007c021c001f0f2d0007c3cf4001f073b0007c373c001f0d8d0007c1f8c001f07210007c2dd4001f0d930007c1c94001f07cf0007c1f24001f09f50007c1d24001f07310007c1ccc001f05dd0007c080c001f00250007c0314001f019907984001e1e5a0007879e8001e0e7e0007839d8001e0002000780888001e021e000780438001e0fc6000783938001e0e46000786e78001e136a000783bb8001e0ada000783908001e1702000785ba8001e1b260007838c8001e1c1e000783928001e0f9e000786d88001e0ab60007838a8001e0a5a000782b98001e08ba000786ea8001e004a000783838001e09d6000780038003e0ae2000f81008003e0c86000f80278003e1e62000f85558003e032a000f85578376a000f0f2d0003c26d4000f07210003c1c94000f00010003c3cf4000f073b0003c1f8c000f0b750003c1f3c000f05730003c1cfc000f0db10003c1174000f07070003c13ac000f07270003c1c8c000f07770003c1c64000f07150003c3754000f00870003c15b4000f0e0f0003c14b4000f0d930003c156c000f0b810003c0444000f010f0003c0414000f03cf0003c3634000f06d10003c1b34000f03610003c38bc000f08390003c0d8c000f04430003c0e64000f02ab0003c0f4c000f09b10003c3b64000f0f330003c1314000f00590003c1a04000f0f230003c20940aa9) (ReplayFast.packedGroup 3 0x1b80168006e0e3a001b80d48006e008e001b84678006e11a2001b81dc8006e00b2001b81b08006e004e001b80a38006e183e001b80a28006e14ce001b84db8006e0ee2001a802cc003c00b30f2d002cc3cf400b3073f002cc1cec00b30001002cc044400b3010f002cc0eb400b306d1002cc1b3c00b306cd002cc222400b30883002cc24fc00b3033f002cc1a041e29004780168011e0e3a0047838c8011e0e2a004780038011e0032004780008011e075a004780d48011e0bba004782f28011e00ba004780078011e1e5a0047879e8011e0e7e0047839d8011e0222004780878011e0d0e004786468011e0d16004783468011e13a2004786e78011e1b1a0047802c8011e171e004784ed8011e16ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73f000cc1a340033068b000cc1a1c00330019000dc006c004f00090013c0e64004f00950013c38340f85001b80038006e0032001b82f28006e001e001b87968006e1e7a001b839d8006e0e7e001b80008006e021e001b80828006e075a001b81e68006e1b9e001b86c68006e0d1a001b83458006e0d0e001b82ee8006e017e001b806a8006e0332) (ReplayFast.packedGroup 0 0x330007000cc0004003303ad000cc021c00330f2d000cc3cf40033))))
def a7 : List (Nat × Nat) := [(3,0x1e6040), (7,0x1f80f3), (12,0x3fc1e6080), (28,0xbe02000fa07902f816c07803b), (39,0x3f81e6078), (46,0x3fc1e60f1)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1002cc331c1cb5004f839a8013e12f207368018c0e1c0063002f0018c00c4009f0c010027c301c009f021906974011e065a004781128011e062e0892801ac0284006b0b41001ac08d417f9002d84c5800b6106204f2800dc0db40035000d8006800b6006a08fa8015c0004005703bb0015c0f3400570a4d0015c3194005703b10015c18a400570b510015c2fa4005708d30015c0f2c0057073f0015c1d04005701230015c19ac0057029d0015c2bd4005702070015c28c4005707490015c1cc400570e8f066f4009e0002002783908009e0e4a002783d38009e189e0027852b8009e13ee002785c58009e0e86002783ab8202a004b03dd0012c295c004b0cd30012c2e040fd5001b836a8006e18b2001b837b8006e116e001b8355821220033071d000cc1c8400330725000cc1ce4003309f5000cc202400330727000cc2e2c00330723000cc28240033004903ba4003e0e66000f83d38003e1426000f875c82b620013078f0004c1a240013069f0004c25740013087f04334001e19aa000786848001e1a2e06848000c373c00030f2d0000c3cf40003073b0000c1cfc000300010003c0414000f010f0003c001c00130e090004c003c00130009000cc013c00330019000dc00b400370025000dc006c004f036f0013c009c005700470015c1f24005707250015c2e3c005707210015c35cc005709b30015c00ac00b300af002cc374400b30199002cc0ee400b30e0b002cc1f8400b30681026d4011e001e004780168011e004a0047800d8011e06de004780138011e0032004780048011e000e004787048011e0002004787968011e1e7a0047839f8011e0e76004786e78011e1b1a004783f18011e13ea004783998011e008e0059848c80166033200598377801660056005983908016616ea005983e781c92008f068b0023c1a1c008f00010023c3cb4008f0f3d0023c1cec008f00090023c27d4008f07330023c053c008f068d0023c0534008f09b70023c351c008f000f0023c00b4008f00250023c006c008f036f0023c009c008f00190023c001c008f004f0023c1774008f073f0023c043c008f01050023c373c008f0d8d0023c0ef4008f03b90023c1f84008f03970023c1a04008f00bf0023c0664008f0f310023c2344008f071d0023c0574008f07190023c3124008f017304df4006e005a001b80128006e0032001b80038006e0012001b80278006e0bba001b80078006e1e5a001b879e8006e0e76001b839f8006e0002001b80878006e020a001b81e68006e1b9e001b86c68006e0da2001b83668006e0d52001b83538006e0d46001b87178006e034a001b805f8006e0332001b800d8011e16a6004787988011e119e004784688011e0e3a004781dc8011e02ba0047838c8011e1106004783408011e137e004787058011e02e60047859a81f220037002d000dc006c004d002d800c800b60012002d8796800b61e7a002d839d800b60e7e002d8000800b6020a002d81e6800b61e76002d86c6800b6169e002d80a4800b614ce002d8399827d2004f00090013c0004004f0f2d0013c3cf4004f073b0013c166c004f0c4f0013c1f741ae5001b80038006e1b9e001b879e8006e0012001b87968006e001e001b80128006e1c5e001b87538006e0032001b80278006e0bba001b87048006e0e7e001b839d8006e0002001b80888006e021e001b80828006e1b1a001b83688006e1022001b870a8006e017e001b80648006e01aa001b85618006e0036002781dc8009e106a002781d58009e039a0027838e8009e0056002785ec8009e0e320027845d8009e0e2a002784df8009e1cc20c068012c0024004b00010012c3cb4004b0f3d0012c1cec004b0d8502cc4006e1b56001b879e8006e079e001b83438006e0d46001b83428006e073a001b80038006e0032001b80048006e009e001b82ee8006e1e5a001b86c68006e1b9e001b80078006e1022001b870a8006e017e001b80f48006e0366001b80648006e0e7e001b84028006e191a001b839d8006e0002001b86e48006e0222001b81d68006e079a001b87178006e1d4e001b800d80096075600258300800960c1600258457800961162002581d3800961936002580128009e020200278013800b617ae002d822b800b604a203d08013c0064004f00090013c013c004f00070013c1774004f0f3d0013c0f34004f0f2d0013c3634004f0dcf0013c02fc004f01b30013c326c004f00d30013c0334004f00010013c0ef4004f0e770013c239c004f05cd0013c173c004f097b0013c244c004f09010013c2394004f05bb0013c18bc004f0789036c4009600120025802780096000e00258704800961e5a0025879e800960e760025829c8009613820025877b8162200370007000dc373c00370f3d000dc002400370f2d000dc003c00370e2f000dc3a9c00370019000dc013c003705dd000dc363400370811000dc3854003700bf000dc0354003700c9000dc38240037073f000dc1cec00370001000dc04440037010f000dc0414003703cf000dc07340037071d000dc00ac00370bd9000dc1c6400370337000dc1c54003709bf000dc0da400370e61000dc0de400370c07000dc3694003702d5040740066001200198027800660d0e0019879e80066191a00198796800660e7600198000800661b920019800780066000e0019839f8006602160019808280066075a0019804380066079e00198345800660d1a001984e8800661426001986e7800661b56001986c6800660d46001981e58006603f2001986fd80066041e00198106800660126001982328006609b60019870a800660b320019856c80066075600198189800660fee0019871780066100a00198342800660b12001983f0800661d4e0019818880066000a001981dc80066084600198470800660b7e0019808182302001300070004c382400130f2d0004c3cf40013073f0004c0174001300190004c0f2c001308390004c0e6400130009000dc083c0037020d000dc00940037053f000dc1c940037009f000dc1c840e39) (ReplayFast.packedGroup 4 0xcc50057c262c015f0ced0057c1b9c015f073f0057c1cec015f09b50057c0c04015f0d250057c3394015f0d290057c331c015f02cb0057c335c015f03930057c0e64015f03750057c34dc015f09bd0057c215c015f05d90057c08f4015f023b0057c26cc015f0cc30057c084c015f06490057c3004015f009f0057c269c015f002f0057c2e74015f01450057c04bc015f0c290057c3a14015f0c7f0057c032c015f091b0057c1cc4015f037d05e6400760002001d85f1800760766001d8416800760ea6001d8404800760156001d838e80076136a001d84d9800760e32001d84d88007612aa001d8712800760e2a001d84de80076137e001d82e98007612f2001d86a2800760b8a001d8600800760b86001d806880076003a00af83c0802be005e00af8475802be0c4a09d28055c1c8401570b8b0055c1c940157076503d34029e04fe00a780528029e116600a7865b8029e069608b48052c2dbc014b06910052c0c841139009f80008027e15aa009f839f8027e0602009f84c58027e19c2009f866b8027e1a72009f81e68027e079e009f81648027e198a009f86638027e1a4a009f839d8027e0de2009f83738027e062a009f845c8027e1c6e009f84ae8027e0d22009f80498027e17c6009f804f80296066600a581a182272013f084b004fc2274013f0339004fc0cf4013f02f7004fc2874013f0895004fc0cb4142d0093816c8024e142e0093835e80bf2010f0d65063c401760cf2005d83298297a00b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7a70057c287c015f02470057c0884015f0d390057c0f34015f03cf0057c0b24015f0c8d0057c1d84015f05a70057c2024015f00ab0057c1c74015f07190057c1c54015f) (ReplayFast.packedGroup 0 0x57c0004015f03a10057c2b54015f06f10057c1d94015f))))
def a8 : List (Nat × Nat) := [(0,0xf3), (3,0x1c80d4068033c18a0b00568280122084), (4,0x3a81c20de06a03401980cb064028013008a), (6,0x9701b809e03e01800bc052007), (7,0xd5e12807f03c00fc06a01c00bc052008), (12,0xed463505d019805e02b), (13,0xfd07c83d81e00ef06283041700a8), (14,0x1d0038a0fe07e03e01d40e407003001740b605602a013007603500c0042008), (18,0x65d2bf07141e00ac03800b0014006), (19,0xcba1c507801c00d4066), (21,0x76b35887142e00ff07782dc0e206a033013c060029), (22,0x38a0ae042813009002e), (24,0x5d0067832415a09d0420184082021), (26,0x31b174015c09704381fc08203f), (35,0x1fa0d0066832815a09d), (39,0x3881400600200082030), (44,0x35019e0bb05b828013e084), (46,0x1c20cd05d8274132091), (67,0xba409e04e0260082021), (73,0x1d60e106f034019e0cd063027411c08c), (79,0x1c20cd063030014c0a004f827412208c), (82,0x1e20ee07383801b20d7064031814c098), (83,0x7883b81ce0e006f035c1900c606002fc1740b1053026012c091), (85,0x716358197438a0e4), (87,0x76b38b039c19a0c004f8274122064)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98b0067c33b4019f03850067c0c04019f03050067c0c1c019f02e70067c0ba4019f0baf0067c1d04019f0d710067c22a4019f03810067c08f4019f0cc30067c1994019f06610067c1964019f09b30067c0b44019f02370067c1794019f00cf006ac0e4c01ab022d006ac0a0c01ab027d006ac0ad401ab0853006ac26bc01ab0b6b006ac216c01ab0cf1006ac0e2c01ab0095006ac347401ab0a71006ac396401ab05c5006ac1b7401ab009100424033e136600cf82f28033e046e00cf838e8033e0e3200cf84348033e108600cf81ba8033e0c9200cf84df8033e106e00cf805f8033e135e00cf85b58033e012a00cf80628033e136200cf856f8033e0b8a00cf804680212018b034b0629402fe053e08728020c00040083071d0020c1c64008307150020c091c008302210020c34e400830ad50020c0f34008303cf0020c0b2400830cc50020c262c00830ced0020c1b9c008306190020c189c008306290020c18b4008307430020c1d1c008300c50020c19f400830d590020c0324008300bf0020c3004008309bd0020c177c008300410067c0e8c019f03010067c0c1c019f02e70067c0ba4019f0baf0067c1d04019f07570067c35c4019f08a90067c08f4019f00730067c330c019f06650067c08dc019f00cf006ac21a401ab0843006ac0dd401ab09bf006ac23ac01ab0191006ac2d4c01ab0af3006ac0834172d00cf80008033e136600cf82f28033e0e3a00cf838c8033e0e2a00cf81c28033e050600cf813e8033e056a00cf86378033e135e00cf842d8033e032600cf868e831c2008300010020c1c74008307190020c26f4008307150020c3004008305df0020c186c00830bef0020c1c4c008306190020c1d0c00830ad50020c0f340083062b0020c18b4008306270020c33b4008302470020c21ac0083086d0020c0104019f03930067c0a0c019f027d0067c0a2c019f03750067c334c019f09bf0067c26bc019f07570067c23ac019f05b70067c16f4019f00530067c1e14019f07ab0067c1f14019f09b30067c0a6419c900c58000803160c3200c583a3803160e8600c5856a80316079a00c58316803160c5200c58313803160e3a00c5838c80316048e00c58110803161a7200c581e780316059200c5866280316131600c58676803160dce00c5839f803160e7600c584da80316060200c586928031619ca00c5869480316198e00c581658031619ae00c581c980316073200c581ba803161a6e00c5842b80316137a00c5811e80316047600c582ec80316136600c586618031611d600c58109803160c9200c5806880316032200c5804f803160f8200c580628033e066600a68062c0f2c018b07570062c2bd4018b01fd0062c081c018b07490062c1ccc018b07310062c1b54018b02ad0062c2f1c112900af8000802be048e00af8110802be1a7200af856a802be079a00af81e7802be059200af8662802be131600af8676802be0de200af8373802be0b4e00af8404802be015600af838e802be0e3200af80578031613b600c58313803160c5a00c583d380316017e00c5839f80316136a00c58180803161a4a00c58672803161a5200c5866380316059600c5866b80316072600c581cc8031606ea00c5869b8031610ae00c584de80316047a00c5811d803160bb200c584d980316198600c58475803160bca00c583248031601a200c5804f80316191e0772805fc0004017f0ad5005fc276c017f09f9005fc1c74017f0719005fc1c54017f061b005fc2fbc017f0713005fc334c017f06e7005fc0f34017f03cf005fc0374017f09ad005fc091c017f0221005fc34e4017f02c9005fc3314017f00e3005fc2664017f07a7005fc1864017f0747005fc1d0c017f062b005fc18a4017f0809005fc262c017f067d005fc3564017f00c9005fc3004017f09bd005fc0104017f03a3005fc0c04017f0305005fc0c1c017f02e7005fc0ba4017f0baf005fc1d04017f076d005fc1dcc017f0757005fc08f4017f002f005fc0844017f0145005fc01cc017f0ef5005fc26cc017f0b2105cb4010600020041838e801060e320041838a801061802004184de801060bbe0041830c801060e860041856a80106079a0041831680106079e00418072801060c4e0041867680106048e004184358010610da004181c98010605060041813e801060516004181ba8010610320041847580106137e004184d7801060eae004181b98010600a6004183f5801060f5600418020802fe136600bf83dc802fe047a00bf814c802fe161e07c48057c0004015f0ad50057c1bc4015f05a70057c2024015f00ab0057c1c74015f07190057c0f34015f03cf0057c0b24015f0c8d0057c262c015f0ced0057c1b9c015f02470057c0884015f0d390057c0e84015f07650057c1e9c015f07610057c287c015f05fb0057c1d0c015f07470057c02bc017f0d59005fc0324017f09bd005fc0314017f00bf0067c269c019f07410067c0c14019f0ce30067c21ac019f09250067c0ad410b500c98000803260cfa00c9856a80326131600c9867680326079e00c9812380326044200c981438032619ae00c98173803261ae20d208062c0004018b071d0062c1c64018b07150062c2b54018b02470062c3564018b0c010062c0e84018b0a1f0062c04bc018b067d0062c17ec018b07470062c1d0c018b098b0062c33b4018b02210062c26f4018b00bf0062c26ec018b07410062c0514018b002f0062c03140193086b0064c3a6c019303070064c22a4019307570064c0df4019302110064c2e0c01930153048e403160e3200c581c980316050600c5813e80316051600c584df80316135e00c583ab8031602d600c587288031603220916805fc0004017f071d005fc1c64017f0ad5005fc0f34017f03cf005fc0b24017f098b005fc091c017f0221005fc0c04017f0d25005fc3394017f0393005fc0a0c017f027d005fc0a2c017f02a1005fc0a6c017f02b5005fc0a64017f09bf005fc26bc017f0757005fc1ccc017f09b1005fc1cf4017f09b3005fc05ac1d61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcf81c28033e06f600cf81d08033e1ab200cf80648033e019e00d584358035610da00d5849280356072600d581418035604fa00d581ba80356103200d583248035606e600d5805180356002200d5841380356069600d5833580356053602908051c08f401470299042c400460e3a0011838c80046137e001184de80046135e001184d88004615be001180468004600be001185a4800461366001186aa800460bce00118051800460b8a0011872a8004613f6001182d58004618460011848280046002208f88067c0004019f071d0067c1c64019f00c90067c26f4019f067d0067c1c54019f0ad50067c1bc4019f0be30067c091c019f02210067c34e4019f03cd0067c0f3c019f02c90067c3314019f) (ReplayFast.packedGroup 2 0x356000200d582ec80356116600d5844e8035616de00d581da80356069e00d58475803561cbe00d5806880356167207c08053c0b2c014f033300534033e000200cf856a8033e0de200cf85f18033e048e00cf81108033e1a7200cf81e68033e079e00cf81648033e198a00cf84c58033e19da00cf83738033e0706))))
def a9 : List (Nat × Nat) := [(8,0xcb80ba05b02b81580a8026011406001e00e0040010006), (32,0x3a099701ce0cd04f8274122065), (81,0x3041760a004f827412c08e), (83,0x3c41ce0e006f035c19e0c806002fc1740b1053026012c091), (87,0x1d04e2c0e7066827c13a091), (95,0x3041600af055029813e08e), (98,0xe2839c1ae0b805b82c814c096), (100,0x19a0c1054827c13a091), (103,0x73f32e03a819a0c104f8274122064), (106,0x1cfc1fc0f607803b81d80e707003781b80d706403181800a60500274130096046010407c03b01800a4048008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x725006bc28c401af0b8b0641401fe0e2a007f86ae801fe1802007f8017828c200f70001003dc2dbc00f7084b003dc22cc00f7089d003dc331c00f70cd105ef401e60002007981c9801e601460079833e801e60e4200798392801e60de2007985f1801e6076600798643801e60e3e0079869c801e6079a007981e7801e6059200798662801e60742007981e0801e60d2a00798359801e60696007981a2801e619e2007981a4801e610ae00798079801e607320079815a801e6056600798496801e60702007983a0801e60e7a0079817e801e605c20079840f801e6110200798061801e600f2007b83ba801ee0e32007b84d7801ee137a007b84df801ee0302007b856f801ee1c76007b80c8801ee00be007b8469801ee02120a48803cc171400f3007b003cc175400f1007b838d801ee137a007b84d4801ee0efa007b82f3801ee1c76007b80c0801ee007e007b8042801ee032e007b8048801ee11a6007b80848233200f305c5003cc01e400f709bf003dc1df400f70033003dc01ec00ff007f043d401e60b8a007982e1801e60bce0079871d801e611d600798029801e600fe00798046801e612a20079853a801e617220079803c8035e1b8e00d7851b8346a0187071f0061c1dfc018709cf0061c26c4018707150061c26f4018709bf0061c1dd401870c010061c170c01870e3b0061c177c018708eb0061c014c121500af8000802be008200af8390802be0e4a00af856a802be0de200af85f1802be015e00c383968030e076600c386438030e0e3e00c381238030e044200c3869c8030e079a00c381e78030e059200c386628030e131600c386768030e0dce00c381d08030e0e7e00c3839d8030e060200c386928030e19ca00c386948030e198e00c381658030e19ae00c381c98030e06ea00c3842b8030e070200c3811e8030e047600c386618030e042600c383248030e013e00c380538030e004e00c380768030e17ce00c3813b8030e19ce00c381538030e055a00c381708030e05c600c384968030e103e00c380788030e068a00c387618030e01e600c380618035e0efe00d784d88035e137a00d784df8035e0eee00d782ec8035e0bda00d7871d8035e167200d7870882442018700010061c0e84018706f10061c2f8c018703b30061c009c018700f30061c0f34018703cf0061c0b240187098b0061c1cfc01870ce50061c0e64018703930061c1cec018707210061c1c9401870c870061c1b9c018700d70061403ce0e4200f38392803ce079a00f38313803ce149a00f38504803ce144200f380b381d22018700010061c1dd4018709a10061c1c6401870e250061c2ce4018705d30061c1c54018709bd0061c26fc018700c30079c300401e70e3b0079c034401e701990079c2bd401e70e51029b403c6000200f181e6803c6079e00f18164803c6131600f1839f803c619ca00f181cc803c6072600f18378803c617c600f1869c803c6198a00f18165803c6198e00f181d9803c6190e00f18373803c6116600f1844e803c616de00f181da803c6069e00f1872f803c601de00f1806b803c60eea00f184d0803c60e3200f18712803c6167200f182e9803c6137a00f184df803c6018600f182e1803c601a208ea806bc000401af06f1006bc2f8c01af03b3006bc009c01af098b006bc330c01af0373006bc0f3401af03cf006bc0b2401af073f006bc339401af0399006bc0e4c01af0721006bc1c9401af0c87006bc1b9c01af05c5006bc035c01e307770078c1c6401e309bd0078c26fc01e305d50078c170c01e305e70078c38ec01e308eb0078c014c01e3008d0078c254401e30a750078c263401e30dc70078c1d4401e306410078c301401e300dd04ff4035e000200d783788035e17c600d781d98035e004e00d781e68035e079e00d781648035e131600d7839f8035e19ca00d781cc8035e072600d7839d8035e0e4200d783928035e1c4a00d7859c8035e01ae00f182e9803c60f8200f1806c803c6033200f180f4803c6131a00f18488803c60c8200f18314803c6189200f183a3803c6149a00f18641803c6167e00f18398803c60e6600f185ba82cb201df071f0077c1dfc01df09b10077c26f401df09bf0077c1ddc01df07750077c170c01a900ed8000803b60dce00ed8378803b617c600ed839f803b6060200ed8110803b6079e00ed8692803b6131600ed8694803b6198600ed8109803b60c9200ed8053803b619ae00ed8165803b6112a00ed849a803b601c200ed817e803b6008e00ed85f4803b60d5600ed8359803b6114a00ed845a803b6116600ed8413803b616de00ed8337803b6052600ed832d82242008300010020c2b54008306f10020c2f8c008300af0020c1cb4008302470020c088400830d390020c0f34008303cf0020c0b2400830cc50020c262c00830ced0020c1b9c0083071d0020c010401db00cf0076c1cfc01db09b50076c0c0401db0d250076c339401db0d290076c331c01db02cb0076c335c01db03750076c34dc01db08570076c0e0401db023d0076c08ec01db09b30076c330c01db02130076c192401db009f0076c029c01db00d70076c09dc01db09350076c038401db02fd0076c011c01db0be90076c1aac01db06b30076c229401db08b50076c22cc01db08270076c2dbc01db066f0076c0a4c01db065b0448403860cfe00e181108038605c200e1817180386181a00e183328210201af0001006bc179401af0719006bc26f401af05d9006bc0f3401af03cf006bc0b2401af098b006bc1cfc01af0ce5006bc0e6401af0393006bc1bc401af0be3006bc34e401af0cc5006bc0b2c01af0cc7006bc1c5401af03b3006bc1b9c01af09bf006bc170c01af0895006bc2f9c01af0ce7006bc0a9c01af02ad006bc0b8401af02e3006bc26c401af092d006bc207c01af05c5006bc035401af03c1006bc0d1401af0ec3006bc255401af07c1006bc351401af00d1006bc034c01af00d9006bc286401af098d006bc371c01af0641006bc346c01af0743006bc2d9401af0a75006bc38ec0ead) (ReplayFast.packedGroup 3 0x101839980406040a010180be8040602920eec807fc060401ff0721007fc1c9401ff03cd007fc00cc01ff00ff0080c2e2c02030a210080c282402030ecf0398403fe101200ff8632803fe13ea00ff85db81cc201f7071f007dc1c6c01f70715007dc1de401f7077b007dc1c6401f7077d007dc38ec01f70775007dc060414f900f18000803c615aa00f18413803c6051600f1813e803c6050600f181c9803c6048e00f184c5803c619da00f18051803c6019200f186ac803c60e3e00f181e6803c6079e00f18164803c6056a00f18712803c60ba600f18713803c61a1a00f18672803c610b200f1842d803c600fe00f18017803c6070200f18668803c60e3200f18600803c61aa60774806bc1c8401af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3930082c091c020b098b0082c33b4020b00a30082c0324020b0c870082c0f34020b03cf0082c0b24020b03a10082c03c4020b07410082c1cf4020b0ce50082c331c020b01230082c0a84020b08570082c0e04020b01010082c1dd4020b07190082c26bc020b00ff04de404060e62010182f580402020700010081c27d4020709f703a3404060e62) (ReplayFast.packedGroup 0 0x20b00010082c2b54020b00d70082c0a2c020b00270082c09f4020b))))
def a10 : List (Nat × Nat) := [(32,0x1d04cb80ea066827c13a091), (60,0x197438a0f707503801a00cd06303041620ae05602a014009f04e826012c08e04601c40d4008), (61,0x7c03d81e00e707203801ae0d4064031815c0a8053027c130096), (63,0x32e97e038a0e0066830416209f04c0244082021), (87,0x741075033418009f04e825812206a), (97,0x1abccbc0fc05d02d815c0ac05402600e206803300d8060008), (107,0xcba1c507001a80cc060), (112,0x66832c18a0ad055028013a091), (118,0xe283a81c00de06b83341800bf05d02b814009d04b024411c08a), (119,0x73f32f03f81ec0f007703b01ce0e006f03701ae0c806303001740b605602a014c0a004e826012c08c01f00d8060008), (120,0x1978cba0fc07c838019a0c1058827c13a0960488184082037), (121,0x32e87141f007103501a40cc04c), (125,0x3579978ba20fc05d02b81580a8038819809e037), (127,0xcba1c507e01c40d4066028013c09803701800bc052008), (128,0xed61c507f03f00e206102780ec06e01a), (129,0x1da8e826af), (130,0x3b599741f80f907003341820b104f827412c091035019806e008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb80678002e13b6000b84fc8002e0e3a000b838c8002e0e2a000b830d8002e17de000b83898002e19a6000b83738002e079a000b81e78002e01ba000b84d68002e048e000b86ac8002e1802000b80648002e137a000b82ef8002e1316000b86768002e0146000b84d98002e01ca000b83138002e0cfa000b81108002e10b6000b842b8002e0536000b814f8002e056a000b811d8002e126a000b84d78002e1c86000b845f8002e0ea2000b84228002e1dc6000b800581db2003b0001000ec2b54003b06f1000ec2f8c003b03b3000ec0444003b0079000ec0104003b0753000ec20b4003b0809000ec02ac003b071d000ec1c64003b0247000ec0884003b0d39000ec0f34003b03cf000ec0b24003b0cc5000ec262c003b0ced000ec1b9c003b073f000ec26d4003b0301000ec3494003b0ce5000ec34a4003b0cc7000ec0b2c003b0cd7000ec0e4c003b0399000ec0dd4003b0857000ec26f4003b0381000ec08f4003b023b000ec1764003b09b3000ec330c003b0373000ec084c003b0649000ec027c003b00a7000ec03b4003b0be7000ec09dc003b0ce7000ec0a9c003b02ad000ec26fc003b02e1000ec0b8c003b09b1000ec24b4003b05c3000ec207c003b05c5000ec0354003b03c1000ec0d14003b0ec3000ec02bc003b0b39000ec0074023705b7008dc16b402370921008dc1f0402370e97008dc1904023700d1008dc036402370627008dc371c105501118509804461742011183d38276a015f00010057c1d4c015f082d0057c2024015f00ab0057c26cc015f071d0057c26c4015f05c50057c1c64015f09bd0057c26fc015f05c30057c1c54015f0c010057c26d4015f05e50057c1764015f0be30057c1cfc015f02cb0057c0ecc015f03a50057c0f34015f0b6f0057c2554015f08b30057c1f04015f03c10057c032c015f00d10057c0364015f07810057c3514015f001d0057c23ac015f098d0057c371c015f063f0057c18ac015f06030057c16e4015f08c90057c246c015f0a1b0057c274c015f01310057c15fc015f01bb02c0401e6000200798123801e604420079869c801e615aa007981e6801e6079e00798164801e6198a007984c5801e619da00798373801e604660079811b801e619860079811d801e600f200af839f802be060200af8694802be19ae0d36803cc088400f3067d003cc2ebc12490041800080106008200798390801e60e4a00798081801e615aa00798378801e617c6007981d9801e6190e0079838f801e6131600798676801e6079a007981e7801e6059200798373801e6048e00798110801e6074200798057801e61ab200798064801e600f2011181c5804460d720111835880446020a011185de804461a5201118434804460746011181838044605ce01118174804460e82011181c98044605060111813e80446004e0111840f80446057a0111815a8044605820111842d804461cbe0111844880446075a01118668804460e6201118079804460e9201118399804460c86011180888046e060a00d68088c17740223071b0088c084402230b670088c3004022307150088c1de402230c850088c1df40223017f062b404160c920818803cc000400f30247003cc2b5400f3098b003cc33b400f300af003cc028c00f300c9003cc356400f3067d003cc010400f30721003cc1c9400f30103003cc1bc400f30be3003cc0ecc00f30c87003cc1c7c00f3071b003cc088400f30d39003cc0f3400f303cf003cc0b2400f30cc5003cc1b9c00f303a1003cc01e4020b086b0082c21a4020b0e9b0082c390c020b08bf0082c0e8c020b03050082c0c1c020b03750082c2064020b0d710082c207c020b08a90082c1d04020b00d70082c009c020b02d10082c1994020b06610082c1964020b08430082c0314020b0a550082c20dc020b00bf0082c0414022302b90088c2d1402230cf10088c01ec0223010b0088c343402230d4f0088c223c0223002f0088c0ed402230c010088c030c022307790088c1dec022300fb0088c3acc08250105833e80416115201058330804160cb201058062804160e820105871380416076601058643804160e3e0105838d80416004e0105852a8041601ae0105840f804160e4201058392804161cbe01058398804161c4a0105808280446068a011186868044611220111801780446076a01118600804460186011183bc804460ef60111807d804461d6604128082c0ecc020b0c870082c1c7c020b071b0082c009c020b0a550082c035c020b02110082c03cc020b007b0082c1d24020b03c10082c1774020b06430082c2084020b0ec10082c06dc020b0c010082c2bcc0ef500798000801e6015e0079833e801e615aa00798378801e617c6007984c5801e619da007981e6801e6079e00798164801e6048e00798082801e600f201118671804461172011181598216a020b00010082c091c020b02210082c34e4020b0ad50082c0f34020b03cf0082c0b24020b0cc50082c262c020b0ced0082c0b9c020b022d0082c35c4020b0cc30082c0b4410a500798000801e615aa00798020801e60de2007985f1801e6076600798057801e6051600798013801e604fa00798141801e6048e007984c5801e619da00798051801e60192007986ac801e60e4200798392801e6020600798643801e60e3e00798110801e61a72007981e6801e6079e00798164801e6198a00798373801e610da007981ba801e6103200798168801e600f20105803d8041602160105839880416020a011180888046e0e66011b80898046e0536011b815a8046e0efe011b84e78046e1362011b83a08046e0e7a011b84df8046e1d0607748089c0004022702470089c088402270d390089c2b54022703cd0089c0f3c022702c90089c262c02270ced0089c042c0227028b0089c0e4c02270d590089c339402270c310089c1d040227077f0089c01fc1a19011180008044619a2011181508044606ca0b688085c0004021706750085c028c0217067d0085c0c5c0217036d0085c353402170e730085c0a8410b5) (ReplayFast.packedGroup 3 0xb80648002e137a000b82ef8002e0c56000b83168002e01ca000b83148002e0c4e000b8005802be075a00af8668802be0d2600af8496802be01aa00af8029802be015e011b845f8046e0506011b813e831ba01ab062d006ac189c01ab0b4b006ac23ac01ab0375006ac16bc01ab08530387402be136600af82f2802be0e3a00af838c802be0e2a00af8600802be00a600af80e7802be1cc600af805780356050600d5813e831ba015f002f0057c19f4015f02210057c21ac015f0e9b0057c0e8c015f03070057c207c015f0b670057c221c015f0d0d03a54002e0002000b803c8002e0082000b84168002e15aa000b83788002e17c6000b81d98002e0222000b83a98002e1012000b80558002e003a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb81238002e1316000b86768002e003a000b80518002e1366000b82f28002e17c6000b81d98002e0222000b80678002e13b6000b84fc8002e0e3a000b838c8002e0e2a000b830d8002e17de000b83898002e19a6000b81108002e1a72000b81e68002e079e000b81648002e198a000b80718002e1332000b830c8002e0e8a000b86ac8002e1802) (ReplayFast.packedGroup 1 0x2e0002000b856a8002e0de2000b803c8002e0082000b83a98002e105a000b84048002e0156))))
def a11 : List (Nat × Nat) := [(5,0x1d40cd053027c13a0910350184082030), (14,0x3a819a0c004f827412206a), (32,0x3a083a819a09f04e825812206a), (60,0xcd04f827412e091), (106,0x554094031814c09604702100ca04501c00c0052004), (130,0x1900a80538260112084), (133,0x3f41f20da06a03341820a004f827412c08e), (136,0x39f07140d4066), (137,0x1974c6c0f907b038019a0c105f02c414c09f04e8258122036)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xedb004ac00bc012b0c01004ac1de4012b077b004ac17b4123d007f803f8025614e60095856c8025603fe009580e18025611b6009580f4802560dde0095861480256005e0400803fc1c7c00ff071b003fc084400ff0f05003fc01fc012b0e2d004ac0d14012b08b3004ac2274012b00ef004ac0ed4012b034f004ac174c012b08d1004ac397c012b0199004ac3894191d007f8108801fe0386007f876d801fe11b6007f8017801fe03da007f8600801fe1d1607788020c1ccc008307490020c070c008308db0020c0d14008301ed0020c2274008303b50468400760002001d8390800760e4a001d83d3800760732001d81c9800760c42001d83a180076079a001d8518800761cf6001d8619800760ee6001d85108007616ea001d84fa80076189e001d84fe800760e66001d83d48007603fa001d8516800760386001d846d8007603da0a788001c0004000703930001c2b5400070d3f0001c1c7c0007000b0001c185c000706f10001c2f8c000700790001c091c000702210001c34e4000703cd0001c0f3c000702c90001c3314000703a50001c32340007098b0001c33b4000703830001c0e140007037b0001c0e8400070d590001c0324000700a30001c0394000702830001c09f40007028b0001c0ad4000702bd0001c0b0400070ce50001c2d14000708590001c216c00070cf10001c0e040007023b0001c0eb400070cd10001c330c000703730001c000c003b00cf000ec0074008307210020c28c4008307250020c288400830b750020c1db4008307a70020c27f400830e7b0020c1dcc008309f50020c313c008307330020c07f4008301c30020c014c0083007f0020c1ac4008302610020c223400830e270020c14440083077f0020401fe0002007f8123801fe0442007f869c801fe15aa007f81e6801fe079e007f8164801fe198a007f84c5801fe19da007f803c801fe10b6007f8349801fe19e2007f8145801fe04fa007f8064801fe1ab2007f8378801fe0dce007f8089801ea00a700010029c1c8400a707250029c1e9c00a707730029c27d400a707330029c07f400a706210029c1d0c00a706170029c02741abd000381e68000e0e5a000385098000e0b4e000383d38000e0ec2000384048000e143e000384dd8000e01560003838e8000e1366000385b58000e0e32000384d78000e0bca000380e48000e0e2a000384de8000e012a000380c28000e1802000380018014e0f3e005380088014e07160053851c80a42003b0001000ec2b54003b098b000ec33b4003b0247000ec01e4003b02b5000ec2164003b023b000ec330c003b03cd000ec0f3c003b02c9000ec216c003b0cd1000ec0eb4003b0381000ec0394003b0cf1000ec0884003b0d39000ec3314003b0b45000ec3394003b02c1000ec0af4003b028b000ec09f4003b0283000ec028c003b00c9000ec3564003b0393000ec002c003b0617000ec1bc4003b0be3000ec1b9c003b00cf000ec014c003b06b1000ec0414003b0261000ec2234003b0bbd000ec007400ff0e27003fc0e8c00ff02e7003fc27d400ff0c4f003fc207c00ff0bdb003fc310400ff0733003fc1cc400ff0749003fc2f8400ff0aa5003fc389400ff0171003fc06e400ff0643003fc3af400ff0ec7003fc2c5c0911005380008014e048e005381108014e1a720053856a8014e079a005381e78014e0592005386628014e1316005386768014e00f20053815a8014e10b6005383498014e01ca005386788014e05160053813e8014e0192005386ac8014e1a7e0053838f8014e0de2005383738014e00f6005380858014e01e20112800ec0004003b0247000ec0884003b0d39000ec2b54003b03cd000ec0f3c003b02c9000ec3314003b000b000ec185c003b00cf000ec1c84003b0725000ec2024003b0b75000ec2664003b098b000ec0ad4003b0ce5000ec1db4003b03a1000ec2884003b0621000ec1d14003b0ced000ec01e4003b0859000ec08ec003b0cc3000ec216c003b0693000ec3344003b0381000ec0394003b0cf1000ec0b04003b02bd000ec09f4003b0283000ec028c003b00c9000ec3564003b0393000ec34fc003b071f000ec1bc4003b0be3000ec2ef4003b0853000ec0b9c003b038b000ec1ac4003b0261000ec207c003b0bdb000ec2244003b0e27000ec3894003b0de7000ec007400a707750029c072400a700410029c1df400a701850029c01240f3d00418145801060506004181c9801060e2a004184de80106137e0041803f801061802004182e18010614b60041874a838aa003b0719000ec26bc003b09b1000ec26f4003b09bf000ec38fc003b05c3058d4002e0002000b856a8002e0de2000b85f18002e0766000b803c8002e1316000b86768002e0dce000b81e68002e048e000b81108002e0082000b84168002e0ea6000b84048002e0156000b838e8002e0e32000b838a8002e0222000b800e8002e1ab2000b80648002e019e000b80518002e1802000b84de8002e13b6000b83138002e0c52000b83168002e1366000b82ef8002e0f4e000b80578002e0e82000b82f28002e01ca000b83b98002e0016005381c58014e020a005384348014e0726005381418014e04fa005384788014e00a60c6e8072c000401cb0ad50072c262c01cb0ced0072c0f3401cb03cf0072c0b2401cb02470072c088401cb03050072c338c01cb08b90072c0b0410d500af8000802be048e00af856a802be131600af8676802be00f200af8051802be019200af86ac802be079a00af81e7802be059200af8373802be044200af81c1802be070a00af81bd802be074200af8180802be1a4a00af8672802be1a5200af81c9802be050600af813e802be053600af81ba802be103200af81b980042001700010005c0074001700c90005c2b54001702470005c3564001706f10005c01e4001700410005c1d4c0017082d0005c2024001700ab0005c1c74001707190005c262c00170ced0005c0f3c0017000b0057c0e4c015f0bb10057c2f2c015f0e9b0057c22fc015f095b0057c19941819) (ReplayFast.packedGroup 3 0x5d3003fc170c00ff0045003fc021400ff00d9003fc023c00ff0c8f003fc1f0400ff0a81003fc2a0c00ff03cb003fc397c0b21001d81cc800760e7e001d8165800760e76001d81c9800761a7e001d830b800760766001d81d2800760e42001d8392800760f4e001d850980076003a007f8617801fe1c82007f804a801fe00fe00ef8510803be101200ef852b803be13b200ef84fa803be042200ef8091803be0e6600ef8020803be194200ef82ee803be1e0600ef80f4803be18520774803fc1e9c00ff0a13003fc025400ff0e41003fc047c00fd009580c18025602f60ad8803fc1e9c00ff0a13003fc1c7c00ff071b003fc0e9400ff007f004ac266c012b09f5004ac313c012b0733004ac0844012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd29000ec331c003b02cb000ec335c003b0399000ec0dd4003b0857000ec0e04003b023d000ec08ec003b0cc3000ec084c003b0649000ec027c003b00a7000ec03b4003b0be7000ec09dc003b0ce7000ec0a9c003b02ad000ec0b84003b02e3000ec007400ff071d003fc26cc00ff0719003fc26c400ff05e5003fc171400ff09bd003fc26fc00ff) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2470001c088400070d390001c0f34000703cf0001c0b2400070cc50001c262c00070ced0001c1b9c000703a10001c0e4c00070003000ec1cfc003b0301000ec3394003b) (ReplayFast.packedGroup 0 0x700010001c002c00070ad50001c1bc400070be30001c01e40007))))))
def a12 : List (Nat × Nat) := [(1,0x3a819a0b104f8274122041), (5,0x1d40cd04f827412206a), (32,0x76b07f03b81ce0d7063029810007803881b80d605e02d814007c030), (41,0x65d0e283f81ec0e006081c40dc06b03001780b604f024810406e030), (74,0xe7e0fe07801bc0d604f), (87,0x197019e0cd060827c13a091), (114,0x38419a0c104f8274122041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4500194017e0e7a005f80248017e0eee005f84d08017e0e32005f84d88017e137a005f84df8017e0b8a005f82e18017e008a005f82f38017e1502005f804780212009301230024c1c8c00930c2d0024c3174009307270024c2974009308090024c27d4009307330024c1cc4009301f30024c2a94009301b90024c05c4009301390593400760002001d856a800761316001d811080076048e001d8001800760e82001d86948007600f2001d867680076079a001d81e7800760592001d86638007610ae001d811d800761986001d810980076047a001d81c08007619ca001d81cc800760602001d8692800760726001d866b800760e7a001d8005800760c42001d83a1800760de2001d85f1800760766001d869c80076198a001d81d2800760742001d833e800760506001d813e800760516001d8057800760536001d8150800760566001d839080076125a001d845c800760e4a001d83d3800761426001d804a800760092001d81d580076062e001d802180076003a005f83918017e185a005f862e8017e194a005f83938017e14ba005f807b8017e1012005f852b8017e13ea005f83998017e0e62005f80f98017e154a005f80dc8017e02e20b268024c0004009307210024c1c94009307a70024c284c009300950024c1884009307430024c1bc400930be30024c0ecc009303a10024c207c009308810024c20fc009308930024c0e7c009300430024c0074009307230024c30b400930ca50024c1c9c00930a5d0024c202400930a570024c27d4009307330024c1cc4009301f30024c2a94009301b90024c2a8c0093017104b54010e0e42004383928010e0f4e004383b98010e13ea004386278010e0e66004383988010e03e60d50800ec1c84003b0725000ec1e9c003b0a13000ec00740087071f0021c0254008706210021c188c008706170021c010c009307190024c1dfc009307750024c012400bf005f003fc2b6400ff0ac9003fc07d400ff0149003fc17ac1dd9005f83908017e0e4a005f807d8017e0202005f85f78017e13ea005f83898017e1012005f84fc8017e1702005f85ba8017e19a6005f86128017e14a6005f80488204a008707210021c1c94008707a70021c284c008700950021c1c54008709bd0021c26fc00870c010021c010c00bf0033002fc38ec00bf005f003fc1cc400ff0adb003fc27d400ff0b99003fc202400ff06e9003fc288400ff019107284017e040a005f85dc8017e032606e88019c0004006707210019c1c94006707a70019c284c006706210019c1d0c006706170019c295c006707570019c2b6400670ac90019c2dd4006701f50019c3b8400670a250019c06e41529001d838f80076135e001d83be80076139e001d83ba80076137a001d84df800760b8a001d82f380076008a001d82e180076010a001d8047800761502001d854182b22000700010001c002c00070ad50001c1bc400070be30001c01e4000702470001c088400070d390001c0f34000703cf0001c0b2400070cc50001c262c00070ced0001c1b9c0007037b0001c0e8400070d3f0001c1c7c00070003000ec21ac003b0869000ec390c003b08bf000ec0c14003b0307000ec0b9c003b0375000ec1cfc003b0949000ec19f4003b0d59000ec0324003b00a3000ec0e04003b023b000ec22a4003b0105000ec2064003b0665000ec1984003b0659000ec0dcc003b02d1000ec210c003b00c5000ec20dc003b00bf000ec007400670033002fc2f2c00bf099503be400ce0cfa00338454800ce0cca00338421800ce0cc200338051800ce103e0033830b800ce0706003381c2800ce002200338390800ce0e4a003383d3800ce14260033803f800ce05420033815c800ce17be0033872f800ce0066005f872c8017e17c2005f804a813ea00670e270019c1c7c006700cf0019c0f0400670033002fc1dd400bf0719002fc26bc00bf09b1002fc26f400bf09bf002fc010c00bf0adf002fc017c100500338000800ce167200338712800ce1c4e0033838d800ce0066008184de802060ef2008184d4802060efe0081860080206008a008182e9802060b8a0081801780206010a0081806c8031a006700010019c2ce400670e270019c1764006700ef0019c26fc0067077d0019c1dfc006700490019c00cc010306dd0040c0204172100ef8000803be0c4200ef83a2803be008a00ef82e1803be01de00f18409803c6161600f180df81c4201df01e70077c023c01df0a9f0077c2a0415b100cf87138033e0e3e00cf838d8033e00f600cf844e8033e1a1a00cf81da8033e005e00cf86008033e0e2a00cf83bc8033e0ef600cf838c8033e0efa00cf83bf8033e15c200cf83ba8033e009200cf80198033e00be06dc803fc000400ff0e27003fc1c7c00ff071b003fc185c00ff0b45003fc216c00ff0cf1003fc0b1400ff0cd1003fc01ec00ff036d003fc343400ff088f003fc00bc00ff03b5003fc300400ff0715003fc1de400ff077b003fc1c6400ff077d003fc1dfc00ff0ae1003fc1dd400ff0e59003fc012400ff0033003fc017c0db9001d80008007615aa001d8123800760442001d869c80076079a001d81e7800760592001d8662800760de2001d85f1800761316001d8676800760006001d84358007605ce001d8721800760e7e001d833e800761152001d8330800760dce001d8434800760192001d86ac80076020a001d803c800760cb2001d8062800760146001d84a4800760476001d845f800760cca001d842180076106e001d805f800761c4e001d840c8007605a2001d818380076060a001d869f800760e3e001d838d800760016001d8310800760e86001d830b800761462001d84d3800760e5a001d8067800760e42001d86ab800760e4a001d83d3800760ee6001d84fa80076189e001d83db8007614aa001d800e801fe10b6007f8678801fe058a007f8668801fe00f6007f81e5801fe1aa20d4e800ec1c84003b0725000ec1e9c003b0773000ec27d4003b02a1000ec0ae4003b0733000ec397c003b01fd000ec35440e61) (ReplayFast.packedGroup 3 0x381238000e04420003869c8000e15aa000381e68000e079e000381648000e198a000381d28000e1316000386768000e0de2000383738000e17c6000381d98000e001600038001800760e82001d8180800761a4a001d8672800761a52001d8663800760596001d866b800760726001d81cc8007610ae001d81c080076047a001d811d800761986001d8109800760c92001d800e800ce013e00338053800ce01da0033813b800ce19ce00338153800ce055a003381cf800ce05c200338171800ce125a0033840f800ce0066004583418221a006700010019c1cf4006709b50019c1c84006707250019c1e9c00670a130019c0254006706210019c1d0c006700430019c017c006704c10019c14ac0067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a1000ec035c003b0027000ec03cc003b00c3000ec0074006709c30019c355c0067074f0019c03741499001d82e9800761c4a001d84888007601f6001d80cc800761802001d80178031a001702210005c1a0c001703170005c0c9c00170e5f0005c207c001708870005c1b1c001708930005c0c040017073f0005c0b040e81000380008000e00f2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x247000ec2b54003b098b000ec33b4003b0079000ec028c003b0e27000ec0394003b00c9000ec3564003b0d3f000ec000c003b03b7000ec1b9c003b03cf000ec0f34003b) (ReplayFast.packedGroup 0 0xec0004003b0721000ec1c94003b))))))
def a13 : List (Nat × Nat) := [(1,0xea066827c13a091), (5,0xe283f41d60cd058828013a091), (14,0x19741f80f8078033819a0c105b02b815809f04e824410006c0330104060008), (33,0x3ab197438a0fe07e03c01c006e030013c07c030), (36,0xcbe1c507f03f00e206e03581840ac04f02500f806001a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b50019c1cf400670033001bc1874006f005f001bc1d0c006f0043001bc048c006f00370022c082c008b06e30022c07b4008b01910022c06dc008b095f0022c2aa40935003782ba800de092e00378276800de0a9e0037801b83b3a006709b50019c1cf400670c870019c035c006700f30019c1ddc006701230019c1c64006707150019c26f400670c010019c177c006708eb0019c077c006701910019c257c006706e302bb400760002001d856a80076048e001d8001800760016001d81db800760d4a001d803c800760442001d869c80076079a001d81e7800760592001d8662800761316001d8676800760de2001d8373800760706001d81c28007606f6001d81d0800760066001d81708007605b2001d816e8007605be001d8361800760d8e001d8365800760e7e001d86618007619ae001d84368007601c2001d833e800761ab2001d80518007601ca001d813e80076056a001d815e800760582001d81b9800760c92001d84248007606ea001d845480076168a001d842d8007619e2001d8442800760cb2001d844680076075a001d86538007612aa001d8713800760022001d8390800760e4a001d80228007600fe001d800e8024601ae00918079802460c520091871d80246149a00918504802461c9e009186ab8024616ee009183a480246005e0eae803fc000400ff0721003fc1c9400ff07a7003fc284c00ff0ad5003fc1cfc00ff00e5003fc255400ff06e7003fc0f3c00ff03cd003fc0e8400ff0615003fc187400ff0be1003fc1d1400ff005f003fc01fc012300db0048c0244013f0749004fc38b4013f074b004fc27d4013f0747004fc2d1c013f0773004fc07b414a1009182ee802460122009f84fa8027e0e66009f80d08023a012300010048c1c84012307250048c1e9c012300e50048c2b54012308090048c1dcc01230d570048c048c0123012d0048c03a416c1008f83998023e0e62008f846e8023e03de0820803fc288400ff074f003fc202400ff0a31003fc270c00ff09f5003fc292c00ff0733003fc1d2400ff01ed003fc068411b9005f80b08017e02ba005f80af8127a008b00010022c000c008b03b70022c2b54008b005f0013400ce00020033856a800ce048e00338001800ce0016003381db800ce00f200338110800ce1a72003381e6800ce079e00338164800ce198a003384c5800ce19da00338378800ce0dce003381d0800ce00660045839f80116060200458672801161a52004586638011619ae004581cc8011606ea0045842b80116047a0045811d8011619860045810980116059a004583248011601260045817e801161a86004581dd8011617d20045835e801160d8a0045844a80116116a00458449801160cfe004584208011607560045832b801160cbe004581c48011618a6004581e080116068e004584aa80116008a007f8088801fe00fe008f838e8023e1366008f838c8023e135e008f84de8023e0bb2008f83e08023e01a2008f84758023e0c4e008f80408023e160e008f8542838aa0103016b0040c05a401030a1f0040c1d241d71007f8088801fe0732007f839d801fe0e42007f806b801fe004e007f8392801fe185e007f8091801fe01e6007f8720801fe11a2007f8491801fe03da007f80cf801fe005e007f84af801fe11ea007f8716801fe025a04168022c0004008b03990022c1cec008b061d0022c1d0c008b0045003fc313c00ff0a57003fc01fc010307210040c010c010300ab0040c2dd4010307250040c1cb401030e410040c266401030ad90040c2b24010301bb076e401fe0e3a007f84d9801fe0e32007f84d7801fe137a007f801b801fe0bb2007f8474801fe01a207c08022c0e64008b0045003fc1c7400ff09b3003fc1c6400ff09af003fc179400ff09bd003fc00dc00ff016105944011600020045830e801160e86004581cc801160e760045869f801160e3e0045838d801160e4200458021801160e4a0045861780116024600458720801161246004580178011618020045838a801160ef2004583be801160bb2004580b080116006e0c568019c000400670ad50019c34fc0067071f0019c1c6c006707170019c091c006700030019c002c006706a50019c01e4006702210019c34e4006703cd0019c0f3c006702c90019c33140067098b0019c33b4006706f10019c1b9c006703830019c0e140067037b0019c0e840067067d0019c3564006700c90019c028c006700e50019c0a0c0067027d0019c0ad4006702bd0019c0b04006708490019c339400670b450019c21640067085b0019c33c40067088d0019c08ec00670a6f0019c0eb400670cd10019c255400670cc30019c24bc006703730019c29ec006703b90019c0ba4006702ed0019c21b4006708a90019c0dd4006701050019c196400670c530019c389c006700110019c0074006706150019c187c0067061d0019c2fb4006707430019c017c00670be10019c011400670033003fc010c00ff0123003fc233c00ff019b003fc067400ff007f0040c2884010308090040c27d4010307330040c1d24010301a1075d401fe0246007f81e7801fe079a007f806f801fe02be007f8074801fe022a007f8481801fe0b66007f8097801fe025a007f83f5801fe07aa007f83b58334a00bf0001002fc187400bf0743002fc185400bf0721002fc1c9400bf07a7002fc284c00bf00e5002fc2b5400bf03a1002fc313c00bf0a57002fc1d5c00bf0ad9002fc2b2400bf0e2b002fc1dcc00bf0a21002fc2dd400bf0d57002fc280400bf01a1002fc3b8400bf012d002fc07bc15c500458000801160c3a004583a1801160c2a004580728011612aa004580648011615aa004583738011617c2004580198011600860045809180116119e004580c880116033a0045808b8011601d20045831b801160c66004583188011610f60045875d8128a006700010019c2b54006703cd0019c0f3c006702c90019c1b9c006709c30019c355c0067074f0019c2024006700db0019c29e4006709f50019c07b4006707330019c32840e91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x123003fc07ac00ff01ed003fc2ecc00ff0e7901ff40116000200458390801160e4a004583d380116189e0045852b80116004e004585c5801160156004585ba801160c3a00458396801161332004583a18011615b200458564801160ee6004583ab8011603ea004580a480116168e004585bb8011603d6004580f88011617660045857b81002006f0827001bc0a6c006f066f001bc0d1c006f0293001bc2294006f065b0448400ce0002003381cc800ce0e8200338663800ce0e7a003385b7800ce125200338459800ce07820033849e800ce051e0033814d800ce051a00338334800ce071200338019800de0ad200378274800de0a56003782b5800de0aae003782b3800de02920e908019c00040067) (ReplayFast.packedGroup 2 0x1fe0292007f803f802460bd60091838180246037a009180f8823f200ff0123003fc01fc01230c870048c1dd4012307190048c26bc012309b10048c03fc1379007f84e3801fe0292007f803f8024612be0091852c802460c6a009184e7802460a1e009187678120a00ff))))
def a14 : List (Nat × Nat) := [(14,0x78033416209f04e8244082030), (25,0xe283f81f80f807803981c80e006b83501900c605f82f01740ae054027c13009604a01b80d405c0260100060008), (27,0x1c507f03f01f20f007403801ae0bf05b829813e096), (34,0x65d0e283f81f80f007203801ae0ba04c01d00e006e035017009e03e), (47,0x1f00c805401c40d2067), (63,0x197438a0fc06402e816c0ae054026010007f03e81d00e206e03501840b804f02600f8060008), (64,0x7142500f803881a80d204c01c00bc052008), (71,0x1dac1fc0fc04001e40ec06e034017807c038)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d8082800760c92001d8339800761986001d849d800761136001d8413800760462001d84a18007619e2001d8550800760cb202948001c000400070ad50001c0884000702470001c0f3c000706e70001c262c00070ced0001c000c003b002f000ec007400f30393003cc21ac00f30869003cc390c00f308bf003cc0b9c00f3073f003cc1d0400f30ca9003cc19f400f30d59003cc032400f3071f003cc22a400f30105003cc199400f30843003cc2f2c00f30995003cc1df400f3029f003cc21cc00f306c50379400be0002002f8001800be00f2002f8123800be0442002f869c800be15aa002f81e6800be079e002f8164800be198a002f84c5800be19da002f8183800be10d6002f8145800be0e7e002f8663800be05b2002f8198800be10ae002f817e800be0476002f81668330a003b0001000ec01e4003b0ad5000ec262c003b0ced000ec0f34003b03cf000ec0b24003b0247000ec0074005f0e430017c1cfc005f002f0059c3344016702a1042d400be0002002f856a800be003a002f8721800be0e82002f839f800be1952002f8123800be1316002f8676800be00f2002f8051800be079e002f845f800be0442002f833e800be10d6002f8173800be1152002f8332800be1086002f8067800be10d2002f8373800be0192002f86ac800be1032002f8325800be06e6002f832c800be0cc2002f84a4800be0702002f8378800be0006002f8352800be1092002f8082800be103e002f81ba800be060a002f81db800be1a72002f81e6800be0592002f8662800be0706002f81c2800be06f6002f81d0800be015e002f804f800be1cbe002f8443800be0796002f815c800be078a002f8360800be0d92002f842d800be19e2002f8653800be0ff6002f81d6800be0022002f85bf800be011a002f8600800be0186002f805b800be005e00b380598031e1cf6058a8061c000401870ad50061c007401870e430061c1d04018702470061c1cfc01870d590061c08840187098b0061c33b4018708690061c0dd401870ca90061c0324018700790061c028c018703cf0061c21ac018702e70061c2524018703810061c22fc0187067d0061c22a4018706650061c210c0187081f0061c1b9c01870d390061c0f34018702c90061c3314018700030061c1a94018703050061c1984018708190061c192c018706f10061c2124018700af0061c027c018708870061c0f14018706590061c041401870e5f0061c0ae401870cf10061c329c018706c90061c1b04018707fb0061c216c01870b7f0061c033c0187008d0061c3004018705db0061c0e840187037b0061c0e14018703830061c0dcc018700110061c1c84018707250061c1e9c01870a130061c0eb4018703cb0061c0e8c018703b70061c031c018701990061c030c01cb00d10072c295c01cb00270072c2b6401cb018706ab4034616a60be08061c1c84018707250061c033c018700c300594033e0bda00cf82f28033e137e00cf83ba81c62018707a70061c284c018703cd0061c023401870c010061c176c018700c70061c249c018701990061c1ccc01870e2d0061c234401870b510061c0574141100b78000802de074200b781bd802de070a00b781c1802de15aa00b781e6802de044200b781e7802de048e00b784c5802de19da00b78435802de05ce00b78721802de0e7e00b7833e802de115200b7832c802de0cc200b78373802de10d200b78064802de1ab200b78082802de060a00b78164802de00f200b78678802de194e00b781ba802de117e00b78332802de108600b7840c802de06e600b78051802de002200b78390802de0e4a00b783d3802de10b600b783a0802de16fe00b784a4802de070200b78654802de000600b781db802de1a7200b78662802de074a00b7805b8030e011a00c386008030e005e00c385188030e0ee600c386b08030e01ae00c385108030e16ea00c386ab8030e13ea00c3873c8030e13fa00c383998030e03da0ea08046c1c7c011b071b0046c1c54011b07790046c1dec011b07190046c1dfc011b077d0046c1dd4011b098d0046c023415bd00b38390802ce0e4a00b383d3802ce142600b38627802ce14ae00b38013802ce1c5600b3856c802ce0ee600b38510802ce034200b38096802ce11b600b380b1802ce03de08788057c029c015f0b450057c33c4111d00a7814d8029e05720c42804fc2dbc013f08a3004fc0b14013f0245004fc0a6c013f093d04594024607320091805980246058a009186868228a00ff0e79003fc234400ff08cf003fc058400ff09a9003fc05dc0941004582ed80116005e00c6801bc0f34006f0b51001bc2a44006f0c83050f400ce00020033806b800ce00860033830e81d0a003b0001000ec000c003b03b7000ec1a94003b0079000ec091c003b0221000ec34e4003b0ad5000ec0f34003b03cf000ec0b24003b0cc5000ec262c003b0ced000ec1bc4003b06e7000ec0e84003b000b000ec0074006707410019c1cf4006703010019c339400670d290019c331c006702d90019c335c006703990019c0dd4006708570019c21240067023d0019c08ec00670cc30019c084c006702cd0019c1924006700930019c0bf400670d430019c0eec00670be90019c1af4006708930019c0eac00670bd10019c090400670033001bc00dc008b08b50022c0acc008b02b10022c02bc008b0c430022c1c84008b03bf0022c1c94008b0045003fc01fc01230e170048c1d0c0085007f8390801fe0e4a007f83d3801fe1426007f8091801fe00fe009183998024615b6009184fa80246040a009184048024613ee009185c5802461442009185ba8024613da009180af8024601d200918528802461332009185b08024603aa009180978024615ee0402803fc048c00ff0721003fc1c9400ff07a7003fc284c00ff0b99003fc052400ff007f0048c1cc4012309f50048c2024012309f70048c2e2c01230a210048c2dd4012309ed0048c057c012300e90048c2944012309990048c2d84012301ed0048c04bc01230a590048c3a8407f1) (ReplayFast.packedGroup 3 0xb385ef802ce0e3a00b383ba802ce19a200b385b6802ce10b600b381bf802ce047200b3834e802ce10ba00b381b2802ce00f200b382e2802ce016600b783be802de00c600b78035802de085e00b7826a802de09a200b78266802de07e600b784be8134a016707210059c1c94016707a70059c284c0167073f0059c1d04016700bd0059c02c4016700bb0059c02e4016707150059c26fc01670bfb0059c3004016700710059c16fc016708c70059c009c01670ac90059c38ac0167007d0059c06c41dc9007983bf801e6139e00798031826fa005f00010017c1b14005f06a50017c1cfc005f001d0017c02fc005f0bdf0017c3344005f085b0017c34dc005f06470017c3314005f0d4b040c400760002))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc383ba8030e0e4200c382e28030e161200c383928030e00fa00c383d38030e142600c3805b8030e0ef600c380388030e14ae00c380138030e15b200c385ba8030e0eda00c380d68030e145a0ab6805bc2fec016f0c01005bc16fc118d00b38000802ce0d8200b381db802ce0e8200b3839f802ce195200b3838f802ce072600b381e6802ce16f6) (ReplayFast.packedGroup 1 0xc383a08030e0e7e00c386548030e0e3e00c3838d8030e017a00c380588030e017600c3805c8030e0e3a))))
def a15 : List (Nat × Nat) := [(1,0x66827c13a091), (14,0x1c507303801a80ca064030417c0aa054029c14009f0470230112084), (23,0x38a0f007783ac1c00d406703281900be05802a014009f0470230112084), (25,0x32e87141fc0fc07803800dc06a030013c07c030), (27,0x38a17007002000e206e03501980c00500260104060029), (34,0xa002000c204101f00f0060019), (60,0x18d816c0ae056010406c031), (63,0x5fa0b803f01900ac05402000e206e033814009e030), (70,0x65e2e887141740b605702b015007a01f00f0034008), (72,0x7f03f01e00e006082f01700b0050010407e030), (79,0x1fc0fc07c03c01cc0e006b832018c0c105e02e01600a004f826c130096), (83,0x1fc0f907a03a01cc0c105f82e013e041), (87,0x3f81f20f407403981c00d706a03041700a004f825811c041), (89,0x1c507803bc1d60e006b835019c0c805f02e81700ae056028013e09c04c0238062008), (91,0x2e8046013809801c008002c008), (97,0xc6a1c507f03c01c00ce05d02d815809c04c01b80d4037018809802c008), (103,0x65e05d02b008203d), (104,0x2e00fe06702b8100071037814008a030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef85d8803be0e3a00ef8390803be0e4a00ef82df803be0e7e00ef805e803be016200ef805d803be072600ef84de803be179600ef8039803be00ce00ef8422803be189e00ef852b803be0a1200ef827e803be09f600ef826f803be071a00ef85ba803be145a00ef875b803be1486099a8063c0004018f0bb10063c1c74018f07210063c1c94018f0c7b0063c0f3c018f03cd0063c3524018f08590063c216c018f0cc50063c0e04018f03ad0063c031c01df077d0077c26f401df00730077c313c01df0a570077c13f401df0b750077c03a4133100c780338031e00d600c782538031e093a00c786278031e01d200c7806d826620173024f005cc262c01730ced005cc1b9c017303cf005cc0a7c01730d23005cc1bcc017302eb005cc041410d1002f8000800be0e82002f839f800be1952002f838f800be0e36002f805e800be016a002f805d800be049e002f81c9800be1316002f8676800be079a002f81e7800be0592002f8001800be00fa002f8017802e6044600b98175802e6043e00b98664802e610de00b9866d802e6198600b985e5802e614aa00b98323802e60e3200b98627802e614ae00b986a4802e610b200b9842d802e60e3a00b985ba802e6198a00b981c0802e6075a00b98671802e60e4200b981d2802e60e4a00b983b6802e6133600b983d3802e60ee600b985bb802e601d200b983bc802e600da077a8017c0004005f073f0017c01f4005f07410017c32a4005f071f0017c02c4005f00b50017c02ec005f00b90017c093c005f03930017c262c005f0ced0017c0f34005f03cf0017c0b24005f06f10017c1b9c005f00030017c21ac005f08690017c0dd4005f002f0063c2f8c018f03b30063c1aac018f06b50063c031c01df03c90077c334401df033b0077c216c01df0c9f0077c215401df037f0077c191c01df03810077c330c01df07cd0077c08fc01df0cc50077c34dc01df02330077c08e401df0b3b0077c213c01df00790077c2dec01df03890077c1dd401df05c50077c03b401df0bfb0077c300401df00b70077c16fc01df00290077c022401df07830077c2b7401df00850077c30e401df098d0077c18ac01df01cb0077c18f401df090903d8403b60e3600ed838a803b60ef600ed803181df2018f00010063c1bc4018f073f0063c01f4018f002f0063c2f8c018f06b50063c0e4c018f098b0063c33b4018f024f0063c21ac018f03050063c21a4018f03bb0063c1d04018f0ca90063c1c7c018f071b0063c02f4018f00b10063c02e4018f03cd0063c0f3c018f02c90063c1b9c018f00030063c2f7c018f08730063c031c01db0d5b0076c085c01db0cc30076c194401db026f0076c09a401db08550076c216401db0bcb0076c295401db0a3f0076c0eb401db06970076c0dfc01db02310076c1c6401db077f0076c313c01db0a570076c1c7401db07750076c171401db07290076c1c8401db0b750076c2adc01db07250076c06bc0ee100c780008031e19da00c7835a8031e072600c7839f8031e00fa00c784398031e049e00c784358031e074600c784348031e0e8200c786548031e0e3e00c7838d8031e017a00c7805a8031e017600c781e78031e018e00ed86a4803b610b200ed842d803b6016600ed8662803b6070200ed8328803b6075a00ed8133803b61a4200ed85e5803b614aa00ed838c803b6189e00ed852b803b60e3a00ed8390803b616ea00ed8392803b6133200ed83d3803b60ee600ed8074803b60ef200ed803681dea01d30bfb0074c300401d305bf0074c04ec178500c783598031e0d6a00c781bf8031e0c8e00c786618031e103200c783e68031e0ca200c7840d8031e1c9600c7832b8329a01670d490059c2164016706510498401f60542007d814f82f7a005f00010017c1b14005f03b70017c1cfc005f024f0017c0e4c005f098b0017c33b4005f08690017c0dd4005f03cf0017c21ac005f02df0017c0b9c005f03050017c0e8c005f03bb0017c1d04005f0ca90017c1c7c005f071b0017c22fc005f00bd0017c02c4005f00b50017c02ec005f03cd0017c0b24005f06f10017c1b9c005f00030017c0e84005f002f003ec19c400fb0217003ec348400fb0b3b003ec085400fb092b003ec0ddc00fb089b003ec08fc00fb0381003ec2f9400fb0cc5003ec2d1400fb00b3003ec21cc00fb0941003ec39ac00fb038b003ec01f4018f037f0063c216c018f03ad0063c031c01d300710074c2f7401d3077b0074c26fc01d30bfb0074c1c6401d3077f0074c16fc01d3071d0074c1dd401d300130074c03a401db0a310076c33ec01db0b8103f5403a6000200e98390803a60e4a00e98662803a6079a00e98648803a6178600e984db803a60c0200e983af803a6133200e985c0803a6157a0d1a8063c0004018f07410063c1cfc018f0ca90063c1c7c018f0c4f0063c295c018f00c70074c1c5401d307190074c1dfc01d3071d0074c1dd401d307210074c009c01d300ab0074c1c9401d3061d0074c1cb401d307a70074c2b6401d307590074c1dcc01d30eed0074c372c172d00c783a08031e079a00c785fd8031e180200c78063803a6128e00e98072803a601d200ed828e803b61a6a05208074c313c01d303cf0074c0f3401d300130074c03a401db057b0076c387401db00df03f5403a60b7e00e98097803a6192200e984cf8287a01cb053b0072c04bc0a6900c786008031e005200c780448031e02a600c783808031e018600c7868d8031e1872046e8061c1474018705210061c24740a3d007d83a0801f60e7e007d8654801f60e3e007d805e801f60176007d805c801f600fa00c384d88030e0efe00c3838e8030e0e2a00c384df8030e0e4200c386008030e016e00c380388030e0e4a00c380a98030e14ae00c382918030e0a3a00c382908030e0a3e00c385ba8030e145a091c803ec1cfc00fb0741003ec02c400fb00bb003ec02e400fb00c3003ec1c6400fb0715003ec26fc00fb00b7003ec01c400fb007d0063c2c24018f0b8d0063c26cc018f05410063c06b4004d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x741005ac1cfc016b0ca9005ac1c7c016b00bd005ac02ec016b024f005ac0e4c016b098b005ac33b4016b06f1005ac1b9c016b03cf005ac0f34016b0003005ac02d401730cc9005cc2cec01730305005cc0bac01730869005cc0dd4017300c7005cc2dec01730c77005cc03b4017300b90077c1c7401df0bfb0077c300401df09bf0077c1c8401df00710077c018c01df07250077c313c01df0a570077c13f401df04f70077c2dd401df0d350077c278c01df0153048e4031e000200c7814f833a201730719005cc1c7401730721005cc1c9401730c77005cc03b40173077d005cc2fec01730c01005cc018c0173006b005cc1344017304cd005cc313c017300db005cc34d4017309e3005cc054c123900b58017802d60e8200b5839f802d6195200b5838f802d6049e00b581c9802d6131600b58676802d6017200b5805a8031e10d600c781118031e179600c784ca81df2016b0741005ac1cfc016b0ca9005ac1c7c016b0393005ac00bc016b00b9005ac31ec016b0c01005ac000c016b0bfb005ac2ec4016b098b005ac33b4016b03cf005ac093c016b08bf005ac02f4016b00b50063c02ec018f03cd0063c0b24018f06e70063c0e8c018f03050063c0bac018f08690063c0dd4018f08190063c191c018f00c70077c0a6c01df02a10077c0abc01df02990077c1dd401df00ef0078c1df401e300670078c01ac01e304a70078c127401e304a50078c12b401e301490078c247401e30153069a403be0e82) (ReplayFast.packedGroup 0 0x5ac00bc016b))))
def a16 : List (Nat × Nat) := [(23,0xe283c01de0ce066827c122031), (62,0x1e00ef067030417e09f), (89,0x5f02e81560a004f827012c08e), (90,0xe283c019c0cd04f8260122031), (97,0xb003c01c00ce06402d810007002f00d8040019), (99,0xee07203041600af054827c11c084), (114,0x7803801900ba0380164074019), (116,0x174013809804001840bc05b02800f004001a), (118,0xc6c5d105702b0082031)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85005cc020c017303a7005cc17fc01730023005cc1904017308b3005cc276401730999005cc0d1401730c110510402d6092600b58213802d6093600b58243802d607da00b581eb802d6091a00b58247802d6117a00b5875b802d601b60786803bc000400ef03cf003bc1b9c00ef098b003bc1bc400ef03cd003bc0b2400ef0ced003bc00bc00ef0cc7003bc005c00ef0061003bc092c00ef0301003bc0e4c00ef003d003bc2f9c00ef0077005ac0b94016b02d9005ac0b6c016b0875005ac04141b8500778000801de0496007781e6801de079e00778164801de005e00778663801de0602007781c9801de131600778676801de0de200778373801de19ce00778037801de10ea007783258206200df00010037c00bc00df098b0037c1bc400df03cd0037c0f3c00df02c90037c331c00df03010037c339c00df0be70037c0e4c00df0ced0037c087c00df02ef0037c330c00df02cd0037c193400df0cc50037c21c400df06f30037c370c00df02430037c1b24111500618000801860602006181c9801861a4a0061868b801861e1a006186958018605ca006186a1800f6007a006184ca8018613920061838d80186007e006184d48018600ca0490801fc0184007f00690260400f6007a003f801f801be096a006f8036813a2007f09cb001fc2954007f006f0258400f61396003d823f800f614aa0480800bc0004002f03cd000bc0f3c002f02c9000bc00bc002f0cc7000bc0c04002f0393000bc262c002f0ced000bc1bc4002f06e7000bc000c002f024f000bc3494002f0d17000bc3c34002f0caf000bc34ac002f0cdb000bc0de4002f021f000bc0b94002f02fd000bc350c002f0375000bc2064002f0d3b000bc0bec002f03bb000bc2fa4002f0bf1000bc191c002f0cc5000bc33cc002f0857000bc0ea4002f0399000bc0a6c002f0299000bc0e04002f0d55000bc00f4002f003f000bc1c7c002f09c7000bc1c8c002f0c2d000bc32fc002f09c5000bc3174002f0727000bc039c002f0809000bc295c002f09f5000bc32f4002f0733000bc275c002f0077000bc0fac002f0d0b000bc11e4002f047d000bc04ac002f0017005ac1d44016b05c5005ac06bc016b096f06e3401de00de007780b5801de07de00778257801de02560077800b801de035e007784b88240a007f0721001fc1c94007f07a7001fc284c007f077d001fc273c007f0715001fc26f4007f09bf001fc3004007f006f001fc313c007f0a57001fc2b64007f04e3001fc13dc007f0cff001fc1ca4007f0b81001fc2dd4007f09e7001fc1714007f0751001fc1dc4007f0dc7001fc039c007f012b001fc005c007f01af04b7400f60002003d81e6800f6079e003d8164800f6198a003d81d4800f60dce003d801f800f60e3e003d801e801de137a00778030826fa007f0723001fc30b4007f09c5001fc3174007f0727001fc039c007f0809001fc295c007f09f5001fc01a4007f0065001fc1ccc007f047b001fc1094007f03e9001fc275c007f01af001fc16fc007f05d7001fc04ac007f0017001fc25a4120d003d838c800f60e36003d83bf800f6007a003f83ba800fe0e46003f8393800fe14ae003f8034800fe00ca09a8801ec0004007b0721001ec1c94007b03cd001ec0f3c007b02c9001ec3314007b06e7001ec1714007b003f001ec1754007b003d003bc018400ef0069003bc133400ef03f3003bc135c00ef0c4f003bc036c00ef09e7003bc1ca400ef0771003bc039c00ef012b003bc06bc00ef0017003bc25b400ed003f8390800fe0e4a003f83d3800fe1426003f83bc800fe1352003f85fd800fe1802003f82f8800fe007e00b58032802d6010a00b58627802d614ae00b5856c802d6158e00b58045802d603ce00b585c5802d616ea00b584f3802d6132200b585aa802d61a0e00b581e5802d6128a04a68017c0e4c005f098b0017c33b4005f06f10017c1cfc005f07410017c32a4005f024f0017c1c7c005f071b0017c00bc016b0307005ac3414016b086b005ac088c016b0bcb005ac02c4016b077d005ac018c016b006704d4402c6000200b18127802c6053e00b185f98348a005f00010017c1d04005f073f0017c32a4005f071f0017c1c6c005f098b0017c33b4005f03cf0017c0e4c005f024f0017c22fc005f00bd0017c0f34005f02c90017c1bc4005f06e70017c000c005f002f0058c02d401630d5b0058c336c01630cc30058c0e8c016303050058c0b9c016302eb0058c0ddc016308690058c0dd4016302170058c02c401730719005cc1c7401730721005cc02e40177077d005dc0a7c01770c63005dc345401770d11005dc207401770ccf005dc344c017706f3005dc3a7401770859005dc1dd40177077f005dc0ecc01770a55005dc0e2c017703ad005dc33440177037f005dc009c01770a57005dc28fc01770b09005dc1db401770183005dc0794142100b98000802e60e4200b98392802e60f4e00b98509802e60e8200b9839f802e6195200b9838f802e60e3600b9805e802e6017600b98033802e600d600b98627802e614ae00b98254802e6094e00b9824e802e607b200b98572802e6094a00b98563802e6170200b98055802e616ea00b983ac802e60e2600b983d2802e613c600b9805c803c619a600f180ad803c60fd600f185ae803c601d601148058c0004016303770058c1d040163073f0058c32a40163071f0058c02f4016300b10078c02ec01e303930078c0f3c01e303cd0078c1c5401e309bd0078c2f2c01e30bfb0078c01cc01e300670078c19ec01e308450078c33ac01e30c4f0078c295c01e3038d0078c09b401e302690078c138c01e3098f0078c2f8c01e30bb10078c13f401e304f70078c33fc01e305030078c0ecc01e3071d0078c037c01e307eb0078c009c01e300ab0078c03ac01e3072d0078c1d6401e300b90078c056401e300ef0078c2e5c01e301bf0078c050c131100ef8096803be02da0902805cc0f3c017303cd005cc036c01730721005cc1c94017309e3005cc303c01730f0b005cc04b4172d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb98509802e6017200bb8564802ee143e00bb829a802ee089600bb87448266a004707a70011c1d84004707250011c1c840047071d0011c26cc004707190011c26c4004707150011c171400470bfb0011c16fc00470023005dc3a2401770085005dc16440177008b0545402e6000200b98627802e6142600b983b9802e6167200b9856c802e602920ede805ac0004016b03a5005ac0e64016b0387005ac0f3c016b03cd005ac26f4016b0719005ac1c74016b0721005ac1c94016b07a7005ac284c016b00b5005cc34fc01730b39005cc31f40173071f005cc1dd40173071b005cc1dfc01730779005cc174c017305c5005cc2fec01730c01005cc39c4017300cb005cc0364017301b3005cc251c0173) (ReplayFast.packedGroup 2 0x2381cc8008e0e76002380398008e18fa002386278008e017600238011802e6017200f1861781dca01770d3f005dc1c7c0177071b005dc1c5c01770acd005dc106401770401005dc10540177041f005dc10840177011f005dc07fc017701bd005dc050c01770149005dc32b40dc100b98627802e618fa00b9839d802e60046))))
def a17 : List (Nat × Nat) := [(11,0x38a0cd060827c122031), (17,0x6c30e283f81f80f007003681900c005f82e816c09c04c015809804101880a8052020), (23,0x38a0ce066827c122031), (30,0x1e00c005702b0150031), (31,0x3c01800ac02000c405e029), (48,0x1e00e406f035019e0cd06403141800a00488238108031), (55,0x38a0cd06502bc1580a104f824411a031), (59,0xe283c019a0ac054027c122031), (88,0xf107203401820b0057827c122084), (90,0x7141fc0fc078039c1c00de06b832018c0c005f82e816c0a8050827013009602600c405c02c01500a0020008), (93,0xe283f81f80f0070032017409c04c01c009e04101f00a8040018), (119,0xa401e40c20500248118052008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f0011c331c004700170011c0184004702510011c092c004703870011c1cec004703010011c0e4c004700030011c0e14004700770011c088c004708750011c0dd4004708190011c0414004706450011c191c0047064b0011c008c0053004b0014c1fc4005303810014c038c005300670014c02d4005300730014c01a4005300b90014c26bc005304e50014c10c4005304e70014c1ddc005300db0014c38e4005305bf0014c1c8c005300290078c054c01e307270078c39d401e30b630078c13bc01e303cb0736401ce136a00738390801ce0e4a0073839d801ce079a007381e7801ce059200738373801ce189e0073852b801ce0a9600738220801ce0aae007385ba801ce025e0073871c801ce0b7e0073808f801ce0eba007384f1801ce0052007380a9801ce1cea0073836d801ce0ad20073809d801ce065a007385ea81d8a00cf03cd0033c0f3c00cf02c90033c1bc400cf06e70033c2ec400cf00730033c019c01e3071d0078c313c01e30a570078c0fdc01e304fd0078c10cc01e304f70078c1c8401e300ab0078c2dd401e305bf0078c38e401e307250078c1cb401e3075d0078c00a401e30e750078c2b7401e30ac90078c04ec01e3032d0078c2f540ec500e380008038e070200e383788038e0dce00e381e78038e137a00e38071803c61a7e00f1838f803c618f600f183be803c617f600f18600803c600d600f1802a803c60bde00f182df803c6093a00f18253803c601e200f7869a803de17d200f78014803de019600f7817e803de1cea00f785df803de05c200f7861f803de149e00f784ce812aa01c700010071c26f401c707190071c1cec01c703cd0071c0f3c01c702c90071c1bc401c706e70071c272401c704270071c124401c703ed0071c123401c7048f0071c1ddc01c7071b0071c036c01c701210071c04bc01c707230071c1de401c707270071c202401c7075f0071c297401c709f50071c2c4401c707490071c038c01ef0733007bc2fa401ef0c9d007bc3b2401ef035d007bc0f1401ef03cb007bc1cc401ef0d91047b4038e139200e3838d8038e0ef200e381f68038e084e00e382df8038e03f600e384b18038e02aa00e380a98038e1cea00e384648038e093200e382e58038e065a00e385ea8038e01d209b68025c00040097073b0025c0f34009703cf0025c0b2400970cc70025c0e4c009706f10025c1b9c009703990025c038c0097004b007bc26f401ef0719007bc03c401ef09c9007bc11fc01ef0427007bc124401ef049b007bc0fb401ef048d007bc123c01ef0777007bc015c01ef05bf007bc052401ef01fb007bc037401ef00db007bc048401ef012f007bc1c8c01ef0f0f007bc2a3401ef0727007bc054c01ef01eb007bc0f0401ef08c9007bc34f401ef0cc1007bc0e5401ef09a3007bc282c0efd00f184de803c60e7600f1869f803c60e3e00f1863d803c60efa00f185fd803c6180200f18035803c60bde00f1824e803c6095a00f18253803c6029200f180ff83b7a0097073b0025c1b9c0097004b0078c01cc01e300670078c0fdc01e304fd0078c142401e304330078c13dc01e301490078c07fc01e305ef076f4012e009600b48071c000401c702a50071c2fa401c702fd0071c0b6401c702e30071c24d400b70845002dc198c1131004b84da8012e0e42004b83928012e0f4e004b85098012e0e76004b81c98012e0de2004b84c58012e0dce004b805c8012e14ae004b82748012e0ad6004b856b8012e0a96004b870f8012e0882004b82ab8012e1702004b80558012e0316004b80a48012e025e004b871c8012e16ba004b83a88012e00b6004b80a98012e1926004b86078012e009600e381e58038e173200e383a98038e064e0e66805cc01a4017304e5005cc10c4017304e7005cc13c40173012f005cc38e40173015304b1402d6081200b5803480fd2004700010011c00bc004703010011c262c00470ced0011c0e4c004700770011c088c004708750011c1b9c004703cf0011c1bc4004703cd0011c0b2400470cc70011c005c004700610011c092c004708190011c192c004706470011c0414004703750011c0e3c004702510011c0e1c0047073b0011c3234004700030011c0dec004703a10011c0e4400470be70011c34c400470e9f0011c21c400470d430011c0e64004702ad0011c0a9c0047038d0011c09ac0047039f0011c0b84004702e30011c0b5c0047092d0011c2f8c00470cc50011c32c4004703b30011c0e94004700b50011c008c017300b90071c101401c703fd0071c102401c704110071c0f9401c703fb0071c101c01c7040f0071c048401c7017d0071c052401c701430592402e6000200b984da802e60e4200b98392802e6074a00b9839d802e6079e00b981e6802e6017200e3807b8038e01e200e382fb8038e16ea00e3806d8038e0bfe00e38071803fe0e8600ff8404803fe146200ff8526803fe0aa600ff82a8803fe12c600ff859f803fe148a00ff80e28259a01ef073b007bc268401ef0531007bc14cc01ef0527007bc14a401ef0439007bc317401ef0c87007bc05f401ef01f3007bc04bc01ef01bb007bc280c01ef017104b3403c6136a00f18390803c60e4a00f1839d803c601e200f7821e803de087e00f78224803de086a00f78223803de024200f78097803de1c8200f78102803de037a00f782e2803de0bd600f7847b803de02ae00828078c26d401e307210078c1c9401e307a70078c1cac01e303a50078c1cec01e303cf0078c0f3401e300f1007bc154401ef055f007bc11cc01ef051b007bc15e401ef03e3007bc15bc01ef0b3d007bc037401ef0e39007bc390401ef0eb7007bc07ec01ef078d007bc076c142100f184da803c60e4200f18392803c6074a00f1839d803c61d1200f184cc803c618ba00f184fe803c613b200f184fa803c60eee00f18091803c61c8200f180a1803c6171600f18399803c6136200f1859f82c92017309b5005cc295c017303df005cc158c0173052b005cc1104017308df005cc15a401730b75005cc3a240f0d) (ReplayFast.packedGroup 3 0x9768014c0004005309b50014c1cec005303cf0014c0f34005300290025c1534009705270025c154400970a210025c10f40097054f0025c1d0c009702050025c050c009708090025c04c400970bb50025c074c148d00298091800a601ba0029806f800a601b600298097800a60052004b80258019e17f2006782228019e0e1e006780b38019e0f46006780758019e036a09028025c08140097012f0025c26d4009707210025c1c940097097d0025c2a6c0097052f0025c1d24009701530025c074c00970a090025c20bc12ed002984da800a60e4200298392800a60e62002982ba800a613ea002984f182c42004700010011c0f3c004706e70011c262c004706f10011c0f34004702c90011c33b40047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x67806d8019e02420067838a8019e040a0067861a8019e0e32006781ca8019e197607768025c26d4009707210025c1c94009707a70025c284c009703cd0025c012c00cf054b0033c110400cf05570033c2b2400cf097d07154012e136a004b80148012e0a52004b82a48012e0abe004b82ae8012e01ae004b83218012e0f46004b81008012e03ae) (ReplayFast.packedGroup 1 0x4b839d8012e079e004b81e68012e00960067867a8019e080a006782048019e07ca006786008019e080e006782078019e081a))))
def a18 : List (Nat × Nat) := [(17,0x7141e00cd054027c122031), (20,0x1c507e03e01900c005d027010c08403881980c204c0200080032008), (37,0x1c507e03e01e00e407003201800ba05802a414809c04c02181080660260100040008), (45,0xec05802b415408c), (90,0x78030015c09802000c4052018)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e30588403060cee088e803ac000400eb0cc5003ac0ea400eb073b003ac048c00eb09b5003ac1c8400eb0725003ac07ec00eb00750060c1ddc018307190060c26c4018307150060c175c01830a430060c26ac0183099b0060c2e0401830a210060c2af401830d1b0060c04bc140d0075839d801d6079e007581e6801d618ba00758787801d61486007580f5801d61a7a050c8039c000400e7073b0039c0f3c00e703cd0039c101400e704090039c0f9400e70c010039c101c00e703f50039c036c00e707150039c2f9c00e70d310039c33a400e707190039c0ff400e703990039c0ab400e707770039c104400e707230039c07ec00e70d3d0039c1c9c00e701eb05b1401a6000200698001801a6131600698676801a6005e006981e6801a6079e00698164801a6198e0069800b801a60dce00698378801a600c200698125801a604a200698011801a600960069839d801a607260069869f801a60e3e0069838d801a60e2e00698034801ce180200738566801ce0e2a007383bd801ce01da007382f7801ce0e3200738038801ce17ce00738698801ce19d20073838e801ce0eea00738627801ce14ae0073820c801ce0836007381cc801ce055a00738153801ce185e00738390801ce1716007383a1801ce084200738539801ce0e4a007383ab801ce0292007380ff801ce182600738738801ce03d20b548034c000400d3002f0034c008c00d303cf0034c33bc00d302db0034c1b9c00d3098b0034c1bc400d303cd0034c0b2400d30ced0034c331c00d300170034c018400d302290034c085400d302510034c092c00d303870034c1cec00d303930034c000c00d300690039c313c00e70073003ac13f400eb044d003ac15ec00eb0773003ac2f9c00eb0ce9003ac350c00eb05ef003ac036c00eb02ad003ac090c00eb02a7003ac39ec00eb0593003ac226c00eb0521003ac29dc00eb0ccf003ac09d400eb0ed5003ac0b2c00eb06af003ac1adc00eb06eb003ac163c00eb087d003ac19dc111d00738000801ce00d20073869f801ce005e00738011801ce079e00738677801ce05b6007381ba801ce0006007384c5801ce19da007381e6801ce059200738663801ce002e00738373801ce0de200738030801ce049600738128801ce0096007381c3801ce0e76007381c9801ce00ea00738698801ce019e0072803ac295c00eb0c4f003ac0f3c00eb03cd003ac2dec00eb04f7003ac10cc00eb071d003ac036c00eb011f003ac04bc00eb0d35003ac1c8400eb00ab003ac054c00eb0725003ac1cb400eb075d003ac278c00eb06db003ac23dc00eb0c6b003ac0eac00eb013b003ac07fc00eb0ac9003ac1d8c00eb0509003ac08fc00eb03510445401ce000200738627801ce0e52007382ed801ce005e00738011801ce079e00738677801ce05b6007381bb801ce0dce007384c5801ce0de2007381e6801ce059200738676801ce198e0073800b801ce00c200738114801ce042a007381ba801ce04a200738125801ce070e007381c9801ce0006007381d0801ce17ce00738674801ce1a8600738156801ce048600738153801ce185e0073844d801ce04e200738667801ce05960073835b801ce10fa0073803a801ce01960073803980306089600c1871080306086e00c1809782c4a00eb0001003ac0e6400eb0387003ac39c400eb0bbf003ac0f2c00eb01ff003ac2fac0b3d007384a3801ce1a6a00738093801ce0ee20a1e8034c000400d305db0034c34fc00d3071f0034c1c6c00d3002f0034c008c00d303cf0034c33bc00d302db0034c1b9c00d3098b0034c1bc400d303cd0034c0b2400d30ced0034c331c00d300170034c018400d302290034c085400d303750034c000c00d3024b0034c094400d3004b0034c0e1c00d3073b0034c0e4c00d303a10034c01c400d300750034c26fc00d3077b0034c1c6400d3077d0034c2fec00d3071d0034c2f9c00d30d310034c33a400d30d430034c17bc00d305bf0034c1c8400d307750034c0e6400d302ad0034c090c00d302a70034c39c400d307250034c226c00d3077f0034c033400d300cb0034c036400d3038d0034c333c00d305c50034c251c00d308c70034c0b2c00d300830034c17fc00d306070034c242400d309ab0034c27f400d30a210034c39041dbd004b80008012e079e004b83738012e1316004b83788012e079a004b81648012e00c2004b81c38012e0e76004b81808012e0726004b81d08012e0446004b86d78012e0caa004b843a8012e06ea004b86778012e042a004b86998012e15d6004b84a98012e1156004b85f18012e0766004b8025801a61a7e0069863e801a60e3e00698033801a600d200738039803060e2a00c185fd8030600ee00c184d7803060e3a00c183ba80306017200c1803a80306018200e3827a8038e0a0200e3827f8038e01ae00e383d18038e0c8600e380eb825da018309af0060c1c74018307210060c1c94018307a70060c284c018303870060c048c018300c10071c13e401c7050b0071c34d401c7012f0071c054c153500c182ed80306070e00c1809880306130600c180658030602a600c183ec803061ce200c1865c80306153600c187138030619ba0ada805cc1414017304f7005cc13f40173097d0283401de0bb600778035801de00aa0077803b802e60af600b982c8802e60b1e00b98101802e6026600b98060802e601960946803bc176c00ef0077005cc032c01730d35005cc260c0af900778376801de177e007781048167200e700010039c34fc00e7071f0039c1cec00e707190039c1df400e7071d0039c01ac00e707210039c313c00e70a570039c1c9400e709f70039c2e2c00e70a210039c2dd400e707a70039c273400e707730039c2cdc00e70de70039c278c165d0069838d801a60e2e00698600801a6159a0069838a801a60e320069838e801a60e4200698392801a60f4e00698509801a60efa00698035801a600aa00698564801a61c560069820c801a6082a006980a1801a60bba006980968309a00cf00010033c096c1735) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3cf0014c0f34005302c90014c331c005300610014c0e1c0053024b0014c0944005300230014c01a4005300730014c33bc005302db0014c0ddc005302290014c0854005303750014c1cec005303a10014c2f9c00530d310014c33a400530d430014c0e64005302ad0014c090c005302a70014c226c00530ccf0014c09d4005303b30014c0b2c005306af0014c1adc005306eb0014c33140053087d0014c030400530029003ac2f1400eb03c5003ac036400eb017d003ac052400eb01fb003ac236c00eb01eb003ac01d401c7091d021e401d603f60075839d801d6029200758091801d60b7e00758582801d201b309b5006cc1c8401b30725006cc1ccc01b30553006cc15dc01b309f5006cc036c01b3) (ReplayFast.packedGroup 2 0x7584d7801d60eee00758391801d60e4e00758097801d6079e007581e6801d601b60075867e801d602aa007580a9801d6162600758574801d609ba007584d5801d618ba00758573801d61c6604e08014c0004005300030014c1b9c0053098b0014c1bc400530ced0014c0e4c0053002f0014c005c0053))))
def a19 : List (Nat × Nat) := [(20,0x7141e00cd057827c122089038818406202e), (37,0x38a0f0070037819e0cd06002b415209c04c024411c031), (51,0x73839019e0b005782b415208b), (52,0x1c5078033413e091044810406202e), (57,0x38a0f0072038019e0c806002c015209f04e026011c08402000b8040018), (58,0x1c50b083e41a80c0057027c0c204902000b804001d00c8028010007), (59,0x1f80f807803801900c002080f006202f0100074032008), (92,0x3f01f00f0070032015c07002280b803a019), (96,0x1f20f607a03a01b00a9)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cf0010c0f34004300df0010c047c004300210026c01cc009b04310026c13a4009b04f10026c16fc009b013b0026c17c4009b01fb036f40086009a00218032800861c3e00218220800860ad60021828b800860ea2002185ae80086015a002180108015601f2005584b98235a002b0145000ac10ac002b04b1000ac12f4002b04c1000ac132c002b04b7000ac04ec002b0121000ac07ec002b0963000ac02b4002b0dcd000ac07ac002b0613046d4004e0002001380018004e1316001386768004e005e001381e68004e079e001381648004e198e0013800b8004e0dce001383788004e00c2001381258004e04a2001380118004e0096001381c38004e0e76001381808004e0726001381ba8004e19de0013810a8004e06ee0013816d8004e0026001580348005600aa001584e48005600520015838d8005600ea00158032800560246001584df800560856001581ed8005607e20015825e8005608d600158261800560996001583bd800560e320015806e8005601be0015806d80056025e001583a18005617d2001585f7800560eee0015817e800560e260015839180056073600158669800560e4e001583878005610120015852e8005616220015826380056002a008382fc8020e0276008384d58020e0db6008381658020e02b2008385998020e02be0902800ac1c8c002b0727000ac0e6c002b03cf000ac0f34002b00db000ac3174002b09d9000ac2ba4002b00150041c25a40107087d0041c1bf4010703c10041c1abc010706bb0041c1bac0181007584da801d60e4200758392801d60e7600758627801d614ae00758260801d615ae007582a5801d61c3e00758204801d60882007582b5801d6170200758055801d616ea007585bb801d60be200758097801d616ba00758387801d60b7e007583d2801d60eba007584f1801d601d60075803a8020e0db6008380aa8020e02a6008380ad8020e1186008385748020e0232008383088266a00eb0c4f003ac0eac00eb0143003ac04ec00eb0569003ac1d8c00eb023f003ac0d441115005580008015607220055839d80156079e005580318015600d60055802a801d616f600758266801d609a200758217801d614ae007581f9801d609ae0075838e801d6023e00758097801d61a6a007582f7801d60156007582ed801d617d200758065801d601ea00758396801d605fa00758376801d6177e007581cd801d6079600758104801d61c5600758481801d615920075833b801d61d8a007581da801d60daa0075843e8218200d30069003ac018c00eb006b003ac133400eb04d1003ac10bc00eb03f3003ac34d400eb01ff003ac17bc00eb05db003ac032c0dd900698034801d608120075803280fc200d3073b0034c00a400d301490034c26d400d307210034c1c9400d307a70034c284c00d30069003ac313c00eb0a57003ac130400eb054b003ac387c00eb0441003ac2e0400eb0b75003ac2ddc00eb004d003ac04bc00eb070f003ac03ac00eb00750041c03d4010701530041c240c01070a8f0041c1b6c010703b50041c0f2c010701f70041c2e640107013b0041c159c010706d50041c2664010706770041c21f410c1007582df801d6025e00758627801d60e520075870f801d6136a00758390801d60e4a00758464801d6162600758574801d60bc60075828b801d60ee2007584cd801d60ace00758573801d60a560075805483ada00d3073b0034c052400d309c90034c1c6c00d3018b0034c0f3c00d303cd0034c019400d301230034c07ec00d309bf0034c10ac00d303db0034c1dec00d304bd0034c11ac00d3091d0034c1c6400d305bf0034c2fbc00d300df0034c04bc00d301530034c056c00d307770034c1c4c00d308c90034c334c00d305cb0034c2d7400d3070f0034c03ac00d30ae90034c046400d30c5d0034c184401d1002982ab800a600ca04be8009c00040027002f0009c008c002703cf0009c33bc002702db0009c1b9c0027098b0009c1bc4002703cd0009c0b2400270ced0009c331c002700170009c0184002702290009c0854002703750009c09440027024b0009c0e1c0027073b0009c0e4c002700030009c01a4002709b50009c1c84002707250009c1e9c002700730009c00a400270a310009c26e4002705570009c15640027043f0009c1dcc002704e70009c2e0400270b8b0009c2dd4002707430009c16fc002707670009c1edc00270be70009c34c400270ce90009c350c00270c030009c14a4002703990009c0ab4002702430009c0a9c0027070f0009c15840027089b0009c1454002702710009c333c002705d70009c004c00eb0755003ac0b2c00eb08c7003ac071400eb0771003ac076c147900298000800a6000600298373800a6131600298378800a619da002981c9800a6005e0029800b800a6079e002981e6800a6059200298663800a600c2002981c3800a6049600298128800a6004600298034800a600e6002984da800a619de0029816d800a606ee00298114800a606ea00298025800a600520075852b801d609820075856b801d60a960075870f801d6088200758274801d60156007582f8801d6025e007585f3801d61a6200758674801d60a56007581cc801d6055a00758121801d6054e007582b5801d611360075828b801d6071a00758138801d60b8a00758589801d60ea600758044801d6038a00828014c0004005300030014c1b9c0053098b0014c1bc400530ced0014c0e4c0053002f0014c005c005303cf0014c0f34005302c90014c331c005300610014c0e1c0053024b0014c0944005300230014c01a4005300730014c33bc005302db0014c0ddc005302150014c0dd40053073b0014c048c00530029003ac26bc00eb04e5003ac10c400eb0cfd003ac1ddc00eb00df003ac036c00eb012f003ac1c3c00eb0723003ac1c9c00eb0809003ac1d7c00eb0a5d003ac27d400eb0b11003ac13b400eb0075006cc2a6c01b30963006cc1b6c01b30731006cc13c401b303ab006cc04ec01b30cab006cc26dc01b30243006cc0d441115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8750026c0de4009b02510026c092c009b03870026c1cec009b03cf0026c013400e708270039c08d400e70d2d0039c19b400e7025d0039c214400e708530039c198c00e706570039c199c00e702cf0039c0a4c00e702970039c2f8c00e7084d0039c0f0400e7034d0039c0e6400e702430039c0a8c00e70c3b0039c222c00e703c50039c01cc00eb0065003ac295c00eb0e1f003ac110400eb052b003ac2b2400eb0b81003ac1d4400eb0143051d401ce09d200738546813c2009b00010026c330c009b03930026c013400e706a10039c01a400e702fd0039c261c00e702cf0039c21dc00e70be30039c0d64116900698000801a60d82006985f1801a604be0069835580156113e0055832f82282009b073b0026c0e4c009b088b0026c288c009b03810026c013400ab0073002ac10c400ab04e9002ac13c400ab05bf002ac17c400ab08c5002ac055412c5004d84da8013600ca004d852b801361c3e004d8204801360882004d82b5801360a2e004d8295801361702004d83a8801360b7e004d82f880136118a004d8056801360b8a004d80458371a004309b50010c1c84004307250010c0e9400430c5d0010c1ddc004309af0010c019400430c4f0010c295c00430b7504cc40056000200158661800560e76001586638005607520015866280056046e001581668005605fa00158429800560776001585f48005607160015812e80056002a00218010801360a96004d8032813920043073b0010c0e4c0043) (ReplayFast.packedGroup 1 0x26c0004009b09b50026c1c84009b07250026c1e9c009b0a130026c330c009b0ced0026c0e4c009b))))
def a20 : List (Nat × Nat) := [(9,0x7141e00cd04f8244112031), (10,0x7141e00e407003501a00cf06503201800ae05602a413e09c04c023811408804201840b605802000c404000c), (16,0x1c5078035c1800ae02d010006202d), (20,0x7803801800ac030010006202f), (38,0x38a0fe07803901bc0dc06d834019e0ca064030015c0a9050827c138091045022010806102c010006202d), (42,0xe805802a414c088), (52,0x3ec1de0e405802a4110087)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x393000ac262c002b0ced000ac1b9c002b0003000ac0054004706450011c087c004702db0011c21d4004702fd0011c0dd4004708190011c0e6c00470bf50011c0f2c0047004b0011c224c004707990011c30640047079b0011c0eac00470be30011c1bf4004703b50011c098c004702650011c0edc004706890011c1e440047035f0011c008c0077003b0030c018400c704050031c104400c7040d0031c047c00c701490031c04b400c709030031c05640dc1006180308018e087a006382a98018e0a9e006382df8018e0292006380988018e0bc6006384798018e02a608c88030c047c00c3012f0030c2eec00c301590481400ee0002003b84da800ee0e42003b8392800ee0f4e003b839d800ee1462003b8203800ee0a92003b82ac800ee0ee6003b8273800ee0aba003b806b800ee0ac2003b85c0800ee1716003b85ba800ee0e86003b860a800ee0266003b80d0800ee1806003b858e800ee0076070e8011c0004004703930011c1bc400470bf10011c2fd4004703cd0011c0f3c004702c90011c0b6c004708930011c331c004702fd0011c1914004706e70011c1e64004706fd0011c1a24004707910011c0d7c0047069b0011c1a640047098b0011c3064004703b50011c1e6c004703cb0011c0e1c004703a10011c34fc00470b7b0011c1c7c0047071d0011c03b4004707210011c2fec00470c010011c1c94004705ef0011c1e9c004700230030c28c400c307730030c288400c309f50030c1d2400c301330030c2cc400c307330030c0e6400c30b430030c02740521004b80008012e0726004b80178012e0de2004b80098012e17e2004b81808012e1316004b800a8012e0c8a004b83738012e0496004b86768012e043e004b843a8012e1032004b85fa8012e079a004b81e78012e0592004b86638012e05b6004b817e8012e04a2004b800b8012e05da004b81928012e0682004b81978012e17c6004b81658012e0d6e004b835d8012e198a004b843e8012e18b6004b811f8012e0182004b844d8012e1116004b855d8012e06ae09368011c0004004705db0011c17bc0047071d0011c1c84004707250011c34fc004706f10011c2fc400470bf50011c0f2c004703cd0011c0f3c004702c90011c331c004702db0011c0bf4004706450011c1cec004706e70011c0e84004708930011c1e6400470be30011c1bf4004706890011c0e940047069b0011c1e440047035f0011c0d6c00470c8b0011c1944004702730011c21dc004707750011c0e6400470c2f0011c39c400470e410011c033400470edf0011c38cc004709e905104005600020015812880056049600158017800560de2001580098005617e2001581e680056079e0015816480056198e00158180800560726001584c58005619da001583738005619860015800a8008e198a0023811b8008e059a0023817e8008e05ca0023816c8008e05c60023843a8008e17c6002383cc8008e1832002380828008e014a00238356822ca002b0001000ac262c002b0cc3000ac00bc002b06f1000ac004c002b0bf1000ac005c002b03cd000ac0f3c002b02c9000ac331c002b0301000ac0e4c002b0ced000ac0b5c002b02fd000ac192c002b02cf000ac21d4002b0be3000ac0bc4002b02ef000ac2194002b079b000ac0134002b08a7000ac2f4c002b0353000ac24e41915001380008004e002e0013839d8004e079a001381e78004e0592001380178004e198e001381808004e0726001384c58004e19da001383788004e0dce001380018004e00c2001381c38004e0496001381288004e0046001380258004e00260015843a8005606f20015810f8005605e2001581728005605de001586618005600de001581b980056002a0063869f8018e16f60063838f8018e0e3a006380768018e0e42006385fd8018e1802006383928018e0bde006382df8018e0f4e006385098018e00420063803a8018e00c6006b80358020e189e0083852b8020e08da008382668020e16ea008385bb8020e17de008380978020e0eba008384f18020e0e26008385978020e004a008380ff8020e00ca0083856c8020e02760083802681d8a00eb0001003ac2dec00eb071d003ac1c8400eb0725003ac1e9c00eb0a13003ac16fc00eb05ef003ac34fc00eb071f003ac330c00eb073b003ac331c00eb077d003ac26fc00eb0071003ac313c00eb0a57003ac33fc00eb04f7003ac140c00eb0759003ac2e0400eb0b75003ac2ddc00eb0751003ac04bc00eb075d003ac278c00eb0b0d003ac2b2400eb0065003ac04ec00eb0763003ac013400eb0bd3003ac1ccc00eb0775003ac07fc00eb0099076f401960db6006580aa8243200430b7b0010c1c74004307210010c1c94004307a70010c1dcc00430c4f0010c01c40043006b02594005604a20015800a80086005204e6800ac092c002b00150010c008400cb00730032c04bc00cb054b0032c019409c900738204801ce00ca03f4802bc0f3400af05ff002bc049c00af012f002bc26ac1441002181f880086025e04bc800ac0004002b09c9000ac1c6c002b0cc3000ac33b4002b0393000ac21d4002b0379000ac0944002b024b000ac0e1c002b073b000ac331c002b03cf000ac0f34002b00150010c008400af09bf002bc10ac00af03db002bc0fc400af04b1002bc12f400af046b002bc130400af077b002bc1c6400af05bf002bc037c00af011f002bc015c00e70bef0039c1ddc00e707130039c317400e70cd30039c0e9400e700e70039c051c00e707510039c2d7400e70cc50039c013400e704cb0039c258c00e701fb0039c055400e7015b0039c2a5c00e701190039c132400e705b50039c2f4c00e708c50039c17a40971004d80008013617d2004d85788013605fa004d849c80136059e004d85f18013606aa08968010c000400430ced0010c0e1c0043024b0010c0944004303930010c21d4004303790010c005400430cc30010c331c004300210026c3314009b004d0039c2bc400e70be90039c24e400e702fd0039c0b3c00e70be30039c0d54112d) (ReplayFast.packedGroup 3 0x15812880056002a002381118008e129e002384a58008e06560023802d8008e1832002383cd8008e16de00238011800ee114e003b801d8012e1986004b840c8012e04da004b83cc82f8a00770001001dc252c00770bf1001dc0c04007707a1001dc08540077064b001dc211c007702fd001dc32dc007702d706624008e0002002381958008e0446002381808008e079a002381e78008e0592002383788008e1316002383738008e0d020023871a8008e17aa002384238008e1032002386628008e05a2002383568008e0f4208b2800ac0004002b0251000ac092c002b0387000ac00bc002b06f1000ac004c002b0bf1000ac005c002b073b000ac0f34002b03cf000ac0b24002b0cc7000ac0c04002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b8164800ee19da003b81c9800ee005e003b8663800ee0026003b85f8800ee0046003b800a800ee0446003b8172801ba004703010011c349400470f0d0011c0b9405f90015800080056005e00158378800560026001585f880056002e001581e680056079e0015816480056198e00158180800560726001584c58005619da00158373800560496) (ReplayFast.packedGroup 0 0x3b8000800ee079e003b8373800ee1316003b8378800ee079a))))
def a21 : List (Nat × Nat) := [(9,0x38a0f0066827c122031), (10,0x71419a0ae050827c122031), (16,0x3c01c00ae0560180082031), (17,0xee07203781a80cf066832018a0b0050024411c084), (29,0x38a0cd04f824411a031), (38,0x3fc1d80e406f03701b60d0067832815c0ac04f8238114087), (43,0x32e87141ac0d40308164098019), (50,0xc205e02e01600a003c010007402800b), (57,0x78030015c09802000c405a018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4670089c25f408d1010f80008043e04ee010f84c58043e1996010f81118043e0de2010f83738043e079e010f87298043e04ce010f81748043e117e010f843a8043e0436010f80828043e10e2010f84398043e17ce010f815b81cfa021b08090086c27d4021b03a70086c0c3c021b030b0086c1d24021b09ab0086c068c10f1010b810c8042e061a0cb48084c2d3c02130e41047b4041e176a0107808380426082a01098098815f2020f0bb50083c2eec020f012d020e4040606020101810f8040605ca0101866180406059e02fc807fc000401ff0be3007fc1bf401ff0897007fc1914127100f98313803e60c520910807bc0b2c01ef06af007bc1adc172900f5842f803d619ba00f58746803d60d6e00f5834c824ca01e307330078c3a340e9100eb838a803ae0e3600eb82e9803ae0bb200eb83bf803ae102a07788073c17b401cf05ef02164032e019604808071c07fc01c701490071c062c18cd00df85a68037e029200df856c8284a01bb0107006ec043c11ed00db86278036e0f4e00db87858036e15920a12806cc000401b30e7b006cc010c01b300d7006cc18840e8500cd848d81b9201370b41004dc026c0a4500cb827e8032e07ee00cb827b8032e1c7204328056c0004015b0b390056c1cb4015b01110056c185c015b06210056c2734015b09a70056c2cdc015b01ff0056c08240e2100a981cc802a6069200a9866e82e12014b0123054d4027602d6009d80908027616be009d82df80276021a009d85c180276031a0afe8044c0004011302770044c0ab41d3d0083824d8020e08fe008380568121200eb09b5003ac1c8400eb0725003ac1e9c00eb0a13003ac2e6400eb0557003ac07cc0abd006f8677801be04be08528035c175c00d705df02424018e09620063825b8018e015a04ca8030c018400c7042b0031c17d40991006182f9801860be204468025c12f4009705f302a8400ee185e003b8720823da005f01070017c042411f5001780008005e13e6001784bf8005e0316001782e08005e11b6001784878005e0c7a09fe800ac1e6c002b0c19000ac2dbc002b06ad04594004e0002001384c58004e19da001381e68004e079e001381648004e0de2001383738004e0726001380178004e0602001386638004e002e0013839d8004e0026001585f8800560046001581258005604a20015801d8005610ea0015800a8012e05b2004b816d8012e05c6004b816b8012e05ea004b85f18012e1986004b860c8012e0f36004b86628012e0d5a004b83238012e16de08b2800ac0004002b002f000ac0c04002b098b000ac33b4002b0393000ac00ec002b0875000ac0f3c002b06e7000ac1bc4002b03cd000ac0b24002b0cc7000ac004c002b0bf1000ac008c002b00150025c09440097024b0025c005c009702fd0025c192c00970cc30025c206400970cf70025c2fd4009702ad0025c090c0097089b0025c333c009702750025c0b2c009706af0025c1adc00970c5b0025c21f400970c4d0025c0304114d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x581e780016045e0005816180016056e0005815f8001605760005808c8001604ae000581278001604a6000581c38001619520005838f800160e360005808f800160282000580028007e023a001f80458007e02aa001f805e8007e0b92001f82e18007e08aa001f804b8007e003e0084805ec0004017b0985005ec1b5c017b03cf005ec08bc017b02c3005ec0adc017b02bf005ec0aec017b0119005ec313c017b024f005ec0e1c017b03cd005ec20a4017b08ed005ec02f401fb006d007ec03f4024306e10090c1274024304550090c0eb402430c730090c052c024302c70090c2f9c1a1d011f85fd8047e0852011f86428047e00da0828808ec0504023b0005008ec3994023b0b0301f34046e0832011b82c18046e08be011b82268046e0a42011b829d8046e0b16011b800f83a1a02330001008cc332c02330bf3008cc1fec02330d13008cc311402330119008dc0c2402370bad008dc218c023706bf008dc0c8c17c501198000804661996011985f9804661a2a0119869380466157e0119808b804660d0a01198403804660d1e0668808bc0004022f0ccb008bc0c1c022f0bf3008bc218c022f0bf7008bc33dc022f06f3008bc1ac4108d00718000801c61796007184df801c619ee007180388313a01430aed0050c054413750099805080266013204588087c2b2c021d011580a1804560272011585ff81ffa022703cd0089c33e402270c6d0089c39040227014b0089c287c02270ad10089c2b3c0227) (ReplayFast.packedGroup 2 0x3f0ca9000fc1c7c003f071b000fc1c5c003f03cf000fc0f34003f0051000fc034c003f011d000fc2b34003f0acf000fc112c003f0429000fc025c003f02c7000fc01b4003f0045000fc3024003f0209000fc07fc003f044f000fc1144003f0453000fc39bc003f0d4d066c400160bca000584c2800161046))))
def a22 : List (Nat × Nat) := [(2,0x12c07203301820af05602a014209104201c00c204d02080ec05a02a), (9,0x1c5066827c122031), (10,0x1e20ee076039c1c80e006f035c1a80d0067832018c0c5058026012c084), (11,0x1abc2fc12e04001fc0cc06402f013c07c030017809800c004), (15,0x71425a10007903c01c80c105f02f01700a804f0270130070030813409004101e00ec05a020), (23,0x97033c0a204f01f00c005e026), (29,0x35785801fc0c005f82000c2058028013c082020), (37,0x3f01900c0056012008003d), (48,0x1f80c0056027008003d), (49,0x7f030016c0ae056010007e02c), (53,0x1800b60540100072019), (55,0xe706303141520960488238114087), (56,0xe065f807202f815e0ac0470210082031), (58,0x3f01e00e006002040fe040), (65,0x7f030016c0ae054010007e028), (68,0x7f839019e0af056827c122084), (76,0x38017409e03f818008203f), (77,0x63607f03c016c0ae038010407e02f), (78,0x33c0fa07102c013c092030014808003a019), (80,0x1c00ce03f817c0a801f), (82,0xb001f40e206102c013c04001d), (84,0x4001fe0ee07383901ae0d406782b808203f), (86,0x38a0fe07e03c01c80e004081c00cc041), (101,0x2300f0070032015c0a804e02600e002e), (102,0x17008c02000e204f02481140700300178080032014), (108,0x197438a0fe07e03c01c0066030013c07c030), (109,0x6af0b003f01e00d404001c00c2054027812408a020), (110,0xb0033c10006f030816009e020), (111,0x3f81e0070030817c0a804f), (113,0x18007f03b018409e04101f00c005e020), (115,0x1c00ac04e018008203d), (117,0x6362e883b819e0be0578244082039), (120,0x76b08003b81c80de06a02f80fc078), (122,0x10007f83b81c80de06a033c18e0be), (123,0x10007c83d01ce0e0067832018e0c5), (124,0x5c0100071032813c08a030), (127,0x7d03b81d80e607203581940c806382e815c0ac), (128,0x1dc0e706f033c19a0c5048823811a084), (131,0x5801f00f00640260100070030817009e020), (132,0xd5e16007f02000c2058028013c08a020), (133,0x1c20c9050026412c091), (134,0xd6217807083641a809904001fc0d0054), (135,0x71419a0bb05782b4122041), (137,0x1ac0ba41c507f03f01f00ce0508278138098030817c0a804c), (138,0x1da813807d03081740ac054), (139,0x2000f107203341900be05802bc122084), (140,0x100078839018a0c105f02f01700b005782a0122084), (141,0x78038019c0cc05d02d813c09c04c01c00c0041), (142,0x4701e009e04c01c00c204d01d80b404001d), (143,0x5fa09603c01580a804e01c009a04101e00b405401c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1956 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1956 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1956 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1956 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1956 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1956 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1956 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1956 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1956 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1956 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1956 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1956 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1956 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1956 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1956 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1956 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1956 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1956 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1956 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1956 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1956 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1956 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1956 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1956 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1956 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1956 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1956 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1956 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1956 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1956 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1956 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1956 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1956 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1956 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1956 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1956 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1956 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1956 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1956 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1956 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1956 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1956 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1956 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1956 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1956 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1956 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1956 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1956 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1956 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1956 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1956 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1956 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1956 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1956 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1956 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1956 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1956 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1956 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1956 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1956 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1956 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1956 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1956 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1956 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1956 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1956 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1956 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1956 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1956 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1956 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1956 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1956 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1956 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1956 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1956 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1956 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1956 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1956 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1956 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1956 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1956 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1956 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1956 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1956 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1956 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1956 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1956 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1956 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1956 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1956 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1956 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1956 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1956 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1956 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1956 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1956 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1956 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1956 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1956 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1956 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1956 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1956 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1956 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1956 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1956 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1956 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1956 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1956 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1956 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1956 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1956 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1956 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1956 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1956 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1956 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1956 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1956 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1956 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1956 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1956 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1956 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1956 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1956 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1956 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1956 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1956 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1956 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1956 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1956 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1956 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1956 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1956 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1956 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 15, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1956 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8527) : outRef i%2≠0 → outRef i/2<1956 ∧ newAt (outRef i/2)=i := by
  by_cases he0_67 : i<4288
  · by_cases he0_33 : i<2112
    · by_cases he0_16 : i<1024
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
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
      · by_cases he16_24 : i<1536
        · by_cases he16_20 : i<1280
          · by_cases he16_18 : i<1152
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
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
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
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
        · by_cases he24_28 : i<1792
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
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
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
    · by_cases he33_50 : i<3200
      · by_cases he33_41 : i<2624
        · by_cases he33_37 : i<2368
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
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
          · by_cases he37_39 : i<2496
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
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
        · by_cases he41_45 : i<2880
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
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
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
              · by_cases he48_49 : i<3136
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
      · by_cases he50_58 : i<3712
        · by_cases he50_54 : i<3456
          · by_cases he50_52 : i<3328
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
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
        · by_cases he58_62 : i<3968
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
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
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
              · by_cases he65_66 : i<4224
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
  · by_cases he67_100 : i<6400
    · by_cases he67_83 : i<5312
      · by_cases he67_75 : i<4800
        · by_cases he67_71 : i<4544
          · by_cases he67_69 : i<4416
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
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_79 : i<5056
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
      · by_cases he83_91 : i<5824
        · by_cases he83_87 : i<5568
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
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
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
    · by_cases he100_117 : i<7488
      · by_cases he100_108 : i<6912
        · by_cases he100_104 : i<6656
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
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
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
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
        · by_cases he108_112 : i<7168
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
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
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
      · by_cases he117_125 : i<8000
        · by_cases he117_121 : i<7744
          · by_cases he117_119 : i<7616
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
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
          · by_cases he121_123 : i<7872
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
        · by_cases he125_129 : i<8256
          · by_cases he125_127 : i<8128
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
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8527 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8527 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8527 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8527 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8527 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8527 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8527 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8527 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8527 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8527 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8527 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8527 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8527 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8527 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8527 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8527 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8527 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8527 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8527 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8527 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8527 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8527 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8527 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8527 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8527 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8527 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8527 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8527 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8527 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<8527 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 36, newAt (1920+i.val)<8527 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1956) : newAt i<8527 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
