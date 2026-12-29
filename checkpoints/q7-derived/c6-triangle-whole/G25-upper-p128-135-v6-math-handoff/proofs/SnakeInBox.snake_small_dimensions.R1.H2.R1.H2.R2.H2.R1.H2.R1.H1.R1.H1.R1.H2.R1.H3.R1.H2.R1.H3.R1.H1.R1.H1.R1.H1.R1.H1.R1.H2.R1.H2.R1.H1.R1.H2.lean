import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3ef0ec0865618885ce15a41b0fd40decdc60dd8f3b3d0cf3f3bdce0d386417b25a85722f1493724d8abd16ec9048616170855c44b85be1560dbc9f40b109ee27b42c3855480805b87fc1fe016b19506000da844411501510a9044610fc43e0dac3680dcc0ca0d903630a5c253090023f else (if page < 2 then 0x985468061149151c00fe51a546703f5461876a1d387261af866218b85da15d30a0c293154ce24494cbe44493364dc0cc8445cbd341fa1d28722197862a17585709c43c90a003d32174856c7c737bc814203480c47e911e193c62a3bd863a3f48ed4190506e1900ee11884ee03ef4633 else 0x3c2d4e35384f1088361e687721cc867218e85e61612fdcbf53014bf656a0c01300cb052c255302c3cb0454d8b08585952f2c34995268d4db26754d82671613536866b19886615350665199152d197d4cf5338667199959319814d2534466354a61cb10e847056ae18c0e021a253d54ed)) else (if page < 5 then (if page < 4 then 0x505d6a4506141b5a9d72d50454195072233889e1ea87821a05c4e23287a619185f16674b952e64bc96f988be22587a21d7873a19e864217b858d648591920a484d21688921e787761d687361c386ce19d863e17a858913986e909742555b742590aa56e95b4429e2213fc954054fd53e else 0x488521b6fc5224487ddf067099c16341db66cc5c476bddcbe6c31b0b7075ae073f5b196c61c3372bda997241a3168c1bb7724d9ae723994e6521947653194a6519bec62f9be462f1be064d9a8e68d982f68b1a2560b582c60ad98b6621987653d93e608d820628189d6269899503940f) else (if page < 6 then 0x8341cea7399c7780c1c7271d1b8b6e1602681e5a8a55a956e5715aaf574206e8041a417feda407fe1ff665758d551fd4875219ffa5211d324f7d3f45101d67513943e742dd10744dd187a75f0c743df5f7449e997c0d29e4c092fc726de42725de447261e414c0d2fd6f491af46d921e else 0x4e29340498116945290b03fd4f533c54e293410c072c40a05269881b1e906720e142e5099c1877f61fd97f81fda7f85fe283adfbb837e119838a11a83460d284521167dc5f707df60cd8445f1382ce0b5840deac8202082820de7679c9e7d79d5e1d7895e1e789de2675c208b81e2073))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x13b84eb13a84e9139c4e1137c4d913604d613504d313404cf13244c313044bb12c04ab12a44a8129c49f127849c126c4991260497124c48e1210483120447e11f047b4fe9fe7516d76c5da97665d6d7575d1d7435cc17155c0d6ef5b916cd5ab167c59a165b592563558715ef55054e5 else 0x221888021f487521b8869218c85020d483320c08271c607111bdc6ed1b906e01b646ab153854d1528548151c5461514542150053e14f053b14e853914e053714d853414c853114c052e14b45291484520147c51e147451a143450b1410503140850114004fe13f04f813dc4f513d04f0) else (if page < 10 then 0x2e4cb922e44b8f2e38b892e00b7f2df4b7c2dd4b542d48b512d34b2f2ca8b272aa8aa92a8ca942a48a902a3ca7b29d0a672978a5c2940a4e292ca3d28d0a2f28b0a1223bc8e9239c8de235c8d623548d423388cc231c8c323088ba22ac8a2228489f2258895224c8922244890223c88e else 0x4129047411104040ed03a40e503840dd03340ad02a40a102740950224085019406101640550134048fad3eb0fab3e8cf8d3e28f883e1cf853e08f623d84f5f3d78f5a3aa0ea73a98e9e3a44e7d39ece7939d8e753954e543944e4f3934d7435b8d4e350cd372eb0ba42e8cba22e6cb97)) else (if page < 13 then (if page < 12 then 0x554154f553954955215475519521546d51854495105415503540550053094c153014b852d54b452cd4b152c14ac52993b44ecd3a94e5d38f4a3d28e4a3528449f527b49e927449c126c468919f467519c466519746591924645190463918d4619182460117f45b9055415104d413104b else 0x60b9827608981e6291828606d61a5d014fe3d456f3373547a51e54785b1081758bc7164cd4afd4ad4fd64acc98c496098b3bed1d226091d01e88dd14cfc79c3731253459516303c8d2e1e4c0e01e340df1e2c2ca0a4014e03d00c85cd97225c796965a4568e5a3568c55615575559551) else (if page < 14 then 0x72820428319bfa805201382b20016f0e0007ffe0af8276099604dcd379adcc77e59cd279a9f5b7339e677d69c607851c52784dc587835f006e9dbc47e69bbe7669f4a7665f447bc1bbc7bb9eea7659d9100058446109bb56ec99c766c198f663598a66158c263018af62a989f6271833 else 0x5ccdfbf4e8957e7d612b07bf91cd5da576289ca26d8992263898a260897e25e897625c896e25a896003870400ea17d5c5562403e1272114381a203430907b48095ba80c0cca00c2cde643ed3f37f394d082820f983e21248115dcb7729dc9805a0ff83f5d9b801200383de00283d20f2)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x54ec9c64df96b289a5bc03af1a2b23c1c03768979300ccafe81b0acd67c4c5404719d467fd83a07e1db94c795b03f262665c58bf84f3c9971a000ef3e51d7c32b4bbb72a197d003c7741dc07691da91c74168fb63acd3f64ab16a2562caae23d16d2583d5255cb004f532974f5d51731 else 0x72120d77e41fb27e49c0809ed6397295a586375ecf73d5d5e755d8ea67558db6389d55756576f6ad9fae7ec5a5f6955a5669a190e75d5dd96b19ac8812da0575fd79568260ce57b85060c5920d05712264f4db904274508709006e4d45ef14c14fe0418d9fc4a25e7a27288b2396501b) else (if page < 18 then 0x624c30f2e341d4123d3204c7430555344083274ca5326c33d082d244491524d0d681944d6935c0f343e210090fa57590fd43f83c5100041606e419307601d30c1030c067d11f7df18fb79c59006eb9cee6f6dd5b8211ab77f020e37e45bfc6071ac46461d8c649992782ddf437ce5f3b else 0x40f09d31054dee4f899e451419d1379092507a92da1d2d2f1240123c38207843cd87851d49c8679e1d5a63359846051425668d9a2677d9174f21cc363219a131841e709e5f4977cdfd261f997a622df5765ba0c47d4df5262057e0825d5d27dd4c273178ae0258472842350f11d0cafc)) else (if page < 21 then (if page < 20 then 0x52b94af5b5c59a00ac967361626e0749ddb61511df0c2901017fc06957c07245cea27115985fc57d55ff7ca55a1567019e7c5c3ee321c7c126847b97561ad87cdd6d057f4ade40156bf3edceb4416d3f7532d58c5498fb83ad558d59413f84ab91c94170e4254187387ddc9b657d1d7e else 0x5c90eab414119b7685ee97af51580ef86850730c6c3174c1806ec5ec2bd03191d68f0115707597504fda262051855c45f667bc52473352565675a136131b8f24e172937a16b189a8d841c95a121f5d6d8069931275e89734ec0a7958085505a815a019317c32ff96b808bcfee67a0e31) else (if page < 22 then 0x31405f807d47ca23f495a2b201c243751e0162cc65080091927241c01ce8189699c0271f2c9461891cb1552c6560ca455b2b682bd48ec73548187410f6d23a2c2866e6e9584b133467066dceaa2fe93f22c2c90b78411fe5d757264edc54912d9b06148c4cc1288856287083e415d059 else 0x5b3959983f1379154c10883ed3774a813787d8937b4dd4bea4919d8675ed13675d1920565032658798112bdc1686ea574124c1c0b50e9d3363d8c3c042a0a42fcd1532b71f2e77503f70ed005b77743b3435d062578d4314df159e2ef5a6e4dc536f4dc9d7774bddd26001df6509d6b5))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x3fe4998323df227e70c336e544b720e5e7f154482123d95232ed0ab07825da079ccd1e347cb1583b9e2381f9ea85dee0ed4cedf725c316b95c257c4448d70f6e45cf8307c7446ea973b06fc3c2115474c5894c661554bf20f81c0f195513248c066a8298c268068cdb6d28df050e5620 else 0x3100cce3335c811121131339578c56108da55483f9423d55904159342c04d0033f9e2a1cfdd356f511f27e0db1e5cae0b073d010483b16ae295df8d767d4287225e115facbec047c7347e3a0632ad9f184195cc20f613f180b9a072b6156846ca0fa0735a5a2b5851557edfbe30c826c) else (if page < 26 then 0x83a104f3d9d0484071674556e09661e19305fb1d285ef06887c2193261e57ba1a89d2982a20b8693a0925dcce2c6f694045145dab4fed5736015ca901c9fa95eac5077ebcc607870adf2c1d96282612d4408d58e251db741d4c75e6d7c4031e507c01d4079f184957f44a9119550933a else 0x2e993b65a3dcb95a511aa10514124230bce03d9de5451dddc451458c2f1d12e1d5c95e68209b033a983423dcce3339cce96978aa15c40cdc33a10ef3391f5c5019f862b914520799aea71357976b848015f219316cd15705ecc0705fd0c435f544a50134cff8171a4d6ca483f2878857)) else (if page < 29 then (if page < 28 then 0x1e985b93264cda8145fa50bc4df47eadd4b07189120cccaee0ca81cb23e49b215ad87d56b4979243c9ad0575bfe70c97f3428c65e2ac983b73ac1aa507dd761ce5ad67a089a06b7559b451941a502d40a2475b4666eda7f579057c0ab892348217bd7f7d7525c7d28a5c812b64dd9c2f else 0x791a0a21f085845257ad44d5a5b26349580785789436133d433d23256e10cc42d16d5899d6846971bd383c0cec5fc96d18489c0111dc68231e492424e809516103f3476493f06b80767791de20280c491ccc92b4ff048725fc736701d1ea259529d25f42f324801c32ef01fd1cad6bc) else (if page < 30 then 0x5fe833a0ced10e448512044ad1bb77f10426ad00362875fc568418b617ddbfd7404ceb5034d035a0572a5ca13b85ae96bb075456915a977864f10cd208942e7e09129327c5eb10b1bac5fb81b8794c06c58745b81e64488508d401392940c2ff150c32010c7447088b266591d41b5e22 else 0x2276089422450b01da691d433078d13477b0c6d37ccf265105a292fa46680e7d06b45f8c0d2054ce6588c3382d5c19a066d1a5)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5185ca80731c5a8b6146363444ff67158846a7dbb81a31b7864e11845f7d5a92b6ca7833dc8b3822cb14758118072a491e00edb8c25008b4455d17e0c5031a2b64ae256acc7379341de2644ae05690174215987b2b8502e51a15ae3bbd47f52011814609b4e17081ca45ac000267cf39 else (if page < 2 then 0x2c7c6742c7a2d87f0e2d81da21468b6078e45d83078b61eb48b622d88b62064328cd158b60f343ff9fac7770a3947c17e1283e2d863c58f28b611e4640211a143484019fe2d88b622d86ac22d846e22d88b605fd33622d83ca22d88b60a7a20ea2d824d182f747a2d86c4085429dc855 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b610a813e22d808262d88b622d8192e2d88b622d88b622d822c497a8b622d88b622d88b617008b622d854786715f022d88b61abe19ca2d88b622d88b61ab4577e2d822522d850f94628b6102d8b60be48b622d84434be9399145f)) else (if page < 5 then (if page < 4 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d825ce2d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d850fe2d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b61d6c8b622d88b622d8646e2d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b612da8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b612998b622d88b622d88b622d88b622d88b622d88b622d8) else (if page < 6 then 0x8b622d856122d88b622d88b622d88b622d88b622d88b61c8f8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b60c5a8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8560e2d88b622d88b611c78b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d807401c98b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8683a2d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d814aa2d88b622d88b622d88b622d88b622d88b622d88b61a078b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b614648b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b610568b622d88b622d88b622d8) else (if page < 10 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b60c548b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8)) else (if page < 13 then (if page < 12 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b611ce8b622d88b622d88b622d88b622d88b60e2415122d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8) else (if page < 14 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8) else (if page < 18 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8)) else (if page < 21 then (if page < 20 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8) else (if page < 22 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8) else (if page < 26 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8)) else (if page < 29 then (if page < 28 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8) else (if page < 30 then 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8 else 0x8b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d88b622d8)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x4101880bc05b880bc05a02997847e5e11d9784665e1118203f01880bf881b406202dda0310168037680c405a025c405a025006e202f01680af580ec05e02bd603b01680af881a4062029c405e029013e701b80bc04fb80bc04e007c20410108066100e80640238408202100fe1010807c0330404201f00ce1010807c03b0807c03a0118403e01d00cc7c23b1f08cc7c2230807c02e00f8e84663a1118403a01b006db01d807c037d807403600bb601f00e806fb00f8074037f00e806c01719088d701b807c02fb807c02e007ae03700c805f700f806402ff00c805c00fc40a2031008c1018808402344062011006e202f008803e780bc03e00fbc03e00f003de01f007802e780bc02200f9e01f008803ef00f804401f4409a011006e202d0088036680b403a00d9a01d00680166807402200db403a011006cd00e803401724052019004c900c804401348064022009,0xa770a490a1c0a0609f009da09c409960968093a090c08df08b208840856082807fb07cd07a007720745071706e906bb068d06600633061d060705f105c405ae0598056b053d051004e204b5048904730445041803ea03bd039103630335030702da02ac027f0252022401f601c9019b016e0140011200e400b70089005b002d0000) else (if page < 2 then (0x1a4092045004e902c812408b9c092047003e702b812408f8a055026811714092045002e28194092045c502a812408b34092045002d5026812408b4109dd0426f41097d042534108fd0423b4108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e004182081020808704102041018e08104062021c102080e40638208102080f70410204101fe0810407e021c102080fc063f80ec05e01f8203f01d80be761379d84be7611f9d8476761199d8446740ba01f00f0076032015006a740ba03d00f807803b01900aaec0f603b00ddd81ec07602b9b84666e1119b01d807c03801b80c804c0169b02d80ec03e01c00dc064026b703b80dc02f6e037013805fb80dc04e017b703b80fc06f0207102080c788104062011e2031014804788104062029e203101680478810406202de203101680a7880c405e011e204101880be080c405e011e203101780a7101780a40230406202f014f101880bc05b880bc05a011,0xb890b5b0b2d0aff0ad10aa20a730a440a1509e709b909a3098d09770961094b0935091f090908a5084107dd07ae077f0750072106f206c3069406650638060a05f405de05c805b2059c0586052204be048f0460044a043403d0036c033d030e02e002b102820254022601f801ca019c016e0140011200e400b60089005b002d0000) else (0xf206902480a7c81c40d2049f20690338127881a40ce029b0853ec2141b084eec212fb0847ec211db08466c2111fe05f027807ef816c09e01ffe06102f807f0817c09e01ffe06102f813f0817c0ae01fc205f02d807fe817409a01dfa05d02a8077e81740aa04dfa06102e80770817409a01dfa06102e8137081740aa01dfa06102e8157081740aa04dc205d02d8077c8164092019f206102c8067c81840b2049f205902a8067c81640aa049c205902a8067c81840b2055f205902b8127881840a2011e2051024804708144092011e206102881278814409a011c20510268047881840a204da204d02480478814409a049c205102681278814409e011c20510278047881840a204fa204f02480478814409e049c205102781268813c09a011e205102781369e12fa703380dc05e028013c09400ecf037813c01f9e06f02f813e9a11dba04d022803696121d605b027812f5813c09a04b,0xab00a820a540a2609f809e209cc09b609a0098a0974095e0948091a08ec08be089008620834080607d807aa077c074e072006f206c406960668063a060c05de05b005820554052604f804ca049c046e0440041203e403b60388035a032c02fe02d002a202740246021801ea01bc018e0178011400e500b600a00072005c002e0000))) else (if page < 5 then (if page < 4 then (0x8103c81c4083020790388186040fa071020c081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e20418103f81e40837f0bcdfc2c37f0a0dfc2777f08fc081fc0ee06fbe85e6fa141be8476fa1198103e81ec0bbec0d605b01dfd03d816c077f40f606b01dff03e81ec0d7790b8de42c3790a0de426f79097de423f7908ede423379088c081e40ee059f207703a8167c81dc0ae037f207703380dff81e40ee037b88586e2141b884eee2137b884bee212db884a6e211fb88476e2119b88447881b40a2031b784aff81bc09e02fde06b02780bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce04fe206f03580beda15ffa07103680b7e81c40da04dfa06d0358137881b40d604d,0x8a408750846081707e807b9078a075b072c06fd06e706d106bb06a5068f0660064a0634061e060805d905ab057d054f0521050b04f504df04c904b3049d04870471045b042c03fe03d003a20374035e03480332031c030602f002da02c402ae029802820254023e021001e201b401860158012a00fc00ce00b8008a005c002e0000) else (0xf705b829c06f6e0a704b80dfdc16e0a704bfb82e416e037b905b829c06f820b105682a6ec15a0ab045d782b415608be7054829c10fce0af054829f841820a1048f08304142099e10508264123c20c105082778414209d048e0828413a091c105082741334209d04c8247841820a104ff0828413e091c1050827c123820a104f82670414209f04edf827c12e08fbf050827c137ba09d04a82368413a095046ee8274136095db05d827c1377609f04d822f6c17609d04dec8284132089d904c82541134209904a822764132097044d0826412e0899904b8254113ae0b704f825edc13e097043eb82dc132097b704c825c10f6e09f04c825e8412208d044e7827c12208fcd056827411b5a09d04682173415a091046d6827412208dcd048823410b5a09104682167412208d042d6827411a08bad04882341173a091046822f24152099044d48264122089a904c822410b52091044821724152089043d48264112087a9048822410f32091044821e040e2061020c081e40c2041,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x8083f41c20ddfd070837413bfa0dd06d8277e41c20d904cfc83841b20c9e106c8354133c20d906b8267841a20cf048e8833c192091e1068833c193fe0ef06f833fb81bc0d0067832818c08ede068033c1940c6047013bb81bc0d0067831811c04eef067823c09fde0cf063823fbc1a20cf027f7837c1a20cfef068833c18fba0cd0628237b41ba0cd062e8833418a08ddd068833418bba0cd0658317641920c5044e7832418e087e5062821408bca0d506281175419a0c5022f2835419a0c5d5064831408b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810106082840830106082f41430106082fc083820bf0508107fc17e0af04fff82fc16e09fff05f82ec13ffe0c105f827ffc1820bf057ff830417e0b7c105f82dc13ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16f7c0bc05d82c815409a01d7d82ec15603bbb055826c077f60bb059826fec1760b3055dd82cc15609bfb05f82ec1577e0bb055826efc1760b3055fd82f417603bbd05d826c077ec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc16409601b7b82dc12e037,0xd4c0d1c0ced0cbe0c8f0c600c310c020bd30ba40b750b460af00a9a0a440a1509e609b709880959092a08fb08cc089d086e083f081007e107b207830754072506ce0678062105f105c1059105620533050404d504a604770448041903ea03bb038c035d030702d802a9027a024b021c01ed01be018f0160013100db0085002f0000) else (0x2fc07f7a03db901cd980cec40635e02fad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e5402b220118d006c5802e240130e0078083e41c20c18083f41c20c18083f41f20c18083fc1c20c18083fc1f20c18083fc1fa0c18083fc1fa0e1ff07d83dc17f0107f83bc1bf0107f83dc1df0107f83ec1bf0107f83ec1dffa0f50768377f41f60ed06efe83ec1ea0ed8083f41f60edff07d836c177fa0fb06d82effc1fa0fb05dff83f41f60dbff07e83ec1d7ee0e706b82dfe41ee0e706bff83e41ee0d7ff07c83dc1cffe0ef06782bffc1de0e7067ff83bc1d60cfff07883bc19ffa0ed06682b7b41ca0cd056fe83b41ca0adf1076833415bd20e506482a7e41d20e5054f4839c1920a9f9074839c153e20e907382a6020e106c8286020e106f8347fc1c20df067f0837c1ae0cf,0x992097d09680953093e0929091408ff08ea08d508c008ab08960881086c08570842082d0818080307ee07d907c4079407640734070406d406a406740645061505e505b505850556052704f804c80499046a043b040c03dd03ae037f0350032102f202c3029402650236020701d801a9017a014b011c00ed00be008e005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x15c0ac04800b8058010fc05402400f80280087c02a01200780140042a012007301400438015009003000a00215c0a804800b8050010ac05402400580280087c02400f00230087802400e002300867024009c0230086402400900230086002400800230085602400580230085402400500230087c027812007800f00433013c09002600780218009e048010003c010a804f024005001e00878027012007000e00430013809002000700215c09c04800b8038010ac04e024005801c00854027012002800e0043f013009003e0060021f009804801e0030010f004c02400e001800870026012006000c0043301300900260060021900980480120030010c004c024008001800854026012002800c00427013009000e0060021f009003c004c021e0090038004c0219c090027004c02180090020004c02158090016004c02150090014004c0219e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd2069e7033f28197840c3be05fdd02eed816f640b3ae057d502ae881473409b92049,0xc790c300be70b9e0b620b190ad00a870a4b0a0f09d30997095b091f08e3089a0851080807bf0776072d06e4069b0652060905c00577052e04e5049c0453040a03c103850349030d02d102950259021001fa01e401ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x3c015809803800b0031800ac04c0100058018ae056026005c02c00c7802a013007001400630015009802000a00315c0a804c00b8050018ce04c0138046018f004f02600e001e00c7c027013007800e0063c013809803800700319c09c04c0138038018ae04e026005c01c00c7c03800f0060009f803380e004e009f802d80e0036009f802b80e002e009f802b00e002c009e002b008002c009f802a00e0028009e7026009c018009ff03e012007e03c0043f01f009003e01e0021f009003c01cc021fc0f004801f80e0010fc07802400f80700087c03c01200780380043c01200730380043f81c009003f0180021f00e004801e00c0010f007002400e00600087f033812007e0270043f019c09003e0138021f00ce04801e009c010ce04801cc09c010f006702400e004e0087003381200600270043f819809003f0130021f00cc04801e0098010f006602400e004c0087003301200600260043381980900270130021f80c804801f0090010f806402400f004800867032012004e0240043f018009003e0100021f00c004801e0080010c004801cc080010f006002400e004000870030012006002000432018009002401000219c0ba0480138074010c805d024009003a0087e02b812007c0170043e015c09003c00b80215c09003980b8021e00ae04801c005c010e005702400c002e0086602b812004c01700430015c09002000b8021f80ac04801f0058010f805602400f002c0087802b012007001600438015809003000b0021800ac0480100058010,0x118a114110f810af1066101d0fd40f980f4f0f060ebd0e740e2b0def0db30d770d3b0cff0cc30c870c4b0c020bb90b7d0b340aeb0aa20a660a1d09d4098b094208f908b00874082b07e207990750070706be0675062c05e3059a0551050804cc0483043a03f103a8035f031602cd0291024801ff01b6016d012400db009200490000)) else (if page < 10 then (0x7f033813c07e027007bf019c09e03e013803df00ce04f01e009c01ef006702780e004e00f70033813c060027007be019809e03c013003df00c804f01e009001ef006402780e004800f67032013c04e024007b3019009e026012003de00c004f01c008001ef805702780f002e00f7802b813c070017007b8015c09e03000b803d800ae04f010005c01ef005402780e002800f6002a013c040014007ab815009e01700a003dfc0f804e01f80f001cfc07c02700f807800e7c03c01380780380073f819c09c03f0138039f00ce04e01e009c01cf006702700e004e00e70033813806002700733019009c0260120039e00c004e01c008001cce05d027009c03a00e7802d813807001b00733816c09c02700d8039e00ae04e01c005c01cce057027009c02e00e6002b813804001700730015809c02000b0039e00a804e01c005001cc0054027008002800e5702a013802e01400733813c09c0270078039fc0f804c01f80f0018fe07802600fc07000c7c03c01300780380063c01c00980380180031f00ce04c01e009c018ce04c01cc09c018f006702600e004e00c7003381300600270063c019809803801300319c0cc04c0138098018f006402600e004800c67032013004e0240063301900980260120031e00c004c01c0080018ce05d026009c03a00c7c02d813007801b0063c016c09803800d80319c0b604c013806c018fc05702600f802e00c7c02b81300780170063c015c09803800b8031c00ae04c018005c018ce057026009c02e00c6602b813004c01700632015c09802400b8031800ae04c010005c018,0x123311ea11a11158110f10c6107d10340feb0fa20f590f100ec70e7e0e350dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x7802b80e60700177f038015c07e03000bbe01c00ae03c018005de00e005701c00c002efe06702b80fc04e0177e033815c07c02700bbe019c0ae03c013805d9c0ae039813805de00ce05701c009c02ee006702b80c004e01770033015c06002600bb381980ae027013005df80c805701f009002ef806402b80f004801778032015c07002400bb381900ae027012005d980c8057013009002efc06002b80f80400177c030015c07802000bbc01800ae038010005dc00c0057018008002ecc06002b809804001764030015c04802000bbf01e00ac03e01c0059f00f005601e00e002cf005601cc0e002cf007002b00e006001678032015807002400b3301900ac0260120059f80c005601f008002cf806002b00f004001678030015807002000b3301800ac0260100059f80ae05601f005c02cf805702b00f002e0167802b815807001700b38015c0ac03000b8059800ae056010005c02cfc07802a00f80700147c03c015007803800a3c015007303800a3c01c00a80380180051e00cc05401c0098028fc06002a00f80400147c030015007802000a3c01800a80380100051980c00540130080028c806002a00900400147e02b815007c01700a3e015c0a803c00b8051c00ae054018005c028cc05702a009802e0146002b815004001700a3e01c0078030008fc019c070027008fc016c07001b008fc015c070017008fc0158070016008ff81f009e03f01e003dfc0f004f01f80e001efc07802780f807000f7c03c013c078038007be01c009e03c018003de00e004f01c00c001e,0x11cb118f114610fd10b4106b10220fd90f9d0f540f0b0ec20e790e300de70d9e0d550d0c0cc30c7a0c310be80b9f0b560b0d0ac40a880a3f09f609ad0964091b08d20889084007f707ae0765071c06d3068a064e060505bc0573052a04e10498044f040603bd0374032b02e202a6026a022e01f201b6016d012400db009200490000))) else (if page < 13 then (if page < 12 then (0x1f80f006701f00e004ef807803380f00700277803380e60700277e038019c07c030013be01c00ce03c018009dc00ce039818009de00e006701c00c004efe07c03300fc0780267f03c019807e0380133e01e00cc03c01c0099f00e006601e00c004cf007003300e00600267f033819807e0270133e019c0cc03c0138099e00ce06601c009c04ce006703300c004e0267f03c019007e0380123f01e00c803e01c0091f00f006401e00e0048f007003200e00600247f033819007e0270123f019c0c803e0138091f00ce06401e009c048f006703200e004e0247003381900600270123f81980c803f0130091e00cc06401c0098048fc07803000f80700207c03c01800780380103c01c00c00380180081e00cc06001c0098040f006403000e00480207f03c017407e03800ebf01e00ba03e01c0075f00f005d01e00e003af007002e80e006001d7c033817407802700ebc019c0ba0380138075c00ce05d018009c03ace06602e809c04c01d78032017407002400eb301900ba0260120075fc0f805b01f80f0036fe07802d80fc07001b7c03c016c07803800dbc016c07303800dbf81c00b603f018006df00e005b01e00c0036f007002d80e006001b7f033816c07e02700dbf019c0b603e013806df00ce05b01e009c036f006702d80e004e01b70033816c06002700db381980b6027013006de00c805b01c0090036ce06402d809c04801b66032016c04c02400db381740b602700e806dfc0f805701f80f002efc07c02b80f80780177f03c015c07e03800bbf01e00ae03e01c005df00f005701e00e002e,0x121911d01187114b110210b9107d10340feb0fa20f590f100ec70e7e0e350dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x25411a085c50448216541120858d04482162c10f1608587042f903a8157e81e40ebec0d604bde06b015ef03681af2811404bd40ca045da065022e9032811758196b811c02fdc0be057b6013fa04101ec101e8077e80f4077e80ec05b0407a03bf203900cf902080e6080e403304072029f203901bf203700cc101c80dfa8057a8097a80f7d00afa025f4073e80cfb01b80ce90128016b011d500e8057a015002d500c80572015002f40320159601b005f80340177007801e2809400b50068017f01f007c03c01cff81f80f003f01f00e1fc0f807801f80f0070fe07c03800fc0780307c03800f00730307f03c01c007e0380183f01e00e003e01c00c1f00f007001e00e0060fe07e03380fc07c0277f03e019c07e03c013bf01f00ce03e01e009dfc0f006701f80e004e,0x94e092c090a08e808c608b1089c0887086608450824080307e207c107a0077f075e074a0729070806f406d306b2069106710650062f060e05ed05cc05ab058b056a05560542052e051b050804f504e204c204a2048f046e044f042e040f03f003cf03b1039203710352031602cd0284023b01ff01b6016d012400db009200490000)) else (if page < 14 then (0x1ba0db04dee836c197be0dd06def835c12fbe0d7063ec835c18fbe0d906bfa835418bba0d504aee835418bb20d5062ed835f6c1abae0d5e406a03301900c50427e82f413bfa0bd056de82b413bfa0c105ee082f413b820bd056fe82f41777a0bb04ede82ec15b820bd05dfc82e4133f20b9054dc82a4133820b9054dc82dc133720b7054e082e416fe80bc05c02c8148094f504afa82f6f412b7a0a5f505cdc8296f4173ea0b3b304ade82ceec16e0b3e50568297941520a5ad05482975412a0859d04a8217541320959d04c82572c15608bab04d822f2c11a08bab046822e6c11a08b8f046822f1c12e087a704b821e9c11e08797047821e9c11208797044821f1411a085,0x825080307e107bf079d077b07590737071506f306d106af069a068506700627060505e305c1059f057d055b0539051704f504d304b1048f046d044b0429040703e5039c03870372035d03480333031e030902f402df02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x75707901cb8a0ce06071409c040e2830009dc405d710075c405b71006ddac1fc07eed60fc03e73e38bf14376eb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd54043021000c004dc06082741340998e011407802000e806800b4004001c408203e01e00e00400118003841820be05e02c0133cc0d6064031c10d0006102f01600a003e010007c03400e9d01e807c03c01d80a8035820be05e02e0102031e2839419bc50728326800c0040010407803801780823c04f01f008003e01a00b71419a0c9f406082ec16e0a404a5e01f00ec04001f00e805802800cb002000c205e02e01400410006102e01600a003c010007402800c9701b807c03001780a804d7004001c40d806802800c3841820be05e02e0160040e106f03701b00d0060f1409a049f50728357f41ea0e5f907a8397f41f20f5ed075832fdc1ce0a7ef073829fa41ce0a7e9073831fdc1d20e7ef074839f9418a0a5f50728317b41ca0c5f50768397a41ca0c5f50748397b41d20e5,0xbdf0bba0b970b740b510b3b0b250b0f0af90ad40aaf0a970a7f0a670a4f0a370a1f0a0709ef09d709bf09a7098f0977093808fc08a5083407dd07a1072406cd06840661063e05da05830560051704a8045103d4037d032602d0028702640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0xe2819409b3a05d00f8076039015006b8804101ff4037681a80cc064e046b1e4066032018a0959701b807c03701800bc054029ea06d032c15a091046f141f00cc06402600f00188003e01c20dc06a03401900a004c7683941700b0054829b3013809004682281095500140060024e01e8077f81c00df06d035819d1c030815407601f00eee02f014009d04d0232800c0038810407c03c01c0082aa0214014006c9058028012208e0465e02c015a0aa05202334018a0b0050024410b780a004e826811808003081600a00380100064011e40ea07202dc1520a7be02000fa0740360170079d58e06071037819009fd58e0617007202000e206e028012406002ddd86afe8210107903040fc0720386ec361817c09e01f80030417c0bc05c02440817803e81e40e204900cff03c81c80e206e03401900bc05402800f8076030011004af207401e00e006402900e8016d807003681a80c804c01673831c1700b00548293801a00c00580278138091047023004140060020008203c01b808003ff80e006e83681a809cea06d033019608ae406a033019004401200500180097903a00f007003201200527607401e00e006402400a4640e803c01c00c80480148e81d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0c002065e31a82e8075c08dda0e00306b0343833809d6a0afe09c00e5a82bf8260031d00e2a0ea07301a80cdb68d620d402a6b03438330099d58e820f00385540450210014004d1065d0640123b483f01f007c03c76b07c01e3b41cfc1e4072,0x121411f1119a11771138112010e4108010370fe00f6f0f260edd0eab0e8a0e410df70dae0d4a0d180ccf0c860c3d0b990b500af90aad0a200a0809af0970091908cf081207ae0757070e0691062d05e405a8053904e2048b043403dd03ab03790347031502e302b1027f024d021b01e9019d016b0139010700c80096005700320000) else (0xfa06f03701b60ca04d4001fe0fa07b03b81bdfa0fa07a03b01b80bc8003fc1f40f607702fa000fd07d03d01b80bce006c83581a80c804c5280b404e026012c0157804001e40ec06802c7e03741b40d406602737817c09f04d025811da00b00488238118088f107703b01d00d00587f03801be0da06b027a000e106f03701b00a08003841b80d80680283401600a00488238111a00b0050024411c08cb0050024411c08c0446802c01400910460223841bc0dc06c03401410007083781b00d005064026012008904302138014209e04e02601210007f83d81dc0de05f4001fe0fa07b037817dbc0be050027c12c08ebe050027c1340960476f028013e09a04b023b7817c0a004f826811d700b00548298148088e805c02c01520a60527c03c01d20e606402a3801a20ce0660320121e00e00688330190090fc07803b41d40e40667602f01600ad0520233b01780b005682a8149980ac04e0234114084ec06082b415208c8003f41f40ec06e7141e00e006a82400a3c506a82b812002e00847007601f00e80640197804001e40e206702c00de3c03e01b808003e01a008801f8a0b701be082f81700b004f8274081b00b8050026412c094e806ed03881bc0c802fb604800d80210006082f816009d04cd54017807c01e0048003f81e80e206e03601a00bc05001f710167c505d80efab1c0c0e206d033011405bd58e0617004001c40d805002280c005fea0dc0500274119c00cc06402e80c003a8003f41e80f106e02b6740ba03d00f807602a00d66032017409801d00638a0cc06402b815002e0147141980c806002b808002e,0x1264121b11d11188113e10f410ab106110170fce0f850f3c0ef30eaa0e600e160dcd0d840d3b0cf20ca90c5f0c160bcd0b830b390af00aa70a5e0a1509cc0983093a08f108a8085f081607cd07840748070b06c10677062d05d60572054f04f904b00464043503eb03ac032f031902f6029d021d01e10198014e00f700ae00570000)) else (if page < 18 then (0x67832414c096047022010f1c03e818404001d00a0032bc07e02f81680ac04e00f4600b003800c805802800890018008002100f00600217c04001f40f407402e00f2f807d03d01d00d805c01e4700b803c00e806802800cb701f80e006f035019809d2e03700f806002f013003ac008003081780b005001058010006102f01700b0020b002000c205c02c01400412c03600f005a02a01200325006801c00c00520240045e00f207603a01a00b0038bc02000f207403401600717804001e40ec07403400e29806c02e014009a0440064400a00200088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d7003881b80d806802800c2e008003881b80d80680285c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e880140060020008803801110018008002200e00600223005801c008003201400446007002000c80580280088e00f004001d00d00500191c02e00f004001d00a003220050018008002200c0045702a012007102080c6000fd07d03d01d80bbe105c026412c0940444001fa0f406e033415b700a004e826412c088f406e03601aa0c404a7f02fc1740b6057027bd81bc0d806b831812d0007083781b80d00504001c20de06e03601a1c00c005082701300908083f01f00f00700302020fe07e03e01e00e08003f41e80ec06e02f3801800a104f0270131880a404a0230110085f006002c415c0a80487402e01600a90520223d01d80e80728310149b00d00648318188088e8068032418c0c40444001f20f607a03a01b10007c83d81e80e805c7c83d81e80e806c02e2000f907b03a01b00b8,0x146b141513be1367131012b91262120b11b4115d110610af105810010faa0f530efc0ea50e4e0df70da00d490cf20c9b0c440bed0b960b3f0ae80a910a3a09e3098c093508de0887083007d90782072b06e20698064f060505bc0573052a04e10497044d040403ba0370032602dd0294024b020201b90170012700dd0093004a0000) else (0x1ac019c0ae02700bb8a13a03d00f807803b01b806a5c07f03580f806002f015003ad810007f03d01d80dc03e01c00dc06402680030417c0b005001038417809d04d0250119c406081078419e0b004c824411c08c97013c07c03001780a804df40f2061024811403a0198c016006e02000f80640117c04001f40d805b02680ee3804d01e008003a01a00a5f010007d03a01c40d603b8f013c08203700f80680337804001e40ec07402480e2f207603701a00ce0460135e40e805c02c0154088014be81e80dc06c03581280557d03a01700b005502200523805c01d808003e01d00a7d03841b60cf066826a000f107703a01a00adf907083781b80d00507402e01600a9052021ef015e0ad0548230117c406a03301900c50427f03f01f00e00408106ec1600ad0520244117a00b0050026c12208bec05e02b41520910467382e01600a905202230417c0a904e8244081d80cd06082b415209db705802a4148099043dd828013a094048822e800bb04001040760208c016008201d00c80225406a01d00b005600a8003f41f40ec05cf8839c16e0ad054fe83e41d00d8060db02781300970437502e815c0ab0457302d815c0a70437f03f01f60ea05d5d027813809b0457f03f01f60ea06d7f03ec1d40da05d7e03ec1d40da05d6b02d813c0970436a02701300950427e03e01ea0e406a71019e04f8003fc1fa0f406e02ee000fe07a037017808203e01e00e00600208003c81d80e806102f01600a0038010580100071030817809a02000ed8010006102f013c09202000cc60092038010006402c014b801c40d0061027810405f7004001c40d806802780c23006102b80dc04001900a5f010007d03a016c07601d,0x1365132612c2125e11d4118a1141111e10c81071101c0fc50f6e0f170ec00e690e120dbb0d640d0d0cb60c5f0c160bcc0b830b3a0af10aa70a5e0a1509cc0983093a08f108a8085f081607cc0782073806fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03cc038202f8027b021701b3015c010500ae00570000))) else (if page < 21 then (if page < 20 then (0x1ac0cba1c50260123570714098048ed46af03e81c40da066aa8110027813406002000c8047a001c80b405602a004801400600258010007d03081540a002000cf40376808f9f1bb6300380100064026008ec05d82c015a0aa054dd82b414009f04e8216fc08003f81b80d605e01d80de3806102680f004001d00a00332e03c41dc0be056823807402eb002000fa06102c0134040011aa802f008803c009abc1c006002d01580a9c08d5e013e046af039f6a381c780bc04f01f008003e016008d8010007f030815c092020008eb102d01580a9ac40fe06102f8153e41ec0e806a8324171c08d5e07f02f815009fc08d5e06102f815009f1002780c00400110060023fc1fa0f906c02de3c06102d80f807602000f803ac008003e81840aa05002480823c06102d80f807602000f805b811abc0f205a02c80663c05e01f00ec04001f00e805bf41c20de06c0340141c20cf05f027c12c091fd07c83d81c20d805c6ae0e2819758835c0b4054d6216006a02000c2054027813404001dc6c0b605700d805dc501c8064ba60ac0165d305400a2fd82b805d8dc180040cbe0c8024689067013b4483300997e015802cbf00a80146ae067013b6d83680b5970180040cb80ba01d63405b00db1a02b805d7e81580a801600a343833819804e0266002000b004101e00dc03e01900a7f83f41f20dc05dc780c205701f00dc04001f00d70235781680ac054fc07803a81c80bc05802b41540a4,0x1099105a10280fdc0f760f030e9f0e7a0e620e180dcf0d860d220cbe0c580bf40bb50b690b440b1f0b070aa30a3f0a0d09ce0985093908ed0896085a07f60792072e06e2067e063505ec05a3057e054c04cc048d04680443041e03f903d403af038a03650340031b02f602d102ac02870262023d01fe01bf014f011300af00700000) else (0x39f83f01e007c03874107802a00e0028e820f005701c005dc00d505b018006dd00c105682a414de40ba05b02cf880e106082c2e816c0b301947c19c08003f81c80dc06402f01500a004f02680f80440120075f80fe07d03c81c80dc06603201780a803e011004aaa044010805002781140600200088022000fa07a03a01840b805802800f00410007903a01a00c205e02c0140070020ba04001e808203b01b80c00540208801c40c2030010004401c008b002000fe06102c012403e0118003e81d00b603e01d80a803b0007d03081780a001d00c8032000fa07402d80ec04001d00a5c01000710370140092041014c001840b004d01e00740280118e01840b603b01000740290007083781b00cd0628282f808003e81e40d603b016de010007d03c815c06e019fc05d024008203d0087383781a00cf065023809d4003e81c408203e01c0080023b80c104e8264119fc0fc04802040e20410084001c20c105f02e016009df005b02600e004101ceb1030817c0a804fe203f41e40e605802b4119e80bc05c02c815a099042f101f2091e201d00c205501e009003e019d620f00384b80e206b01f00ec06002f0136b103501980c9d5cd63ac4047ac4027c407903b01cc0b0056823388136033815c07002f00b75638181f40e206d0335001c00c004001900b005002200e0045f010007d036015409a03cf907382dc1600a905271026c06702b80f804c019d600cc06002b00fa06d02065e0e2030013804000e70234383380fe05f02a57e04800435883800c1abc1c007f02f815009f7004001fc0e206c02780c0023f20e706402c01520a404c0240109c08d5e07f02f815003fd58e0607f03881bc0c95500320110050027a01bb40fa06d03300b76c19a0bb04e82501198d8ba20ec05d80b8058028,0x146a142b13ec13ad13711335130612d612a711db113610b610390fbc0f4c0ee80e840e210dbe0d5b0cf70c940c3d0be60b8f0b380aef0a990a3509f909a3094c090308c4086d081707f40790076b070706d506bd06a5068d063605df0593051704c00477042003c7037b032f030a02e50299023501c50179012d00ee00a200590000)) else (if page < 22 then (0x8003f81e80c2057028012407c0370104001f40f4074030816009a03c0100046f011805b82000f205801b80800320088003c81d80e806801f00dc06402600b4740ec03701900c405e02000f80680337808c02dc100079034016006e02000cf02357955038812f03080bc03e01da003701800bc03e01900a0044011da8d5e17004001f40e204f02480c2000fe07d03a01b80d805e01d80def016009e04901f00dc03e019008c001f40e806102f016c0a003b0107102f011804001e40c202000c8023000e804101f00c806002400e8066000fa07a03a01b007c03b015006af016007c02000f806402c00e0044001840ae05001b807c032014aa811802c00dc0400190050023c81a80cf05f028013e09a0476401600a004a01200500180093605b0104076037013005ac008003081700ae01f00cca00e204901b80bc052011e203c819e0c1056827c13be00ce03801a80cc0640276340e203f017007101880463805c01d808003e01d0064700fa04d01000740280118f82000fa05b01d808003b1c02680ec04001d00c802ef007903a01c40c204901c4600b0037010007c032014bc02000fa07902c015c06f1802c015c06e02000c80523c05e02080dc03e0190075e00fa0790388160092038be02000fa06c02a8077c019c0c80308144023c20cd06082b413a094f405e02c8152099042dd00e203c813a01e0087003381900710288046ec1600ad05202741177e8b4e0f005401c0051c08d5e06102f815003ffe0fd06082dc160040be02000fa07a02a80763005801b807c03a0198003fc1f20e505b82a6f007f03e81e4092037e7e0fe07e01f80f9cfc1fc0f003f01c3a083c018007002074107802400e0010ba409c0480070021c4079027c13a091cbc0c0048010002174813c09000f0042e902601200180085d204f026003c018ba409e04e007803974813809800e0062aa83f015c07c01755507f02b80fc02e,0x15d0155314d6145813db135d12df126c11fd118a111a10ab103b0fca0f5a0eea0e7b0e180db20d4f0ced0c960c3f0be80b910b3b0ae20a8b0a3409dd0986092f08d80881082a07d3077c073206e906a00657060b05c20579052d04e10498044e040403ba0370033102f202b30274023501f801b9017a013b00fc00bd007e003f0000) else (0x6b032e87140cbac0cba1c5038814409fab838a0e58003fc1ec0ee05b02b808203ffe079038812406e02000c8050023ac0cba1c5002e5f0e283975416c0ae02080ffe817c0bb0550268075be0b6057010407ffe0fd07a03701820bbc6c5f905b02b808203fba05b02b808203fc6c0b6057010407e01fbc02000fa07903401600719a0cb06282f01600ad05268832418a0b805802a41498d015c0ac02080c72418a0b805802a414c0a4e805c02c015a0a90446b032e87140c2051027c700b802000e8068019ac0cba1c502ac001fa0ec07203301900c505e021280080030810407c03801800763005801c0080032014003fa02f016e0b205682a4129dac2000fa07602ec0f20758c01e40aa037010007c033f00e006c83201310007c83a01b00c105802b81520a0020ff83f41820be05c02c0141d00c10548290122088b882000f206802c010407c0300106ae0e2801758197438a0d5d6205f02a013c03f3a05d01bc0d603e01e00ec065ac42c0080030815009e049022808003b0007c83d81ce0e106482e38a10007c83c01aa0b805458029c0ce04001b80c205e027812408a0200076702000dc06102f013c092045018008002200edd855408f01780a803e01b808003e00e00276030415a0aa054f403041700ad05481b80a003e01800bc0400110075c0100071032814008a030d5e17007f02000e206c028011406002fce06402400e2061028f7034019e0ca063030411c041c680b6057010407fbb00c205f02a013f811abc2c008003081600a0045010007f641ae0be050027c11dfc0b6057027808203fc6c0b605701fc08203ffe05d02b813c04101ff403981700b605802b81520a480030417c0b805682a41410007c83d01e00d806403141700a88003e41e00e4066032018a0b805402134419a0c506082b4153cfc1fc0fc07903c0102041eac70307303900cc064,0x1553152114d514b0144c13dd13ab1386134a130112c5127c123011f411a8115110fb10a5106610100fc70f7b0f310eff0e8e0e2a0dd30d7d0d240ccd0c910c130bbd0b740b030ade0aac0a6d0a090989093208db084307ac071f06e3063f05e80568051f04bc047d043e03be0375032c02e00297023401dd016c00ee00a5004c0000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x65e06082fc16e03a01b00bb8185e01f80f807801c8092019d6065d0e2858010006102f016009e0208003e41ca0d706282e3fc1f80fa07c03d81c00de067830017d4003c818408203e01e00c0041b00c105b827c132094ba010006082f81700ad00e0042e8037018208c00e0063f41e40ed07302b6e802400217481820a100f0070031740130018aaa0fe06601f809974013c01eba009c00e4001e40f107703901a00cd05802a7c81e20ed05c02b41520a6f2076839819a0adba05a70115d22d4808ae9169c13c02200f7f83c81e20ef0724001f20f607903a81b00a9ff07903bc1c80cff2077839019e0afbb04f826c10c084f207503981c9c507e033019009c02080f7fc1fa0f40708370177ac019c0ae03f81c40dffc0ce05701c40de064fe07c033815c07e03c01c40dfd00c805c02c015a0a904c0240109c5066032015c0a80388104063c507f035415c071037ec030414009904b0252000c105d82e01600a004fe8706701fc0fa05e022810407603801800bc0410007d03c815c06e02000c8053d01820b805902b4152094d62073bc03e01c008003e01900b005001c008bc05c01f00ec04001f00e805001d8d816c0ae04800d803e00f8003081780b805001e008003a01a00a6ec0e281680ad4006001e40c204101f00f00410006102f012407001900a0047811abc0be054027807e3c06102780f804001f00d003b3418a0c104e82681337e81580a803880c40238d015c0a802080c6000fa07a03c81d80d806801e00e35707140a204f008eae0e28356800c002080f8078037018008358197438a0cc0645d204c02400c2041010f283241600a9048cd816c07601f00ec0700370134001f20d806483041600ae0548280083ab838a055,0x13c7136e13081288123e11c1115d111410ae1062102610010fb50f900f510f2c0f070e960e400e040ddf0dba0d7b0d3f0ce80cac0c700c340c050bae0b650b190ad00a6d09fd0999094f090608af081507b2075c074406c8065906000583055104ed048a043e03da03910345030602960257023201ce018f0143010700a300250000) else (0x35883c01c00d7067032012006c034016008a04101800838019c09c0480138082021e0067026012004e02080878a0fa05f02f01760aa04d7e033815c09e03e013802200fc6c5d105702a0082031ba409e04c0240082021e806402e01600a404c0240112084cba1c5067033019004ee283381980c804c0138031c507803381980c8038013a5c03e01800bc04600ee0617007f03c00d806802080bf8a0fe06702840fc04ee283f819c07e0270017001780ae05682a814e0a404802301136003e81840bc0580208076e902781380980480086e9027813809803080879418a0bc05802b41557d05b82000f207402c00f006e0320100064029c406082c0141c507b02e016e0b2053025a000fe07903a01b80d005e01f00de000fd072837018a0bc8003841b00cf04f82478183c00e1c408003fc1fa0de06bff03801be0ce04f71409a005d621c407f83f41c3c0c0e406a0330192b815009c038810406201c8003fc1fa0f4076036c179920c505c02c015a0a905376b07f03f0102041cb05d0270137f20f106a83141820b8054f9035019e0be050027c132084e200fc03f55008a01d008803400d1802480dc04001f00c8052000fd07a03ac1b80bc8003f41f40eb07083363805502280ec04001f00ec001fe0fa077037816f7004001e40e204f02480c005fe40e6066830415a0a904ec780bc037017808003e0190074001fe0c105e02dc1600408003fc1f20f40738360193e20cd06082b415208cfa07903881840920380100077b81ba0cf066831818a08e0277b02f816e0a604b00db58197438a0e5d6065d2aa071422004f0180080022008e2037813e09a04b023b8814104001e40c205501e00e004001dba411c04f027012006102a80ec021ac41f006102d01640a9c407f82ffc81840bc058028010407c03c0180082aa02100b0050027811406e030010006402200a,0x153e148a143413de1387132412d8128c121c11d01179112210d8107210280fde0f610f0a0ebe0e720e290d910d610d0a0c9a0c500c060be10b970b5b0b380af90aba0a640a0d09b70978094908f30890086d082107ca0780073606df0695063105db0577052004c90480041e03bb0372034002c0027601f8018501390116009a0000)) else (if page < 26 then (0xe203fc1f20f2070e362aa83c015c07001755505702b005c02caaa0e0057018005d5541800ae02000bb58033813c07f030817f5815541fc0ce03f013bfc1e40e106f8352b412208d0436282a412208a044f9035019e0be050027c13a084f2070837c1a809fcf04f823c1095f81a00a00470220082031016804a000ff07e83d419e0be05be482a4114089cd056823410d9e0910478212bf1554025fe0f206f835013ffa0f207083741adf20f207083681b3a00cd05802a41400910477903681ac0d48a04302131b17441dc099047021006c02e01600a3fc1ce0de06c035c18c096d6214103e81e40d806802a01072f8304083c507b02f81700b7059029af007d03c81c40b0049020f903b81c80de06a034019e0cd047013a000f207883b81a80d00628304152084fc070037c1ba0d404e6b12e8027810804f0078012000ff07b03b81ac0d405f7903781a80be05d828013e08e042555057024005c010ff07d03e41dc0de05f6ae05b027813809802f013c08203b0104001f20f40708324153f40f2071030817809a02000ed8010006102f01600a001dbc05d02c015c0ad0520230115b0838a0d4ba011c04f027013005c02080ef58071415c09c030817409002ee283fc1f204ee204780c205b00f8067880c10580247ab1abc3880c105801f40f206102b007c03a014e046af0e2047410007d03c81c80da06a03081700b40560128088040014e203c81d80e606682c015a0919701c407c02f015009801d74813c09c04c007802b0007d03a01840b603e01d808003e0168e013407602000f8074029c00ce04e02600c004e00acb80dc03e01780a804c011ff07c830409de00ae0560240082031f006702b812004e02080c7c01c00ce06402400a204efc05d027008203d,0x141013d313871348130912ca127e123211f611c7118b112810ec10bd104a0ff30fc40f950f660f410f050ec90e8d0e370e080de60d660d100caa0c850c2e0bd70b5a0adc0a930a3a09e30973093408eb086b082107bf0768070506e0067a061405e4059a056a04d003e80384032d02e10264020d01b70160013100e80092003c0000) else (0x15541e009e038007aaa83c018007002055507803800e0060e203c81c209f04eeaf07001cc0c1ec0be05b829813e08701b4b80fe04f01f00c005e02a00776907e03e0102061020f1007e02f9d01ac0b603e01e00ec05401fbf05540e2024404a005ec07503041740ae05682a71a02b8150090018e682f01600ad05502a6fc02b0150090018f902f013c09203e01b807c0320119701b809e03e01780a804c01fc680ae0480104063c40b082000fa07403080e004001d00a710100079034016008202000cfe83341820ad0548232c208003e81e80c202000e806ae80270120041010e802c01400910470216e803701b40c105d02b413c09d00c5d005d82dc13c09104201040437401300900208087e413809002080876c17c0a004f825811dc507f03c81e00ce06402700de01cd6065d0e283f819c071037dd204e02400c2041010dd204f0270120041010dc01c00cc04802000e206e034018009e030ba409c04c02400820218003fc1ec0f207083581a80be05deb10e205041fe0e104001c40a8041fd07d03941b80cd05e6b10b003e010006102f014004001dcbe1c5020c600c20490208074032008e203c818009f04c8247880ec07402c015a0a904cf4031416e0b00548244114084f206a02ec16e09d04c8246e8030414209e01b807002f760b704e8264122084c90488228113d00bb05c02b41520a4048f903b81c80de06a034019e0c9047013bc81dc0e406082f815e0ad0470213c015c090038007c01e004f206a033c17c0b7050027c109f80f907803040820300106783241600ad05002441097403880f200f00700215f806e01900b80280097401380980308087c81c20dd06b03374015a0a9050024411d0007c83c81c20dc06782801237401820a100e0062e8030414201e00e5d0060828403c018,0x148d144e140f13d013931361130b12a7125b123811d41188113210f310aa106b0ffc0f980f590edb0e770e2e0dca0d8b0d420ccf0c690c2a0bee0ba50b340adb0a8f0a4309b8096c08fb0888083f07cc07a70750070606af064c05f6059d0554052504cf045203e2038c032902d3027d023101e501a6016a012100bd007e003f0000))) else (if page < 29 then (if page < 28 then (0x27813407c03b00f80740320168f01fc09e03b010007c03a011b001e40e206102d81600a0020dc060827812008c0308104043fa0f907903841bc0da0678337fc1fa0fb07c83901c20cf05f7c03c010007c03a01300700326c0b603f81e407c03b01b809a000ff07e83b81c80de06a02fbfc1f20f207083501a00cd0506102780f806001f00b0044011f40b603e01d80a804001d00cc001f40f405501e008003a00c8003e81e80aa038019009003b0006102d814007801f00e80338813c07c02f01500800220089e04d02080dc03e01d00d0067f813c06002f015008003e01ae2030008201f00e8064023c407d02f013e099048821b8a0fe07803800de060027de010007d03c8124052019e201f40f205500f80740331c030815407802000e806b8811e010007c03a011003f101820b80580278138098f206002f816e0a004f82677819e0bb05b828013e084e2a0fe07803380de064017d800f206102f0124082011ba00d5062830417609f00e7101e40ad05482901220858003f81c20d5062828013dc400f80740320110070023f419a0c105682740f8041ef07382e01600ab05482923006102480dc03e01900a70833c17609f04b0246000ff07e83d01d60add5e0e003c81680b2019bb05b8274134099048eaf07f01840be054027f8030015c0a804800c7f81f80f804081c40837c03e81e40d805c020df00fa079036016c08318030812405201d00cfe83341780ad0548247341760b00568290117dc0c105b82bc15208ece06402400e2061028c700fa04d00e80640231c01d8074032011005c700c205b01d80740337803e81e40c205701be082b415208f0427101fe0f907903079f83f81f007e03c55507c03c00f0070cc06402e80ca03ae7e0f807801e00e1800ac04e00f4077740b6057010407fc4079038413a099,0x14be145c13f81394133112ce126b120a11a6114210df107d101b0fb80f550ef20e900e2e0dcc0d750d1e0cc70c700c190bc20b6b0b140abe0a680a0f09b8095f090808b1085a080407ae0757070e06c40678062f05e3059a0551050704bd0473042a03e10398034f030502bb0271022701eb01ae016f013000f400b50079003d0000) else (0xfc07c03c01c00c80600104078031017808003a0190047602c015a0aa04678030015c09802000c4052018e283f81f80f0070032017409c04c01c009e04101f00a8040018f006002b81580a8018f703901820b005782a413e08e0426362e882b8158041018df02e81560a004f827012c08ef0070032017407002c80e803360078038019c0c805b02000e005e01b008003374023009c04c00e00400160047141cc0e006a03281900c105f02a81500a7050027c11c08c0448212e00fe06702b8100071037814008a030cbc0ba056010407bfc0fc07803801820bc05c02c014004101f80c3b583f81f808003c81d80dc06802f00f8071cfc1fc0f003781ac09fdac1fc0ee073835c18c0a604001e00e206e03581780b605001f00c32e87141fc0f607003040e206e03581800bc05b027812408203701873e0e281a80cdda8e826afcba1c507001a80cc060c105d828013e09d04b023b8a0e706b82e016e0b2053025b8b1ac0cba1c50725d204f0270130041010ea033c1760b7050027c10997438a0f003801a80cde7c508003e01c20d4068033418209d04c5a82aa8240024010b081fc0fa07903901b80c805e02a00f807002200970235785801a808003e81840a804f0248114041ac0cba1c503e81e40c205e02800f003a019b6040010407c03c01b80c806002600f8067811abcaa811e030815006e02f010007c0096c07603700f806e030017809803e019008dd008f030414209e02f00ec06e01f0076b032e87140fe07d03c817808203b01beae0e282700bc04f02080ec06e01f00cc0014008203e01c00c003a0110070022aa0140078038018007c03a0190088013f01e00ea07203301820ba05702b415300078832418a0c105c02d815c0ad054e342aa02d813208904200bc04e004f207103701840bc05002480c0041550388057016808003e01d00c8052000fe07902780dc05e02000f8067040f207403881b80c205e0248106e903041700b0050827c0800150087903b01d00c204101f00f0060019c205c02b814007002000f8064029f00e106f036c1a00cd06403041310007f03e81e80f205802780f806fbb02c008003081780a004d0100067901820be05d82c015e0ad04700ebe81d00e206102f017009e02d00cde02e00f807602000f807401c00cfa079024811408203e01800740334009e037018007c0320140088022000f207403081700ae037010007e000f206803081780a002000c8022000f207603a016004001900b00535887102f817803e81e40e2064,0x1c901bdf1ba31b401a741a2b19bb196f190c18a9181117ab16d216541615157e14f114a513ca12ef12bd1298124c11f611921153110710b11065105d0fdf0fa00efb0e610dd40d4a0cbd0c330bb30b330ab30a3609b6093908bb084807d9076606f60686061305a4053504c5045503e2037203030294022501b6014600d600660000)) else (if page < 30 then (0x3901980c806282f01700b205202131b07141e00ce06602d815c09001f00d806002a0130080019ab838a0ce057024009003e01800a804c02000663605b02b812004101b00c71b02b812007102080c6fd02b012007102080c71b02b815809002080c7d817c0b805b82c01520a6050826406d0007c83d81ce0b805802bc153c00c505c02d81600ae05682a40f807803000bb880fd07603801800ad050826012a090aa811e042016c09e037010007c00c004ba4100070830417c0b8058028403c01cc6e1c50607283141780b00568232e016e0b005482901220878003e81d00e206102c0134078020008f101c00c10508278138098e204041f40f807803981c00c906082b41540a904fdd00e20300122041010fc03c01c008103f81800839783880c004f0270120021e7c0e003301900c1da8dda0f003876a35783c00e1da81e00c0038010358871028207d03c81c40c9ac438817103e81e40e20648c00e006e02000f8064028008e041c4078030415c0a103e81e40c202e00e0064023c08d5e5d02aa07101820a103e81e40c201c00c8047880cf060028413809804b024010c084e907382f816e09804a82401130007f03d01c40dc06c02f014007c030cbc57f050810004401c00c7e83b41820b205202741340940460106000fd07d035418a0bcbf00a80480104063ac0cba1c50b002000f206102f016c0a0020d6065d0e285800f206102d810403e011eac703358197438a0ce03c81c40bc04f02080f805e00ee506282f01700b204a7403041760ad054829013a0848803c01c00cc06401140600200088038011d80e505e02e81600ae056dd2060828409e02f011007802400f00265d0e283940ab1c02e013407602000f8074023800ae04e026008002e00add204e026012001500865d07803b41600ad05482040fe041f0070033810207f02701071a030416409601b00b8051e00e006703301740b604f027013007003001078019c07f02f815003fac0ba41c507f03f01f00ce0508278138098030817c0a804cd5e16007f02000c2058028013c08a020cba1c507f03f01e00e0033018009e03e01878038015c0ac0300104063e00c0057026008003101680632e87141ac0d40308164098019e805802a414c088f0070030015806002000c405ff20f607a03a01b00a9,0x1a1619a618e5184b17f217a6175a170e1691162d159615181498141813f313aa135412d7128011db118f113910e010a1106f103d0ffe0fa50f4c0ee80e410d9a0d1c0cb90c3c0be30b660b1c0add0a5009d0091c08d3087007e5078f070f06dd0679062305d70564050e04b5041e03d503140294020701b1014e00e800ac00490000) else (0xe284041e40cc062830416c0ad054826008374013c09c04802000a004101f00e006002f0046360e283801aa0ce066032016c0ae04f026012003e01800b801101066030415a0a904c022c0839781780ba05b0280134098046020008203e018009804001900b00239c18a0be05e02e01600ad0548280130097048023b301820ad05482440839701740b3057027013008002080c002c008cc06082b4152041018f141ca0bc05c02c015a0a9d6210007e03ec1f00f607883b81d40da06082f01760b3058026410006c02800f00416c08003f81e40dc06b02f00f807603701373f35783f81e008003801b00d6054027812807603701575830415a0a9020dc02dc1600ad054824411b9781740ae04f010407e01fcba1c5078014409e011d6065d0e283f81e00e4067012007c030017809804001d008803b2e87142e00fe07803801aa09004001b006002ffc07c03c01b80d806802d814008102080db1a02d815c09e04c024010005e02080f806e0300130082e8027813003700bc001fe0c105682a4130090020808781197438a05a02b5d005d027013003e01e00ec06402a00f80331b02b813c09002080c403d7481c00ce064027813008002080f8078030010007802200c0045d004f026010004101f00f006002f0100044018008f806a83141820ba05b82b41520a004e8228108036,0xf640ed90e3f0d710d0d0c320b8e0b450ab80a6f0a180909087f07cb078f073906e0069405c6052c04a203ee03af033e02ff02720219014b00a40000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1949 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8822 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000020004000000001022004022000100000000000000000000020000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8823 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8823 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8823 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8823 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8823 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8823 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8823 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8823 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8823 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8823 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8823 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8823 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8823 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8823 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8823 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8823 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8823 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8823 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8823 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8823 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8823 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8823 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8823 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8823 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8823 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8823 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8823 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8823 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8823 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8823 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 29, refAt (1920+i.val)<8823 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1949) : refAt i<8823 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8823, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1949) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8823, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1949
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fb833e80bee14ea02fb877f80bee16b602fb813680bee135e02fb816780bee061a02fb812280bee0e3202fb844080bee16ce02fb81d780bee058602fb838b80bee16be02fb865f80bee1c5602fb86b480bee06da02fb867080bee1e5202fb86c880bee06ae02fb83dc80bee043202fb83eb80bee06e202fb834c80bee0d2e02fb858e80bee1d7202fb83ef80bee1dfa02fb81af80bee05fa02fb817d80cd606720335866880cd600260335813480cd607220335845180cd610fa033581b080cd61e620335851180cd61d360335800c81672002709910009c1d7400270013019ac3c640b25026980f1809a60032026984b7809a600ea08be80f1c166403c7059500f1c050c1805019b87238066e0156019b87968066e12e6019b81d88066e0d46019b83638066e04ea019b878f8066e0dae019b87938066e1792019b84a08066e0cfa019b86c88066e104a019b83e88066e143e019b861d8066e14ee019b83718066e1dfe019b842a8066e0e1e019b83888066e0d52019b833b8066e0d06019b86ce8066e1952019b86098066e0fd2019b815a83c0201570e470055c0914015709730055c0ec4015706a30055c1b1c015702750055c3c7c015706d70055c3c9c01570bc90055c25040157067d0055c3644015702130055c1b8c01570eff0055c1b9c015700ab00cdc20940337092f00cdc1f44033706a900cdc29dc0337070f00cdc1c4403370d9d00cdc38ac03370eb700cdc247c033702a900cdc3bc4168100ab8723802ae12e600ab81d8802ae0dae00ab8363802ae0d4600ab813a802ae1e4e00ab878f802ae179200ab84a0802ae0cfa00ab8109802ae1dfe00ab81bc802ae0dc600ab8378802ae0dda00ab8375802ae070e00ab8372802ae0fea00ab8104802ae199e00ab8122802ae1e5a00ab8794802ae1b2200ab8538802ae102600ab8139802ae155600ab8593802ae0fae00ab81cd802ae06b600ab8348802ae05ca00ab848d802ae104200ab815a802ae04d200ab8708802ae16de00ab85b8802ae074e00ab80cd802ae101200ab85b5802ae105e00ab80558078e0eba01e385c58078e0fee01e385098078e146a01e384ec8078e177201e381018078e0ede01e384e883af2015709730055c09a40157082f0055c2dc401570cc70055c1d7c0157075b0055c1d5c01570d3f0055c0d8c015703b10055c19f4015703570055c0ebc015707590055c263c015709910055c1d54015706410055c2fac01570d010055c341401570f370055c22cc015700150055c1954015700750055c02ac03c70df300f1c31a403c70bd900f1c1d4c03c70cdb00f1c078c066b0e27019ac3114066b00f5019ac1734066b01f102e54078e171e01e383e48078e13e201e384768078e014e01e380f180cd617720a9880cdc391c0337097300cdc1b5c033706c700cdc09d403370f2700cdc0ec4033706a300cdc3c7c03370bc900cdc25040337067d00cdc084c033706e300cdc3bfc0337037900cdc29c40337081300cdc3644033706eb00cdc1fd4033706e500cdc08240337024500cdc0b940337091b00cdc2084033702b500cdc384403370b7100cdc333c0337027300cdc1f5c0337069100cdc2dbc0337026900cdc2aac03370cc700cdc1d7c0337075b00cdc1d5c03370f2d00cdc34fc0337035b00cdc2c9c0337039b00cdc2e3c033707c900cdc27c4033706e700cdc0d640337036300cdc3ca40337035700cdc0e5c0337037300cdc0ebc0337098100cdc2f1c0337092100cdc0e7c0337030900cdc30d403370bdd00cdc0eac03370bd300cdc254c0337036d00cdc1c640337038500cdc20fc033703b300cdc0cd403370b3900cdc1d74033709e500cdc1d640337075500cdc2fac03370d0100cdc22cc0337001500cdc01d4033708c300cdc23b40337066b00cdc23bc0337019b049940cd61c8e033585d680cd614260335879280cd61ae207808172c09541769024587238091612e6024581d8809160d46024583638091604ea0245878f809160dae02458793809161792024584a0809160cfa024586c88091605760245815b809161e660245810480916042602458667809160dc6024583fa809161dfe02458372809160dce024583758091606f2024585db8091605ca02458538809161236024584098091604e60245812280cd6108e0335859380cd616de0335819f80cd6066a09208172c391c05cb02bb0172c25cc05cb03b10172c1b5c05cb06c70172c09d405cb0f270172c1a8c05cb0f1f0172c2f2405cb09410172c3ccc05cb02130172c1fd405cb067d0172c1b8c05cb06eb0172c2edc05cb03610172c1b9c05cb06e50172c3bfc05cb02090172c333c05cb03630172c0adc05cb03ad0172c3cb405cb0f290172c364405cb03570172c1ee405cb036f0172c0dcc05cb0cc70172c1d7c05cb08250172c24bc05cb07d10172c287c05cb06a90172c2fcc05cb0a770172c1c3c05cb0d1b0172c35a405cb0e2b0172c0e6c05cb03490172c0d4405cb08670172c2c3c05cb083d0172c353c05cb098f0172c20b405cb0ccd0172c1d7405cb0be30172c2e2c05cb0a130172c37ac05cb02e506374353e12e60d4f84178353e161e0d4f85c78353e0f920d4f84f88353e07620d4f83768353e0dce0d4f86638353e0ebe0d4f83ad8353e0eae0d4f81d78353e1bf20d4f83ac8353e0eaa0d4f85f58353e1a9e0ea985f183aa61a7e0ea9879b83aa6002a0ea9832583aa61d520f1586c383c56033e0f1585dc8231a1bf3097306fcc0ec41bf306ed06fcc331c1bf3075f06fcc1d6c1bf3075706fcc1d741bf3079b06fcc2e2c1bf30f1506fcc193c1bf307f706fcc284c1bf301b106fcc27641bf3078306fcc2fd41bf30df9079cc08641a810f33872383cce056e0f33815d83cce1e5a0f3384b983cce07620f33835183cce0d8e0f33813a83cce1e3e0f33836b83cce1e4e0f3385e483cce12820f33833e83cce1b220f33879783cce1e660f39866783ce604de0f3984a783ce60e220f39879c83cee104a0c12879cc391c1e730973079cc3ce40761) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x245019fc0ebc067f02c3019fc1c5c067f0b5f019fc32fc067f0719019fc0db4067f030d019fc0e04067f0f29019fc3644067f0391019fc21f4067f033f01d9c0ecc1a39033f84c880cfe0eba033f836b80cfe0d8e033f813a80cfe1e4e033f819a80cfe0032033f859280cfe1e2e033f80c9828d2066b0991019ac1d74066b0761019ac0ec4066b03af019ac1e5c066b098b019ac1674066b0595019ac03dc13a102fb872380bee015602fb80cd80bee198e02fb83af80bee0f4a02fb83aa80bee17ce02fb832480bee132202fb83cd80bee0c9e02fb879680bee1a9602fb83ae80bee103a02fb878f80bee12e602fb836b80bee0d8e02fb813a80bee1e4e02fb85e480bee0d4602fb81d880bee1282) (ReplayFast.packedGroup 2 0x19fc391c067f00ab019fc3cb4067f019b019fc331c067f075f019fc1e94067f0755019fc352c067f081d019fc3c7c067f0973019fc1b5c067f06c7019fc09d4067f0f27019fc2f24067f06a3019fc0ec4067f0941019fc19f4067f0a75019fc3bfc067f0b5b019fc09b4067f09af019fc2d9c067f))))
def a0 : List (Nat × Nat) := [(9,0x1c507803381980b602880d802200d), (85,0x1980c105682a4132041), (205,0x1980c105b82b4152041), (241,0x1f00e006702d80bc050027010407c03c01b00c0040019), (290,0x2020cc06082b4152041), (308,0x1f00e006702d80bc05002080f807803601800bc0540260100064022008), (370,0x4001820bb05c02c013e099), (381,0xcc06082e815a0a90500274082036), (410,0x1c507f038019c0cc05b017c09c036), (415,0x7d03801980c105d02b415205f028010406c01d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1f0124c25cc049306d70124c3c9c04930bc90124c2504049303b10124c19f40493019b0124c29d404930eff0124c0b3c0493030d0124c091404930b5b0124c1c64049308810124c3384049303590124c0ebc049302c30124c1c5c04930b5f0124c32fc0493026d0124c02ac04930f290124c331c0493075f0124c092408e7048b0239c15e408e705810239c33f408e701430600409261c8e0249815a80926020e024980dd809260c9e02498134809260c8202498363809260d460249813a809261e3e024984b9809260dae02498793809261792024983dc809260762024984a0809260cfa024980cd8092614ea0249877f8092616be024986c88092616b60249838b8092619c2024981d980926163a0249816780926061a02498122809260e32024984408092604da024985b380926075e0249816180926197e024981b6809260156024987948092606ae024981cb8092600320249845f80926164a0249806e8092600ea024980cc80926032e0249806d8092612de0249872c8092606e2024986c3809261532024983eb809260402024981568092604320e9480ddc391c0377019b00ddc3c7c0377097300ddc1b5c037706c700ddc09d403770f2700ddc2f24037706a300ddc0ec40377094100ddc19f403770a7500ddc3bfc03770b5b00ddc09b403770b6700ddc0914037703af00ddc0b0c0377071700ddc2d7c03770cbf00ddc0c3403770f2d00ddc3ca40377039700ddc331c0377099300ddc1e6c0377075900ddc263c0377075500ddc2fac0377001900ddc2c940377019300ddc065c1c91010787238041e04d2010783208041e0d8e010783518041e04ea0107878f8041e12e60107836b8041e1e4e010785e48041e0f72010781d88041e12820107833e8041e03360107853a8041e1dfe010785af8041e1b22010785ad8041e0e2e010786708041e07660107858e8041e04da010786b48041e0736010781678041e061a010781228041e0e32010784408041e16ce010781d78041e05860107865f8041e1c56010781ac8041e06da010780558041e1e5a010787948041e06ae010781cb8041e198e010783af8041e0eb6010783ab8041e18f60107819f8041e0836010782398041e071e0107819d8041e0672010785d78041e1232010781268041e049201078083806ee092e01bb82da806ee0b6601bb82db806ee028601bb810181f4a020f06410083c2d9c020f03af0083c193c020f04a90083c041c0377059300ddc2fd40377020100ddc03a40377017500ddc2e14037701bb0473412a61c8e04a984cc812a60f9204a982f9812a60bea04a982fb812a60f3204a982b6812a603fe04a983bf812a601b604a980d88203a08e70e470239c331c08e7075f0239c1d6c08e707570239c1a8c08e706c70239c09d408e70f1f0239c25cc08e706d70239c3c9c08e70bc90239c250408e703570239c3ca408e70f2d0239c02ac08e703b10239c19f408e7019b0239c29d408e70eff0239c338408e703590239c2d6c08e7026d0239c2d9c08e702cf0239c0c3408e702450239c1c6408e708810239c1ee408e70b5f0239c364408e707170239c0ecc08e70b1d0239c09a408e7041b0239c0ebc08e702c30239c32fc08e7033f0239c31ec08e70d690239c0e6c08e70e2b0239c0db408e703970239c11cc095303370254c2ebc095309190254c0864095307df0254c1a5c0fad04738723811ce1332047383e4811ce0c82047385b3811ce06b2047381d7811ce10ee047381d0811ce08b204738239812a60c9e04a98083812a60be604a982fa812a60bee04a983cc812a60ada04a980ff812a60efe04a9806d812a60362080e8239c16cc08e704c90239c1954020d0459810c82032020f06410083c2d9c020f03af0083c164c020f0bf50083c0804020f0107022cc037408b300e7022cc03a408b301b1022cc129c08b30497022cc121c08b304a1022cc11cc08b304a9022cc11640b9708bf02e5c28cc0b970ad702e5c2c8c0b970c4502e5c18740f5d059384cc8164e0f92059384f88164e0f06059386c38164e0ae6059382f28164e1cae059381018164e0ffe0593840f8164e01b6059380d88231a020f01430083c2fd4020f0e1b0083c0804020f0c030083c0374020f00df0083c05d4020f01b50083c0e44020f08b30083c2b74020f08e70083c21f4020f010705f24106e18f6041b85458106e08360593821f8164e07da0593821c8164e0776059383278164e0286059385fa8164e17ae0593806f8164e1c860adc819fc0bec067f0761019fc1d74067f0759019fc04ac067f075505f5404ae026a012b82f1804ae025605f2809ac04d4067f012d02f040bee0f2e02fb84c580bee142602fb8094828d204d30e470134c1b1c04d306a30134c09d404d30f1f0134c25cc04d306d70134c3c9c04d30bc90134c1ee404d303b10134c250404d3067d0134c066c04d30a750134c3bfc04d30b5f0134c364404d30b5b0134c1c5c04d30ce10134c0ecc04d30b1d0134c091404d303af0134c0b0c04d30cbf0134c09b404d30e2b0134c35a404d302cf0134c02ac04d30f2d0134c331c04d3075f0134c1e9404d309910134c207404d307550134c1d7404d302fb0134c246404d30be10134c1afc04d303370134c0cec04d308630134c09a4067f0f19019fc165c067f013502ca409a61c8e02698663809a60336026984c8809a60f3602698327809a6015602698796809a60ebe026983d2809a60eaa026986a5809a617ce026983ae809a6103a0269878f809a612e60269836b809a60d8e0269813a809a61e4e026985e4809a60d46026981d8809a612820269833e809a614ea0269877f809a616b602698136809a6135e026983dc809a616be026986c8809a60e2e02698670809a607660269858e809a6059e02698186809a6048a0269838c809a61102026985b3809a6075e02698161809a6197e026981b6809a61e52026981ab809a6072e0269819f809a604d2059380f18164e00ce0593800c8164e1c92059380c982c920767069901d9c1a540fad) (ReplayFast.packedGroup 3 0xf1f0239c25cc08e706d70239c1b1c08e702750239c3c9c08e702450239c0ebc08e703b10239c1a8c08e70bc90239c250408e7067d0239c066c08e70a750239c3bfc08e702c30239c2d6c08e707170239c2d7c08e70cbf0239c09b408e70e2b0239c0ea408e70d690239c0e6c08e70b670239c0db408e700ab0239c3ca408e70cc70239c1d7c08e707a30239c1d5408e70be70239c11cc0b2701ff02c9c080c1dd904738663811ce0ebe047383d1811ce0eaa04738320811ce12e6047381d8811ce0cfa047381ab811ce075e0473806d811ce1c760473806e811ce0362047385f1811ce14d604738507811ce055a0a808124c391c049302b50124c041c049302690124c1b1c049306a30124c09d40493))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24980cd809261e3e024984b9809260dae024983638092604ea0249879380926179202498351809260762024984a0809260cfa0249853a809261dfe024985ad8092604da024985b380926061a02498794809260492047382398164e0032059380c982c9208e70e470239c092408e702b50239c09a408e701070239c06ec08e706310239c193c08e7) (ReplayFast.packedGroup 0 0x9261c8e0249815a80926020e))))
def a1 : List (Nat × Nat) := [(131,0xe006603041740ad054828009c041), (149,0x3c01c00ce066014409c011), (154,0x38019c0cc038814409c011), (221,0x1980c105d02b41520500278104074020), (292,0x3801980c105f82e815a0a90280104040011), (308,0x6603041740ad0548280082036), (381,0x1a1c1e00e006703300a204e), (415,0x3c01c00ce06602400a204e), (473,0x1960bc05802b414808b), (525,0x17481f00e006702e8130090027010407c0370180040014008), (556,0x1ea0dc056828013a08b), (596,0x7c03c01c00ce05701b00c0050027011408203e01e00e0060020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1387938004e1792001383dc8004e0762001384a08004e0cfa001380cd8004e14ea0013877f8004e16be001386c88004e16b60013838b8004e19c2001381d98004e163a001381678004e061a0013838c8004e1102001381d78004e05860013865f8004e04da001387158004e1ad2001381b68004e0156001387968004e1e52001381ab8004e072e001386638004e0ebe001383ad8004e0eae001381328004e04b60013848c8004e0d7e0013819b8004e06760013843c8004e0e4e001381c88004e0202001382188004e092a0013800980f86022603e1809080f860bc203e1820680f8607c205e5854581796086e05e58710810d20027036b0009c2d9c0027075f0009c31940027001302f2c1e6c0bcb0f1102c54004e0432001383278004e01b6001380748004e0b9a001383d28004e135e0013840e8004e0eaa0013800983c0a0b9b0df102e6c2b5c0b9b04ab02e6c00ac09f5049582188125606d6049585b381256092a05cd82e6817960b2e05e582da81796094e05e5827c817960c9e05e58318838ea0b9b0b6702e6c17340bcb05e102f2c3c440bcb075d02f2c1e6c0bcb0f1902f2c39240bcb041102f2c065c1e4505e184c881786103a05e1878c81d720b9b078302e6c169c0b9b04af02e6c16ec0b9b050502e6c3b3c1c610431821881736092a05cd80f7817360f0605cd82d381736095e05cd82fe817360b7605cd8282817361d9e0e30824ac3194092b0451024ac04540bdd043180f8810c603fe04318632810c6022605f08080c391c020306a30080c1b1c020302750080c3c7c020309730080c1b5c02030f270080c2f24020309410080c0ec40203067d0080c066c02030a750080c3bfc020302cf0080c2d7c02030b5b0080c09b402030d690080c0914020303af0080c0b0c020307170080c32fc02030e2b0080c02ac020300d50080c2c2c020302650080c2464020306bf0080c0cec020307270080c0e44020307190080c0cdc020308790080c096c0203030d0080c2204020302190080c0dac020307b90080c364402030ce10080c0ecc02030b1d0080c0e6c02030b670080c3ca4020301010218c0924086301bb0218c193c08630cb10218c1f24086309f10218c09a4086301f10218c07fc1b1902698083809a6036200da8124c0dac049303af0124c3194049301f10124c041c049301b10124c036c0493064f0124c1954099102198325808660c820219832481252020f0e670463404061c8e0101878f8040612e60101836b804060d8e0101813a804061e4e010185e4804060d46010181d88040612820101833e8040603360101853a804061dfe010185ad804060e2e0101838c80406048a0101806a8040604da010186b480406075e010181618040616be0101865f804061c5601018055804061616010181328040612320101835f80406066e0101843c8040604b6010183dc804061b22010186708040607660101858e80406059e01018186804061102010185b38040606da01018794804060202010782cb8041e18ca010782da8041e094e010782fe8041e09f2010783188041e03de01078327838ea02030e470080c066c020300ab0080c0914020309730080c0ebc020303b10080c1b5c020306c70080c1a8c020302750080c3c9c02030f1f0080c2f24020309410080c19f402030a750080c3bfc020302c30080c2d6c020307170080c2d7c02030cbf0080c2904020302cf0080c09b402030d690080c38ac020300d50080c2c2c020302650080c2464020306bf0080c0cec020307270080c0e44020307190080c0cdc020308790080c096c0203036b0080c0c34020308810080c2d9c0203036d0080c3cb402030f290080c0d5c02030cc70080c1d7c020301bb0080c193c02030cb10080c3b3c020307830080c1dbc020301ef0080c036c020300e90080c37c4020307a50080c26bc02030755079b403561c8e00d5878f8035612e600d5836b803560d8e00d5813a803561e4e00d5812280356075e00d581d8803560d4600d585e480356128200d5833e80356033600d5853a803561dfe00d581618035616b600d5838b8035616be00d5865f8035604da00d5871580356059e00d5815a8035601aa010184dd8040619d2010186788229201ab0e47006ac0ad401ab0269006ac3c7c01ab0973006ac1b5c01ab06c7006ac09d401ab0f27006ac2f2401ab06a3006ac0ec401ab0941006ac19f401ab019b006ac29d401ab0eff006ac2d6c01ab026d006ac35a401ab039b006ac2d9c01ab0245006ac0ebc01ab02c3006ac1c5c01ab0b5f006ac32fc01ab036d006ac338401ab0381006ac02ac01ab0f2d006ac3ca401ab0397006ac331c01ab075f006ac1d6c01ab0757006ac041c01ab011f006ac092401ab00d50080c34ec02030d4b0080c2e2402030f0d0080c0864020307550080c284c020307d70080c1d64020307a30080c0dc40203075d0080c1e6c0203096f0080c1d8402030e550080c27fc02030b7f0080c2d4c020301ab0080c1d94020301010218c3b4c08630b2107904047e0862011f80908047e023e05cd808a817a2086305cb0218c044c0863011d02184172e17d605cb83aa8172e0eb205cb83ae8172e146a05cb85ab8111204930e470124c0ad4049301070124c09a4049306410124c3c7c049309730124c1b5c049306c70124c09d404930f270124c2f24049306a30124c0ec4049309410124c19f40493019b0124c29d404930eff0124c2d6c0493026d0124c35a40493039b0124c0b3c0493030d0124c0914049307190124c220404930b670124c0ebc049302c30124c1c5c04930b5f0124c32fc049300ab0124c3cb404930f290124c331c0493075f0124c1d6c049307570124c06ec0493064f0124c09240b970beb02e5c2a2c0b97075502e5c1d640b9707a302e5c1d740b97076102e5c1d940b97059302e5c28d40b970c4b02e5c11340b97044502e5c2d4c0b97020102e5c2fd40b97014302e5c272c0b97017505fd4164e0326059382398164e01b6059380d88231a08e701ff0239c080c088d) (ReplayFast.packedGroup 3 0x3e183dc80f861b2203e1867080f86076603e1858e80f8601aa03e1858580f8606d603e1805580f86043203e1800980f86023e03e180dd80f8601d203e1832780f861c5603e180f980f8610f203e186f780f86074e03e1819b80f8619b203e1853280f86175e03e1842980f8606e203e1812581f5a03e700db00f9c05d403e703af00f9c1dbc03e7026900f9c3b3c03e70ed100f9c183403e704b100f9c17bc03e70b8100f9c2c641c2500e98327803a6075600e98080803a601b600e98134803a601ba00e98074807ce1be201f38226807ce0b0201f3800c822fa020301f3076b4004e1c8e001381228004e0d8e0013806a8004e1616001381b58004e0d460013813a8004e1e3e001384b98004e0dae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3e181d780f860d4603e1836380f8604ea03e1878f80f860dae03e1879380f86179203e184a080f8606ae03e1879480f861e5a03e180cd80f86076203e1833e80f8614ea03e1877f80f8616b603e181b680f8604da03e1812280f86058603e1838b80f8616be03e1865f80f8616ce03e1816780f86061a03e1838c80f86110203e186b480f860736) (ReplayFast.packedGroup 0 0x3e1872380f8612e6))))
def a2 : List (Nat × Nat) := [(9,0x3841980c105d02b4152041), (106,0x3301820bf05d02b4152041), (116,0xf8078038019c0b605702400fe06c028013c08a04101f00ec0700370180098040008), (128,0x1f00f007002040fe041), (131,0x2e00fe06702b8100071036014008a030), (143,0x7141e00e006602400a204f), (249,0x7141fc0f007003381980ae04c02000fc06c028013c08203e01e00e0060020), (268,0xf805b0260082039), (292,0x7141fc0ce05d02b814209c03881b00a004e02080f8070030), (308,0x1fc0ce05702000e206c028011408203e01e00e0060020), (496,0xcc06082e815a0a9040013c082037), (569,0x3e01c009004081c4082010), (713,0x3e01c009003881b00a004f02080f807803801800bc040010), (741,0xe283c01c0090038014409e010), (742,0x13607c033816c09e04c01fc09c04101f00ec06e026), (752,0x7141e00b6048014409e036)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe470019c25cc006703b10019c3c7c006706d70019c1b1c006702750019c3c9c00670bc90019c3cb4006702450019c02ac0067019b0019c0304006700a70019c31ec006700130019c3ca4006706a30019c25040067067d0019c0d5c00670cc70019c1d7c0067075b0019c1d5c006703af0019c210c0067094f0019c3aac006707170019c1c6400670ccf0019c09cc00670b270019c1f5c0067039b0019c0d6c006700d50019c18e4006706550019c2a4c00670a850019c134c006704cf0019c22cc006701430019c00cc117500d5863d8035601aa01ad8459806b6151601ad8549806b61d3a01ad8217806b6087201ad821f806b6028601ad80a881cba01d301430074c05440e5d00d5806e80356033e00d5806d8035616f201068060c1a8c018306c70060c09d4018309410060c19f4018303090060c38a4177900a787238029e002600a780558029e1e5a00a784b98029e076200a783518029e0d8e00a7813a8029e1e3e00a7836b8029e1e4e00a785e48029e128200a7833e8029e18d600a782f98029e094e00a782f18029e087600a782fe8029e061a00a780a18029e1d5600a782688029e0caa00a783118295a00270e470009c066c002700ab0009c091400270f2d0009c3ca4002709730009c0ec4002706a30009c1b1c002702750009c3c7c002706d70009c3c9c00270bc90009c25040027067d0009c3644002707b90009c0e5c002703af0009c29d400270eff0009c2d6c002702c30009c2d7c0027030d0009c3384002702cf0009c0db40027026d0009c1c5c002707190009c32fc00270d690009c38ac00270b670009c22040027039b0009c0ecc00270b1d0009c035400270b0b0009c0dac002702190009c004c014f00c10053c0cfc014f00e90053c029c035b05f300d6c16d4035b05e300d6c15bc035b05fd00d6c193c035b063100d6c1ffc035b020100d6c036c035b0acf00d6c039c035b00eb00d6c2cd4035b006703964029e1c8e00a784b98029e075e00a7836b8029e0d8e00a7813a8029e1e4e00a787948029e048a00a780558029e033600a781d88029e0d4600a7878f8029e179200a784a08029e0cfa00a7853a8029e1dfe00a781618029e16b600a781368029e0e2e00a785af8029e197e00a787158029e059e00a781868029e0e3200a784408029e1ad200a781cd8029e0f7200a786c88029e19c200a781d98029e163a00a7806a8029e161600a781b58029e002600a780608029e1e5a00a7819f8029e01d200a7810c8029e16ce00a781b68029e07c200a780dd8029e072200a784288029e04d200a786328029e020e00a783198029e0c9e00a780d68029e014e024980da816da03770e4700ddc3ca403770f1f00ddc25cc037706d700ddc1b1c0377027500ddc3c9c03770bc900ddc1a8c037703b100ddc25040377067d00ddc066c03770a7500ddc3bfc03770b5b00ddc09b40377024500ddc0ebc037702c300ddc1c5c03770b5f00ddc32fc03770b6700ddc0b3c0377030d00ddc1c640377088100ddc35a40377039b00ddc1ee403770d9100ddc3384037703b300ddc2c74037700d500ddc2c2c0377036b00ddc02ac0377021900ddc004c037700c100ddc3cb40377033f00ddc0f8403770cc700ddc1d7c0377075b00ddc1d5c0377035700ddc0d6403770e2b00ddc03a40377041b00ddc0db40377024900ddc21e403770def00ddc0e9c0377033700ddc3364037701bb0125c2ebc049708530125c0dc40497024b03eb4092606d6024985b38092612e6024981d780926198e02498134809260492049183278124604a6049183cd83c420377036b00ddc331c037701bb0248c2994092302530248c125c092305b30248c16dc092305b10248c1324092301430248c195409230623052b40f8612e603e181d780f86019a03e18101812a203770b6700ddc29940377079b0788403a6043200e985b3803a60b2a00e982cb803a60b1600e98248803a6040600e98327803a603c600e98134803a607220dee8060c391c018300130060c0914018306c70060c035401830b0b0060c0dac0183019b0060c3c7c018309730060c1b5c018302750060c3c9c01830bc90060c1a8c018303b10060c25040183067d0060c29d401830eff0060c2d6c0183026d0060c2d9c018303af0060c0b0c018307170060c2d7c01830cbf0060c0c3401830f2d0060c3ca4018303970060c331c0183075f0060c047c018300c10074c26bc01d309910074c207401d3075d0074c006401d30b250074c064c01d301970724403061c8e00c1879680306048a00c184b980306075e00c181d8803060dae00c18363803060d4600c1813a803061e4e00c1878f80306179200c184a0803060cfa00c180cd8030614ea00c1877f80306058600c185ad803060e2e00c185af80306197e00c1800980306023e00c1806a80306161600c181b580306037600c1805580306059e00c18186803060e3200c1844080306043200c183dc803061b2200c1867080306076600c1858e8030604da00c186b480306073600c185b38030606da00c187948030606ae00c180748030607c200c18060812560ede04958206812560862049583e4812560eca049584da812560ec2049584d6812561b8e049583ae812560eb2049583aa8125617d60495800c82c92086309d90218c1e64086302030768410360afa040d81018161201830e470060c3cb4018302450060c25cc018303af0060c0ec4018306d70060c1b1c018306a30060c09d401830f270060c3c7c01830bc90060c25040183067d0060c066c01830a750060c3bfc018302c30060c2d6c018307170060c2d7c01830cbf0060c004c0183011f0060c035401830b0b0060c0dac018301bb0060c18c40183064f0060c09b401830b670060c38ac01830d690060c1c640183036d0060c02ac01830f290060c331c0183075f0060c21e401830def0060c0e9c018303370060c336401830baf0060c214c0183024b0060c1f5c018303710060c02cc018300bf0060c0304081b096f0206c2b5c081b07a30206c1d541e1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa780558029e033600a780608029e1e5200a783518029e128200a7833e8029e18f600a78053803561a2a00d5818580356141a00d58167824b2014f0e470053c02ac014f0f2d0053c31ec014f09730053c0ec4014f0f1f0053c1b5c014f06c70053c09d4014f0f270053c2f24014f02450053c066c014f00c10053c1904014f00130053c3ca4014f06a30053c2504014f067d0053c0d5c014f00a7006ac00cc01ab0399006ac0c3401ab06e3006ac31bc01ab0c6d006ac2dc401ab075d006ac1d6401ab098f006ac1d5401ab0beb006ac0354035b074b00d6c0374035b01b100d6c22cc035b072b00d6c0d6c035b039b04194035612e600d581d8803560c7200d5832a8035615e200d586e182f8a0067) (ReplayFast.packedGroup 2 0x1ab0e47006ac25cc01ab03b1006ac1a8c01ab06c7006ac09d401ab0f1f006ac1b5c01ab0f27006ac2f2401ab0941006ac19f401ab0d91006ac1ee401ab0b5b006ac2d7c01ab0ce1006ac1c5c01ab03b3058e4029e1c8e00a784b98029e076200a7878f8029e0dae00a783638029e04ea00a787938029e179200a787968029e048a))))
def a3 : List (Nat × Nat) := [(9,0x1980c105d02b4152041), (25,0x1f00e807003381980c105702b41520800280138082038), (83,0x7003381980c105702b41520800280138082037), (96,0x4001e20e7062830416c0ae05682a4130090), (106,0x19e0c906082b4152041), (116,0x2000f2061028013407802000e806402800c), (518,0x7f03c01c00ae04081f808202e), (536,0xed46ed0780380102041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8f01dfc26d4077f076101dfc1b8c077f09ad01dfc371c077f075d01dfc0c34077f075901dfc1d54077f0beb01dfc00641649033784b980cde07620337836380cde12820337833e80cde141a0337816782e0a01ef0e47007bc02ac01ef0f2d007bc331c01ef075f007bc1d6c01ef0757007bc004c01ef02a3007bc31cc01ef037f007bc25cc01ef03b1007bc3c7c01ef06d7007bc1b1c01ef0275007bc3c9c01ef0bc9007bc091401ef019b007bc1a8c01ef0941007bc19f401ef0d91007bc204c01ef0249007bc030401ef00a7007bc047c01ef0f29007bc0d5c01ef0337007bc03dc077f03bf01f8c0fc408370beb020dc2a2c08370a8d020dc1d5408370143020dc00ac08370161020dc1e8c0837001f057040fc607c603f183d180fc60eaa03f185f380fc607c20be281f1c1b1c07c7019301f1c006407c708bf01f1c2c9407c7019f01f1c0e64119103bf872380efe066e03bf805580efe1e5a03bf866380efe0ebe03bf83ad80efe0eae03bf800980efe054603bf863980efe054a03bf81bf80efe12e603bf81d880efe1e3e03bf836b80efe0d8e03bf813a80efe1e4e03bf85e480efe048a03bf80cd80efe0d4603bf84a080efe0cfa03bf86c880efe102603bf812480efe018203bf805380efe023e03bf879480efe06ae03bf86eb80efe07c603bf854580efe077e048881f1c391c07c700f701f1c0cdc07c700ab01f1c3cb407c70cc701f1c1d7c07c7075b01f1c1d5c07c7001301f1c0a8c07c70c7301f1c0a9407c7097301f1c0ec407c706a301f1c1b1c07c7027501f1c3c7c07c706d701f1c3c9c07c70bc901f1c250407c7067d01f1c364407c7081301f1c092407c700a701f1c0f8c07e3040f01f8c112407e30e21054640f8e1c8e03e384b980f8e076203e3835180f8e0d8e03e3813a80f8e1e3e03e3836b80f8e1e4e03e385e480f8e128203e3833e80f8e1b2203e3800980f8e102603e3812480f8e014e03e3879680f8e048a03e3805580f8e033603e3806080f8e054a03e386eb80f8e198e03e383af80f8e0eb603e383ab80f8e054603e3863980f8e06fe03e3808f80f8e1e5203e381ab80f8e077e03e3867c80f8e09ca03e382b580f8e13f203e3800b80f8e008e03e382be80f8e02ce0aba81dfc1b1c077f001901dfc22fc077f0b2501dfc067c077f0399069e403de1c8e00f7819b803de002600f78151803de054a00f781bf803de1e5a00f784b9803de076200f7878f803de0dae00f78363803de04ea00f78793803de179200f78122803de015600f780cd803de0d4600f784a0803de0cfa00f786c8803de102600f78124803de018200f78053803de023e00f780d6803de075e00f781f1803de077e00f786eb803de0c2200f782bd803de088e00f7828a803de0c1e00f78233803de0a0600f782f5803de003200f780b3803de157600f783ff803de01ee0a6e81f1c391c07c700ab01f1c3cb407c70cc701f1c1d7c07c7075b01f1c1d5c07c7001301f1c0a8c07c70c7301f1c0a9407c7037f01f1c25cc07c703b101f1c1a8c07c706c701f1c09d407c70f1f01f1c1b5c07c70f2701f1c2f2407c7094101f1c19f407c70d9101f1c204c07c7024901f1c3ca407c70a8b01f1c1fbc07c7048d01f1c12cc07c7030d01f1c066407c70019059240efe1c8e03bf805580efe1e5a03bf866380efe0ebe03bf83ad80efe0eae03bf800980efe054603bf863980efe054a03bf81bf80efe12e603bf81d880efe0d4603bf836380efe04ea03bf878f80efe0dae03bf879380efe179203bf84a080efe0cfa03bf86c880efe102603bf812480efe1e5203bf81d780efe083603bf822b80efe08a603bf821a80efe07e203bf820a80efe077e03e381f1810be02be042f80c7810be0ffe042f807b810be003e042f853782aea083706a3020dc1b1c08370275020dc250408370357020dc0f84083704e9020dc142c083704f5020dc066408370019020dc1c9408370b25020dc0c3409e503e18015837aa066f0e47019bc004c066f02a3019bc0dfc066f0973019bc0ec4066f06a3019bc1b1c066f0275019bc3c7c066f06d7019bc3c9c066f0bc9019bc2504066f067d019bc3644066f0813019bc0924066f00a7019bc3cb4066f0245019bc02ac066f019b019bc0304066f0f29019bc0d5c066f033701f0c12bc07c3044d01f0c182407c3050501f0c00ac1bd50337872380cde01560337879680cde198e033783af80cde0eb6033783ab80cde00260337815180cde18e60337815280cde06fe033784b980cde07620337878f80cde0dae0337836380cde04ea0337879380cde17920337812280cde03360337835180cde12820337833e80cde1b220337840980cde04920337806080cde014e0337808f80cde1e52033781ab80cde04960337819b80f860a1203e1825880f8608a203e18015837aa066f0e47019bc02ac066f0f2d019bc331c066f075f019bc1d6c066f0757019bc004c066f02a3019bc31cc066f037f019bc1904066f0973019bc0ec4066f0f1f019bc1b5c066f06c7019bc09d4066f0f27019bc2f24066f0245019bc066c066f06a3019bc2504066f067d019bc3644066f0813019bc0924066f00c1019bc3ca4066f015f019bc06d4066f02a1019bc0504066f0143019bc2a2c066f049f019bc122c066f0019019bc0c34066f0199059240a86180602a1831d8243a049705790125c12b40497060d0125c38840a010249815083842014f0e470053c066c014f00ab0053c0914014f0f2d0053c3c7c014f09730053c1b5c014f06c70053c09d4014f0f270053c2f24014f03b10053c0304014f01ad0053c06ec014f033f0053406ee133201bb83e4806ee1d3201bb8218806ee0ede01bb8644806ee0f0601bb8100806ee03fe05f280d6c391c035b00ab00d6c3cb4035b097300d6c0ec4035b06a300d6c1b1c035b027500d6c3c7c035b06d700d6c3c9c035b0bc900d6c2504035b067d00d6c3644035b07b900d6c0354035b06e300d6c31c4035b085500d6c20f4035b06e700d6c1c3c035b067700d6c1ec41639) (ReplayFast.packedGroup 3 0x337866880cde0ede0337820680cde07120337821880cde1746033783e480cde0cb2033783b280cde136a0337859d80cde1df6033783b080cde135a033786e380cde0c5a033783ae80cde1d4a033783ac80cde164a033783aa82faa01ef0e47007bc3cb401ef0973007bc0ec401ef0f1f007bc1b5c01ef06c7007bc09d401ef0f27007bc2f2401ef0245007bc02ac01ef019b007bc1a8c01ef0941007bc19f401ef0d91007bc004c01ef0813007bc092401ef00c1007bc029c01ef011f007bc06b401ef0f29007bc331c01ef075f007bc1d6c01ef0757007bc0dfc01ef02b5007bc0a9401ef02a3007bc31cc01ef0337007bc03dc077f010101dfc1dbc077f040d01dfc10c4077f07c901dfc1d94077f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33786c880cde00260337840980cde04920337806080cde014e0337808f80cde035a0337879480cde198e033783af80cde0eb6033783ab80cde075e033781c080cde16b60337816180cde061a0337810580cde19c2033781b680cde1d560337813980cde10a6033783eb80cde1302033781b480cde1796033781ad80cde18f20337819880cde065e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x337807b80cde1616033781b580cde1e5a033784b980cde07620337878f80cde0dae0337813a80cde1e4e033785e480cde0156033780cd80cde0d46033784a080cde0cfa) (ReplayFast.packedGroup 0 0x337872380cde01960337812280cde0d8e))))))
def a4 : List (Nat × Nat) := [(83,0xe0066030415c0ad0548138082037), (123,0x7003301820bf05682a4082037), (214,0x78038019e0cc06082b4152041), (221,0x3c01c00ce060820409c041), (292,0x7203041760b005782b411c03a), (293,0xfe078038015c09e04c02000f2070030013c06e020), (336,0x4001e40ec06102f01600a004101f00e0060020), (411,0x1c00cc064830415a0a904081f8082037), (496,0x6102780f806e03000f8064022008), (497,0xc105682a4100071028013c07c0300178080022008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f851a8057e040603e2807bc391c01ef02b5007bc02ac01ef019b007bc331c01ef075f007bc029c01ef07a5007bc1d5401ef0be7007bc192401ef0f2d007bc352c01ef0973007bc0ec401ef0f1f007bc1b5c01ef06c7007bc09d401ef0f27007bc2f2401ef0245007bc1a8c01ef0941007bc19f401ef0d91007bc004c01ef0813007bc092401ef00c1007bc06b401ef0f29007bc0d5c01ef075b007bc1d5c01ef0843007bc253c01ef0bbd007bc3aac01ef0719007bc333c01ef02cf007bc214c01ef0881007bc09cc01ef0bcb007bc2c9c01ef07d7007bc260401ef0c79007bc0e6c01ef035b007bc0cbc01ef0033007bc167401ef05a9007bc168c01ef020300f9400ce1c8e0033813a800ce0dae00338351800ce0026003384b9800ce076200338363800ce1e3e00338793800ce1792003384a0800ce0cfa003384a7800ce199e00338139800ce0fae003381ad800ce1e5a00338055800ce177a00338167800ce048a00338421800ce0e3200338440800ce1d56003380cd800ce198e003383af800ce014e003383d2800ce0eaa003385f3800ce0c92003386a5800ce1b2200338409800ce049200338060800ce035a00338794800ce06ae00338588800ce0202003381c0800ce067e00328053c391c014f09730053c0ec4014f0f1f0053c1b5c014f06c70053c09d4014f0f270053c2f24014f0f2d0053c0914014f00ab0053c066c014f06a30053c2504014f067d0053c3644014f00130053c204c014f02490053c0304014f0f290053c03dc014f0b0b0053c0dac014f00a700afc345402bf030b00afc283402bf02cf04964029e1c8e00a781228029e0d8e00a7807b8029e161600a781b58029e1e5a00a784b98029e076200a7878f8029e0dae00a7813a8029e1e4e00a785e48029e015600a780cd8029e0d4600a784a08029e0cfa00a786c88029e002600a784098029e049200a780608029e014e015f808f8057e0c82015f80d68057e1e52015f81ab8057e198e015f83af8057e0eb6015f83ab8057e066e015f80d28057e16b6015f81868057e0416015f86708057e06da015f87558057e04e6015f84298057e164e015f83eb8057e1302015f85e58057e0736015f81ad8057e18f2015f814e8057e074e015f81978057e06f2015f80f98057e1622015f814b8057e0f92015f84f88057e0702015f83aa8057e0f46015f80cc8057e12f2015f80da8057e0f06015f86c38057e13b2015f875e8057e02be079881c0c2fac07030be101c0c27240703065501c0c037401b50297836b80a5e0d8e0297813a80a5e1e4e029783b280a5e136a029783b080a5e135a029783ae80a5e0eb2029784c780a5e0eaa029786e380a5e17d60297800c82c9203e7011f00f9c0ebc03e7029700f9c1d9403e7076100f9c1d7403e7075900f9c2c6c03e7075500f9c07cc0703065505f040a5e0ede029784ec80a5e0f920297876780a5e13e2029783cc80a5e020e029786c680a5e033e029780d980a5e11660297874780a5e02860a8a80d2c391c034b033700d2c0914034b06c700d2c03dc034b0b0b00d2c0dac034b0f2d00d2c25cc034b03b100d2c3c7c034b06d700d2c09d4034b0f2700d2c2f24034b00ab00d2c066c034b06a300d2c2504034b067d00d2c3644034b001300d2c204c034b024900d2c0304034b00a700d2c047c034b01ad00d2c3ca4034b035700d2c331c034b075f00d2c1d6c034b075700d2c1b8c034b0eff00d2c31c4034b085500d2c1b94034b06e700d2c0e1c034b0b8f00d2c1bb4034b06f100d2c2dc4034b039900d2c1c3c034b071100d2c1a0c034b07c900d2c27c4034b038100d2c1f8c034b03bf00d2c2d44034b0eb700d2c0e6c034b03a700d2c0a5c034b086d00d2c3cd4034b03f100d2c1dbc034b0a9900d2c2764034b019300d2c0694083709cb03cc40fc60f9203f184f880fc60c8203f180cc80fc6142203f1840b80fc6122203f186c380fc60c760c5081dfc391c077f097301dfc1b5c077f06c701dfc09d4077f0f2701dfc0ec4077f06a301dfc3c7c077f0bc901dfc2504077f067d01dfc1b8c077f06e701dfc3cb4077f024501dfc02ac077f019b01dfc3644077f001301dfc204c077f024901dfc0304077f01ad01dfc1b94077f00f701dfc3bfc077f06ed01dfc1bc4077f0c7101dfc1c3c077f071101dfc0e04077f07e301dfc2e3c077f07c901dfc27c4077f085501dfc1a0c077f039901dfc2dc4077f038701dfc0cdc077f0b0b01dfc0dac077f00a701dfc047c077f0f2901dfc0d5c077f0cc701dfc1d7c077f075b01dfc1d5c077f098101dfc20ec077f092101dfc0a4c077f086d01dfc3cd4077f03bf01f8c066407e30a1101f8c069407e30d8701f8c3b3c07e30b4906284069607c601a5846480696151601a5854680696034a03f1800f8307a077f0e4701dfc25cc077f0cc701dfc1d7c077f06a301dfc1b1c077f027501dfc3c7c077f06d701dfc3c9c077f0bc901dfc2504077f035701dfc3ca4077f0f2d01dfc02ac077f03b101dfc19f4077f0d9101dfc004c077f081301dfc0924077f024501dfc066c077f00c101dfc06b4077f06e301dfc2dc4077f06e701dfc1b94077f00f701dfc3bfc077f06ed01dfc1bc4077f0c7101dfc1c3c077f071101dfc0e04077f07e301dfc2154077f068301dfc2604077f029301dfc21b4077f0f3501dfc2e3c077f07c901dfc27c4077f033701dfc2c2c077f036b01dfc029c077f011f01dfc1904077f039701dfc1dbc077f0a9901dfc2a6c077f03e301dfc195c077f09fb02c940e060dae0381843c80e0616d60381814a82602066f0e47019bc03dc066f0973019bc0ec4066f0f1f019bc1b5c066f06c7019bc09d4066f0f27019bc2f24066f0f2d019bc0914066f00ab019bc066c066f06a3019bc2504066f067d019bc3644066f0013019bc204c066f0249019bc0304066f0101019bc0cdc070306e301c0c3bfc07030c7101c0c2e3c070306ed01c0c1bc40703070f01c0c1c44070307c901c0c10c40703076f01c0c21e407030b6b01c0c0a541301) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x81d0019c1d540067075d0019c352c006707610019c1d94006707c90019c057c0067030d0019c338400670eab0019c00cc01ef00f700ccc09cc03330be100ccc0b0403330bb500ccc1f5c0333065500ccc0dfc033302a500ccc0d6c03330f0300ccc1dbc0861015f87238057e0156015f87968057e0336015f86638057e0ebe015f80538057e0f4a015f83aa8057e1a96015f84c88057e0eba015f840e8057e12e6015f81d88057e0d46015f83638057e04ea015f878f8057e0dae015f87938057e1792015f84a08057e0cfa015f86c88057e0026015f84098057e0492015f84d78057e048a015f80608057e035a015f87948057e06ae015f83718057e18de015f85c58057e14f2015f84178057e16e2) (ReplayFast.packedGroup 2 0x19c391c006709730019c0ec400670f1f0019c1b5c006706c70019c09d400670f270019c2f2400670f2d0019c0914006700ab0019c066c006706a30019c25040067067d0019c3644006700130019c204c006702490019c030400670f290019c0d5c00670cc70019c1d7c006700a70019c1e94006709af0019c26440067))))
def a5 : List (Nat × Nat) := [(25,0x1c00cc06082b4152041), (331,0x35707141fc0f007403381820ae05682a412005002780f8060020), (448,0x2e80270120080027810407c0380180080018008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c70009c331c0027075f0009c1d6c002707570009c3cb4002702450009c02ac002700130019c00cc018301990060c31cc01830e470060c3cb4018306a30060c1b1c018302750060c3c7c018309730060c1b5c01830f270060c2f24018309410060c02ac018303b10060c19f4018302450060c004c018300330060c04b40183019b0060c3644018308130060c0924018300c10065c0694019707e90065c19dc019708550065c03540197030d0065c032c022b01150090404b60d8e012d813a804b60332012d833e804b60d46012d8555804b61486012d8132804b619c2012d8152804b61b7e06e28090c391c024306a30090c09d402430f1f0090c25cc024306d70090c1b1c02430f270090c2f2402430f290090c3cb4024302450090c02ac024303b10090c066c024309410090c19f402430d910090c004c024308130090c0924024300c10090c00cc024301ad0090c06940243035b0090c0664024303570090c331c0243075f0090c1d6c024307570090c1fa4024306770090c21540243030d0090c0484025b0b110096406b612e601ad81d8806b60d8e01ad84a0806b60cfa01ad868a806b6141a01ad838e832ba034b0e4700d2c1a8c034b06c700d2c09d4034b0bc900d2c2504034b067d00d2c1b5c034b07d700d2c20cc034b027300d2c20ec034b0ce100d2c1b8c034b0eff00d2c0a541d6d0199812d82ed2025b02190096c0664025b06550096c036c025b00dd0096c037c025b012d00d2c2a2c034b081d00d2c3a74034b0ec705464066609ae01998268806660986019982638066608da0199871082a1a025b09c90096c22f4025b04f90096c00540add01158723804560242011584b9804560dae011583638045604ea0115879380456048a011580098045600660115878f804561792011583518045610860115838b80456075e011581d8804561e5a011584a0804560cfa0115805580456177a01158161804560336011586c880456102601158124804560182011584a780456199e011581398045613020115807b80456033201158065804560fae011581ad80456164e011581cd804560e3201158598804560432011587558045612320115806a80456059e011585af8045606da011587948045606ae01158663804560ebe011583ad804560eae011580d680456056a011581518045610c6011581c7804560676011585d78045606f2011580d280456022a012d80f9804b60caa012d806d804b604d2012d8070804b6025a020b845a8082e0c4604a080f9c131403e704d300f9c130403e704b500f9c11ac03e701b500f9c06441c6d01ad8723806b6024201ad84b9806b60dae01ad8363806b604ea01ad8793806b6048a01ad8009806b6006601ad878f806b6179201ad8351806b6108601ad838b806b6075e01ad81d8806b61e5a01ad84a0806b60cfa01ad8055806b6177a01ad8161806b6033601ad86c8806b6102601ad8124806b6018201ad84a7806b6199e01ad8139806b6130201ad807b806b6033201ad8065806b60fae01ad8348806b606b601ad8593806b6073601ad838c806b6166201ad810c806b601aa01ad8167806b616be01ad81b6806b61d5601ad8794806b606ae01ad8663806b60ebe01ad83ad806b60eae01ad8585806b618f201ad814e806b604b601ad81d3806b6067201ad81bc806b60e4e01ad81c8806b6034a01ad808a806b6035a01f3832a807ce098a01f38269807ce098201f38773807ce08d601f380da807ce03220e3680d6c09a4035b091100d6c04b4035b019102b440696151601a5840e80696152601a58546806960caa0e3a8090c391c024309730090c1b5c024306c70090c09d402430f270090c0914024300130090c00cc02430f1f0090c2f24024306a30090c210c024307170090c0ebc024303b10090c3cb4024309410090c19f4024300ab0090c2ef4024302c30090c066c02430d910090c204c024302490090c03040243094f0090c333c024302730090c2604024300f70090c0664024300cb0090c1f5c0243035b0090c2c9c0243039b0090c1c6402430b310090c0864024300d50090c3aac02430f290090c0d5c02430cc70090c1d7c0243075b0090c1d5c0243012100d2406661c8e019980198066612e6019981d8806660d46019983638066604ea0199878f806660dae01998793806661792019984a0806660cfa019986c880666002601998409806660492019980cd80666048a019981bf8066616260199812d82c2a024303af0090c04840333044300ccc10dc03330a9300ccc044c033306550134404860ede012184ec804860fee012181d780486022a01218631804860bce01218679804860aee0121826a8048613c201218096838ba022b09c9008ac0484022b019f00834032e1c8e00cb84b98032e0dae00cb83638032e04ea00cb87938032e048a00cb80098032e006600cb878f8032e179200cb83518032e108600cb838b8032e075e00cb81d88032e1e5a00cb84a08032e0cfa00cb80558032e177a00cb81618032e033600cb86c88032e102600cb81248032e018200cb84a78032e199e00cb81398032e130200cb807b8032e0e3200cb85988032e01aa00cb87948032e0196011580cc80456034a011580ff804560c0a011582f880456177e011582c48045608ae0115800c80456022a0b2480d2c1dbc034b060100d2c17bc034b045100d2c3b3c034b0115014b406661c8e019980658066612e60199836b806660d8e0199813a806661e4e0199812280666002601998019806661e3e019985e4806660d4601998421806660e2e019981d7806660762019987968066612820199833e806660156019985de806660586019980cd806661b22019984098066604920199806080666129e019986678066604e6019984c08066601ee0199838c8066616620199806a806661e52019980f88066603de01998226806660bda019983c1806660bfa0199808a806661d9e029680afc264402bf00a700afc3a6c0eb900f78723803de054a00f78678837ba014f05a90053c07fc0b55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xab8419802ae1b3e00ab834b802ae05ae00ab85cc802ae1a9200ab848b802ae015600c1815b803061ce200c1811b80306045a00c1853a82eba01570e470055c354c015707550055c1d640157075d0055c331c0157075f0055c1d6c015707570055c3504015700d10055c03240157036b0055c25cc015702c10055c0a9c015702ad0055c29d4015706bf0055c08fc015708630055c3a3418f900338723800ce12e6003381d8800ce0d4600338363800ce04ea0033878f800ce0dae00338793800ce1792003384a0800ce0cfa003386c8800ce002600338582800ce06d600338684800ce198e003383af800ce0eb6003383ab800ce18e60033869f800ce127a00338113800ce05ae0a468009c09d40027) (ReplayFast.packedGroup 2 0x2ae1c8e00ab8019802ae12e600ab81d8802ae0d4600ab8363802ae04ea00ab878f802ae0dae00ab8793802ae179200ab84a0802ae0cfa00ab86c8802ae002600ab8582802ae06d600ab8684802ae0f7200ab85b0802ae1aca00ab86dc802ae163a00ab81d7802ae058e00ab81cb802ae041200ab866f802ae199e00ab860c802ae1aae))))
def a6 : List (Nat × Nat) := [(9,0xcc06082b4152041), (25,0x1820ad0548278082021), (83,0x7f03e01e00b604081f8082036), (85,0x1820ad0548264082021), (123,0x10007f83f41dc0e407083501820bb), (175,0x3f81f00f007682d81600ad0548204082036), (204,0x4001c20c105d82e016009f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5807e80356135e00d584c8803561df200d5840e8035601aa01a386e38068e0eba01a3800c8068e1e320b24807ec320401fb0cc7007ec1d7c01fb0973007ec190401fb00fd00d1c357403470ef700d1c1d740347079b00d1c28d403470e4f00d1c1dac03470d8700d1c29fc03470e33054c403f6129200fd8663803f60ebe00fd84b9803f6075e00fd806d803f6034a00fd8073803f602ea00fd84b7803f6131e00fd83d1803f60eba00fd83aa803f60ec200fd8746803f617d600fd85f7803f60eca00fd855a803f61d1e00fd8398803f61a6600fd807e8328a025b0e470096c0ab4025b0cd90423401761c8e005d86408017604aa005d81ab80176198e005d83af8017612e6005d81d7801761132005d84a4801760582005d81538017614ea005d8065801760d7e005d811b801761092005d81c8801760346005d83208017601b6005d8073801760362005d80d280176120a005d80968017601a2005d83ae80176131e005d802e825ba034b00db00d2c05d4034b0c8300d2c12a4034b026900d2c23ac034b05fd00d2c05040ba1012d81d7804b6120a012d8068804b60eba012d83ac804b6131e012d83aa804b617d6012d800c804b2034703af00d1c26bc0347099100d1c20740347075d00d1c1d840347076500d1c1f24034709f100d1c035403470de100d1c03440347064b06c340356190600d582cc803560b2e00d58325809a201830e470060c3c7c018309730060c1b5c018306c70060c09d401830f270060c2f24018306a30060c004c01830d650060c36e4018303b10060c25040183067d0060c364401830e750060c0da4018300330060c1ee401830b610060c2c1401830b1d0060c0dc4018303af0060c0b1c018307370060c0e0c018303570060c0e5c01830c710060c215401830a0d0060c0e64018303090060c1c54018307110060c0d54018306770060c1a0c018309290060c0a8c018300ab0060c030401ab025b006ac2d1401ab0121006ac0e4401ab0cd9006ac063c01ab0b6d006a4063e104a0d74806ac086401ab0973006ac032c01ab00d500c7c06ec031f0c6500c7c320c031f018f00d1c066c0347059500d1c10e4034704a500d1c17dc034705cf00d1c323416ed019b80cd8068e087e01a382558068e09a601a382e98068e0c460b9e80cdc38140337048700cdc12740337019107124063e0be6018f82538063e1c0a05fc806ac25cc01ab03af006ac0354031f075d00c7c1d64031f098f00c7c1d54031f0beb00c7c3784031f001900c7c04b4031f010100c7c1834031f02010309404b617c2012d85f5804b60702012d8717804b6185e012d855a835ea01ab0761006ac1d9401ab07c9006ac045401a9012187238048610da0121845180486048e0cd0808ac0404022b076f0218403560ec200d583b2803560f9200d584f880356198e00d583af8035612e600d5806880356022a00d5806a804860f06012186c68048613b2012180c7804860fee012183cc8048613fe012185be804861216012180d98232201ab00d50090c284c02430d9b0702404560eb6011583ab8045617ce01158545804560eaa011586f081e8a01ab0cc7006ac1d7c01ab075b006ac1d5c01ab0973006ac27fc01ab0d43006ac2df401ab08c9006ac06c401ab0b3d006ac036c01ab0145006ac195417d100d183b0803460eca00d183e48034613e200d1851a80346189600d186c38034613fe00d183cc80346028200d185ab80346180600d1831d8299a01970cc70065c1d7c019709730065c031c019700d30065c357401970ef70065c321401970ef90065c1d7401970a350065c312c01970e490065c1d84019709ff0065c2d4c01970e4f0065c1d940197076b0065c1f2401970d870065c2a6401970e5f0065c1e64019701b50065c050401970a170065c235c019701ed0438403061c8e00c184b980306075e00c181d880306002600c18163803060d4600c183638030604ea00c1878f803060dae00c1879380306179200c184a0803060cfa00c186c8803060e6e00c1842a803060d0600c186b2803061b7200c1873a803060cee00c1849480306015600c1848c80306054600c18638803060e2200c1838a80306061200c181cc80306141a00c18019803060f7200c185b080306160a00c1858e8030606e200c181c18030606ae00c181cb8030606de00c181b980306198e00c183af80306176a00c1865b80306109600c186a380306075a00c181c88030619d200c1866c8030606ca00c181498030619a200c1844c803061ca200c1835f803061aae00c1818c8030616da00c181d08030606b600c180608032e1aba00cb877b8032e190a00cb877c8032e0eba00cb851a8032e1c9200cb87278032e0ed600cb86c38032e153200cb872f83142018302190060c0e24018303970060c030401970c830065c032c01a3075d0068c1d6401a307550068c2fac01a30be10068c22cc01a306550068c037401b500cb84d08032e072e00cb84b98032e076200cb81d78032e0ec200cb83c38032e0f2e00cb80788032e01e600cb83fb8032e142600cb851a8032e136600cb85188032e178200cb84ec8032e1c3e0e5c8060c086401830cc70060c1d7c0183075b0060c1d5c018309730060c0e04018307550060c2804018307590060c1e940183075d0060c1d84018307650060c1f24018309f10060c0304019700c90065c392401970d870065c2a64019701970628403261bc200c98483803261d3a00c9854980326034600c9832a822da018307610060c1d94018307c90060c25cc01830a130060c375c01830e550060c1e64018309ff0060c2d4c01830c4b0060c396c13bd00ab81298394a00670e470019c3c7c006709730019c1b5c006706c70019c09d400670f270019c2f24006706a30019c004c00670d650019c36e4006703b10019c2c14006707370019c25040067067d0019c364400670cc70019c1d7c0067075b0019c1d5c0067036b0019c3424006700330055c39d4015700ab0060c215401830d3b0060c19dc018306830060c394c1251) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3b1002ec1a8c00bb06c7002ec09d400bb0f1f002ec1b5c00bb0f27002ec2f2400bb0941002ec19f400bb0d91002ec0ebc00bb0013002ec0b1c00bb00c1002ec095400bb0d65002ec082400bb0ccf002ec1a5c00bb012d002ec337c00bb0833002ec0e6c00bb0d9f002ec355c00bb0c19002ec36e400bb0e75002ec00cc00bb07b9002ec2d8400bb0b05002ec2c7400bb0371002ec0e0c00bb0397002ec331c00bb075f002ec017401ab0d15006ac287c01ab00d3006ac357401ab0ef7006ac321401ab0ef9006ac1d7401ab079b006ac28d401ab0c4b006ac392401ab0761006ac27fc01ab0b53006ac393c01ab0765006ac1dac01ab07c9006ac3c8401ab0a99006ac1e6401ab0103006ac19b401ab0b57006ac2bfc1e15005d87238017612e6005d81d8801760d46005d83638017604ea005d878f801760dae005d8793801761792005d84a0801760cfa005d86c880176075e005d800980176058e005d80608017604aa005d86b2801760412005d8667801760d2e005d80968017619be005d86ab801761b3e005d85cc801761902005d84198017605ae005d81cd801761832005d81b1801761b72005d873a801760066005d83dc8017616c2005d858280176163a005d81b8801760e6e005d81c180176072e005d8663801760ebe005d848b801761132005d84a48017600ba00d5816080356073200d5833080356054e00d5842180356135a00d5853a8035606da00d5835f80356046e00d58424803560722) (ReplayFast.packedGroup 0 0xbb0e47002ec25cc00bb))))
def a7 : List (Nat × Nat) := [(25,0xc105682a4082021), (46,0x70030415a0a904f824008203e), (85,0x1820bb04f827412c08e), (96,0x30415a0a904f8260120041), (100,0x2e9027013009003881a00c204f02080f805e02a0100068018008), (101,0x3f81f00f0072038019c0c105b02b81200680330130082031), (104,0x32e87141f00f007002000e006802f013c09804101f00e0060020), (138,0x1bb41fc0f80780380102041), (144,0x1ec0de06c035018c0be05d827c12c08e), (150,0x3fc1a80c1050027c13408e), (199,0x7141ec0be05b829813e087), (205,0x3e019c0c8057027013009004001fc0e206803081780a004e01c00c0040008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5807e803560ec200d583b2803560f9200d584f88035601aa011783aa8045e0eb2011783d18045e0f4a011783cd8045e011a0117851a8045e1896011787248045e14fe0117854c8045e0f2e011785a98045e142e0117872f82bb201ab0e47006ac1b1c01ab06a3006ac09d401ab0f1f006ac25cc01ab06d7006ac3c9c01ab0bc9006ac250401ab0357006ac004c01ab0d65006ac0dc401ab0033006ac017401ab035d006ac084401ab03b1006ac2c1401ab067d006ac364401ab0cd3006ac0aec01ab02b5006ac098401ab0ced006ac367c01ab0da1006ac320401ab00cf006ac03f401ab00d3006ac088c01ab094d006ac306401ab026b006ac1ee401ab0b61006ac36e401ab0b1d006ac0ebc01ab02c7006ac1cdc01ab0383006ac331c01ab075f006ac2f9c01ab0bf1006ac2f8c01ab0935006ac010c01ab0049006ac05ac01ab00d5008bc3c3c022f09af008bc0234022f0a35008bc16a4022f059f008bc33d41cd900d581d78035601aa011783cd8045e006e011786138045e137a0117839c8045e1d260c64807ec1d7401fb0993007ec1d6401fb0991007ec18c401fb0755007ec3c3c01f900d1872380346018200d180678034612e600d181d780346076200d1800980346058e00d1813a803460dae00d186b2803460d4600d18363803461e3e00d1879380346179200d184a08034619da00d1834b8034616c200d1811180346128600d1816b803461b3e00d186d080346124a00d1843f8034619a200d18582803460cfa00d186c88034619a600d1813080346190200d1810880346123200d1813580346056a00d1815d8034606ba00d1802e80346006600d181b8803460e6e00d181ab803460f7200d1848b80346168a00d1835f8034606f200d1853880346065200d184518034606c200d180688045e0eba011784c98045e0eb2011783aa803f201a30e470068c3c7c01a309730068c1b5c01a306c70068c09d401a30f270068c1a8c01a303af0068c0ec401a300130068c0b1c01a30bc90068c250401a3067d0068c084401a30b050068c364401a30cd30068c098401a309190068c368401a309170068c1afc01a303790068c33b401a30d9f0068c29c401a307d10068c29dc01a303990068c033c01a300d30068c320401a302230068c253401a30c190068c09ac01a302b50068c0aec01a3035d0068c017401a300330068c1ee401a30b610068c359401a30db90068c2c7401a303710068c1cdc01a303830068c0d5c01a30cc70068c1d7c01a307610068c1d9401a307c90068c27c401a300d1008bc03f4022f0755008bc1e8c022f008d008bc28d4022f0c4b008bc361c022f09ff008bc1e5c022f0b53008bc1e64022f011700d1c39e403470dad0702403f617e200fd85f1803f61cd600fd801b803f6017200b4806ac1d8401ab0765006ac1f2401ab09f1006ac0ebc01ab0759006ac263c01ab0755006ac023401ab0e6b006ac28d401ab0c4b006ac29fc01ab016b006ac27fc01ab0797006ac2d4c01ab0e3f03cc403461c8e00d183b0803460eca00d183e48034613e200d1836b80346002600d186d0803460d4600d1813a803460d8e00d1878f8034612e600d1879380346179200d184a080346076200d18676803461b3e00d18582803460cfa00d186c88034619a600d1813080346190200d1811180346129a00d1860c8034604d600d1815a80346057600d181088034606ba00d1802e803460f7200d185b0803461aca00d186dc80346163a00d181c180346198e00d183af803460eb600d183ab803460f3600d183ac80346131e00d183aa80346011a00d185f38034617e200d182da80346146a00d182dd8034614fe00d182dc8034616a600d187488034616ae0e3c8060c391c018309730060c0ebc018303b10060c004c018302c70060c09d4018306d70060c3594018306a30060c1b1c01830f1f0060c3c9c01830bc90060c250401830ced0060c1a5c01830b610060c088c018309430060c0b5c01830d9f0060c3684018309250060c21fc01830cd10060c0e6c01830b050060c19f401830d910060c334c018302610060c3204018302110060c24640183094d0060c30640183026b0060c0174018300330060c1ee401830db90060c2c74018303710060c1cdc018303830060c0d5c018303970060c331c0183075f0060c1d6c018307570060c3454018309170060c252401830b450060c1afc018303790060c29c4018307d10060c0ca401830a770060c228c018303990060c0d8401830f2b0060c030401a3079b0068c1d6401a307550068c2f9c01a306490068c036c01a300df0735403060ec200c181d880306075e00c1806080346134200d18632803460f2e00d183c3803460fee00d1851580346145a00d1851780346175a00d1850980346146a00d180788034601e600d180978034613b200d185048034613a200d183df81e0a018309490060c3204018303af0060c3a34018300c10068c047401a100c1851a80306018200d585a983a4201a309050068c09a401a301af0068c192c01a306490068c1ff401a3046f0068c00dc151100c184a4803061cf200c183248034200bb0e47002ec25cc00bb03b1002ec004c00bb0b05002ec1a8c00bb06c7002ec09d400bb0f1f002ec1b5c00bb0f27002ec2f2400bb0941002ec19f400bb0d91002ec0174018302570669401761c8e005d84b9801760762005d800980176160a005d813a801760dae005d86b280176075e005d8163801760d46005d8363801761e3e005d8793801761792005d84a0801760cfa005d86c8801760182005d81048017604aa005d866f80176199e005d8419801760d2e005d816b8017600ba00d5867480356108e00d5815b8228200bb0e47002ec25cc00bb03b1002ec1a8c00bb06c7002ec09d400bb0f1f002ec1b5c00bb0f27002ec2f2400bb0941002ec19f400bb0d91002ec0ebc00bb0013002ec0b1c00bb00c1002ec095400bb0d65002ec082400bb0ccf002ec1a5c00bb012d002ec337c00bb0d57002ec306400bb005d006ac031c1cc5) (ReplayFast.packedGroup 3 0xd1837482472019f07110067c1c64108500c187238030612e600c181d880306002600c1836b80306044600c184a18030605ae00c181cd803061b4200c183518030604ea00c18363803061e3e00c1879380306179200c184a08030619da00c186cf80306160a00c1833e803061b2200c186698030604c200c18640803061aca00c1834b80306129a00c1860c80306056a00c1815d80306042200c181ae8030600ba00c18019803060f7200c185b0803061b7200c1858e8030606e200c181d780306058e00c181ab80306072e00c18663803060ebe00c184928030610fe00c1866880306018200cf80698033e019e00d1806880356143e00d5818580356064e00d5844080356110a00d581c5803560742))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d70060c3c9c01830bc90060c033c0183005d0060c1ee4018303b10060c004c01830b610060c25040183067d0060c364401830d650060c36e401830b050060c2c74018303af0060c0b1c01830da10060c334c018302230060c33b4018302bb0060c0ad40183026b0060c367c0183094d0060c034401830c470060c2c3c018100d1865c8034610f2) (ReplayFast.packedGroup 0 0x1830e470060c1b1c018306a30060c09d401830f1f0060c25cc0183))))
def a8 : List (Nat × Nat) := [(46,0xc105682a413e041), (96,0xc105682a4122041), (103,0x1ee0e705c02c01520a4), (104,0x10007f83f01ec0ee075035017c0ba)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x735008bc0864022f0b6d008bc045c034b01a500d6c3574035b0ef700d6c3214035b0ef900d6c1d74035b0a3500d6c3924035b076100d6c393c035b076500d6c1dac035b0ecf00d6c361c035b0a9900d6c397c035b01b5073040696043201a581d78069600f601a583d280696135e01a583aa806961e6e01a585f38069617c201a582f0806960b3201a582cd806961c16058e803dc1d6c00f70757003dc057c00f70755003dc1d6400f707a3003dc1d7400f7007b00d2c2a2c034b0a8900d2c2a14034b001500d2c1954034b0e2f00d2c036c034b0f1900d2c039c034b0c6500d2c129c034b01910460401ee1c8e007b80d2801ee1526007b8543801ee1a8a007b800a801ee1182007b803d82aea034b065500d2c188c034b00db00d2c0374034b00df00d2c07a4034b0ec700d2c2a34034b01a300d2c3784034b0c6500d2c13ec034b019100d2c06d411ad01a3851a8068e1afe01a38607813e202bf0be100afc3c3c02bf065500afc39ac02bf00df006d4045e1c8e0117810c8045e1606011786d48045e1872011783b58045e146a011787678045e1c9e011784cc8045e0eba011783ac8045e1322011783aa8045e17d6011785f38045e17c2011785f18045e1e1e0117800b8045e0c460baa8065c391c019709730065c0ebc019703b10065c004c019702c70065c1b5c019706c70065c09d401970f270065c3c7c01970bc90065c1a8c019709410065c19f4019707b90065c1cdc01970b610065c364401970d650065c36e401970b050065c2c740197005d0065c033c019700c10065c346c019700d50065c367c01970ccf0065c253c0197030b0065c245c019703990065c1a0c019702090065c0b0401970bdf0065c00cc019703710065c329c019703830065c0d5c019703970065c0dbc019703730065c331c0197075f0065c032c022f0e45008bc385c022f0919008bc3344022f0735008bc0e24022f08a3008bc0864022f0b13008bc0e2c022f01a3008bc057c022f0833008bc0d6c022f011700d2c2c0c034b0da900d2c30e4034b076b00d2c27c4034b0a3500d2c3b3c034b0e4f00d2c2664034b09fd00d2c1d74034b075900d2c2644034b075500d2c2fac034b0be700d2c2f8c034b07c505754045e16260117810c8045e022e01a5807e806960f4a01a583aa8069617ce01a5849a82f8201fb075b007ec1d5c01fb01a5007ec2a3401fb0c93007e406960eb601a583ab8069612d601a585f380696151601a5854280696140201a5832a80696002a01a5806d8069601ba08bc80d1c2c4c03470cc700d1c1d7c0347097300d1c034c03470d5d00d1c3bdc03470c8500d1c3c1c03470ef900d1c1d7403470a3500d1c312c03470e4900d1c1d8403470e4f00d1c3c2c0347076500d1c1dac0347016500d1c3b3c03470d8700d1c2a6403470e5f00d1c06d41cc1015f85898057e0432015f83ad8057e0eae015f80af8068e17d601a385458068e151a01a3840e8068e0eaa01a384b58068e0eb201a3808b8068e0eba01a385228068e1d36045080afc391c02bf039b00afc068c02bf0b0300afc36a402bf0c3900afc057c034b076b00d2c28d4034b0ecf00d2c393c034b099900d2c2e44034b075d00d2c1d64034b075500d2c2f9c034b0be100d2c2f8c034b062307044068e162601a3810c8068e022e01a380d1806960f4a01a583aa8069617ce01a5849a82f820347075b00d1c1d5c034700fd00d1c18e40347063f00d1c324c034700db00d1c25ac034701b100d1c072c034708df00d1c12cc034704af00d1c283c095500fd83ad803f60eae00fd807e8068e0eaa01a383ac8068e0f4601a383ae8068e117601a385448068e150a01a3800a8068e0caa01a387178068e01b601a3878c8068e01ce01a386328068e094e01a380c882302022f00df008bc0704022f00db008bc18ec022f0657008bc1954022f08df026c403f617ce00fd85f0803f61e1e00fd847c803f60caa00fd806f8036a01970e470065c3c7c019709730065c1b5c019706c70065c09d401970f270065c2f24019706a30065c0ec4019709410065c19f4019700130065c1ee4019707370065c0ebc019702c70065c2d8401970d910065c359401970db90065c2c1401970b1d0065c0174019700cf0065c030401970d1b0065c035401970d9f0065c333c0197094f0065c0c2c019703990065c1a0c019702090065c0b0401970bdf0065c00cc019703710065c0e0c019703570065c0e5c01970cc70065c1d7c019708530065c252401970b450065c24f4019702270065c228c0197039b0065c0b5c01970cd10065c090c0197087f0065c280c019703a70065c0d7c01970ebf0065c0864019700cb007ec2c4c01fb00fd008bc1d74022f0759008bc263c022f0991008bc1d54022f0beb008bc2f9c022f0be3008bc045c03470af100d1c320c03470ab500d1c092c0c1100fd8723803f6162600fd810c803f619a200fd81c6803f6129200fd83b0803f60eca00fd83e4803f613e200fd807e8068e0eaa01a385f58068e17ce01a385f18068e034201a3845d8068e1d8e01a387438068e1b6205a080d0c037c034301a100d1c036c0347065700d1c29fc03470aad0395403f60ec200fd83b2803f60f9200fd84f8803f6162600fd810c803f6129200fd83ad803f60eae00fd83d1803f60f4a00fd807e8068e022e01a3851a8068e189601a386c38068e14fe01a3854c8068e13fe01a383cb8068e0f3201a380a083852022f03af008bc3784022f0aad008bc3194022f0269008bc041c022f0191008bc195c022f01ab008bc31dc118100fd83b0803f60eca00fd83e4803f6151600fd8546803f61d8e00fd806f803f6034200fd806d803f618ce00fd832b803f60fee00fd83cc803f61e1600fd8227803f6088200fd85be82b7a01ab0e47006ac1b5c01ab06c7006ac09d401ab02c1006ac359401ab06a3006ac2d8401ab067d006ac24a401ab0d69006ac249401ab0677006ac1a5c01ab02d7006ac215401ab0749006ac08e401ab0241006ac311c01ab08a3006ac21fc19a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd586ae803561dee00d58642803561e0e00d583ae80356146a00d58625803561c9200d58727803561e1600d583b58035602ca00d586c380356153200d5872f8314201970e470065c1b5c019706c70065c09d4019702c10065c25cc019703b10065c004c01970b050065c3c7c01970f270065c2f24019706a30065c359401970db90065c2f7c019709410065c19f401970d910065c346c019700c10065c033c0197005d0065c00cc019707b90065c2d8401970b1d0065c0dc4019703af0065c0b1c019707370065c0d5c019703970065c331c0197075f0065c035401970d9f0065c333c0197094f0065c0824019703990065c0c2c019709170065c032c022f0391008bc311c022f0e45008bc2464022f) (ReplayFast.packedGroup 2 0x7ec03f4022f0457008bc184c022f0de102c4403f603e200fd80b38141200f70853003dc1d6c00f70757003dc01ec01fb0391007ec227c01fb038b007ec03f4022f00df008bc0704022f00db008bc237c022f0655008bc136c022f04d3008bc059c150d00d58663803560ebe00d584b98035601a6))))
def a9 : List (Nat × Nat) := [(61,0x31b07142000fe07c03c01d80dc06803381900bb057028413c09c04c0240100074034010407c03801b80c005802a0140080018008), (101,0x8003f81f80c105f02b4152041), (106,0xfe07c03c01c80ce06082b813c09003a01a00cc05602080f806e031), (126,0x3f81f00f0057027812008103c017c09e04101f00a8040008), (175,0x2e80278138098040010407c03801b80c0040008), (208,0x39f84641f80f0070033819008003601a008203e01c00c0040011), (209,0x32e87142200f006702780e00300100078022008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd65000dc36e4003703b1000dc25040037067d000dc364400370d1b000dc01ec003700cf000dc331c0037075f000dc0d5c00370737000dc0dc4003707b9000dc2d8400370b05000dc2c7400370033000dc0174003700c1000dc2f7c003703af000dc0b1c00370851000dc33c400370cb9000dc0e24003706f9000dc1bcc00370bd1000dc033400370825000dc2de400370391000dc0e5c0037075b000dc1d5c003700d5000dc006c003b0a8d000ec2f8c003b0755000ec1d64003b075d000ec1d84003b0765000ec1f24003b09f1000ec0074014304fb0050c37841b0d001d85f1800760eaa001d83ac800760eba001d800e802861bc200a180d1802860a0200a182788028602d20dc4800ec2f8c003b0755000ec1d64003b075d000ec1d84003b03b1000ec0ebc003b0c83000ec13dc003b04f9000ec13bc003b0797000ec3894003b018b000ec03cc1461001b87238006e1e3e001b84b98006e0dae001b83638006e04ea001b87938006e1792001b81cb8006e0d46001b83dc8006e0762001b80098006e16c2001b84a08006e0cfa001b86c88006e1aca001b86dc8006e160a001b858e8006e0066001b802e8006e0182001b868d8006e17be001b80678006e00f6001b84288006e0722001b81d78006e058e001b86788006e1972001b81c48006e0de6001b85e88006e01aa001b839b8006e0142001b800f8006e0036001d800a80076003a00fd8641803f6087200fd821d803f6087e00fd81f6803f6077600fd821e803f6085200fd8712803f6031600fd807a803f601e607ae8050c391c01430f1f0050c25cc014306d70050c1b1c014302750050c3c9c01430bc90050c0e5c014306a30050c1ee4014303b10050c004c01430b610050c25040143067d0050c364401430d650050c36e401430b050050c2c74014300330050c0174014300c10050c346c01430bdf0050c033c0143007b0050c2144014303910050c0ebc014302c70050c33c401430cb90050c0e24014306f30050c2f44014300d50050c331c0143075f0050c0d5c014307370050c0dc4014306f90050c0334014308250050c2de4014302c10050c0e0c0143010f0050c06ec01430c830050c0444014300a1007ec22fc01fb0439007ec03f4020500a1832080286006600a1813a802860dae00a18009802861aca00a181b88028601ba00a180238028600ea00a180df8028601b600a1846980286118600a1831d8028606da00a180508059614ee016581cc82372022309990088c1f24022303b10088c0ebc022307830088c17dc022305d30088c17f40223043f0088c395c022300f30088c298c0223081f0088c01d41181010f81ab8043e12e6010f81d78043e021e011180b280446089a0111821580446088e011182398044603260111807e80446165a011180888230202cb03b100b2c19f402cb035700b2c0ebc02cb0de100b2c059402cf0d8b00b3c176c02cf03e100b3c37ac02cf00f500b3c12bc02cf002f00b3c08240ea1010f83208043e12e6010f80878059e1bc20167851a8059e0ece016780b28059e0402016786f58059e156a016787178059e1a4a0167845f8059e0eaa016780b48059e0eb2016786e28059e0f0e075c80b2c312c02cb03b100b2c0ebc02cb079900b2c35ec02cb05d900b2c03d402cb00f100b2c046c02cb0b2900b2c011c117d010f87238043e12e6010f85f58043e0eaa010f83ac8043e0eba010f83b08043e0eca010f83e48043e021e01658509805961aee016583cc80596088a016583bf83aba021f09730087c0804021f00fd0087c040c021f0b1f02e54040e0402010385f58040e0eaa010383ac8040e0eba0103850a8040e198e010383af8040e0eb6010383ab8040e12e6010384758040e0282010380a18040e07d6010384ff8040e1516010385eb8040e1a660103840d81e5201fb0641007ec331c01fb075f007ec1d6c01fb0757007ec05d401fb016f007ec2d3c01fb0abb007ec2a4c01fb025f054540356198e00d583af8035612e600d58069803561aba00d5877b80356190a00d5878380356011600d583ae80356146a00d58625803561c9200d5800f80356088a00d58226803560b9600d5878580356032e00d5875980356020600d580bb8043a019b08510066c0e44019b00cb0066c2de4019b07a50066c26bc019b07550066c2f8c019b0ba70066c3be4019b081d0066c033401ab0c83006ac165401ab0599006ac163c01ab08bf006ac05a41b8900cd84c8803360eba00cd840e803360bc200cd86f080336117e00cd851a80336189600cd82cf803360b4e00cd80b4803361d620f0a8065c391c019707d10609401ee1c8e007b836b801ee0d8e007b813a801ee0582007b84b9801ee0762007b8009801ee160a007b878f801ee1e4e007b85e4801ee0d46007b86b2801ee1b72007b85ef801ee1282007b833e801ee1b22007b868d801ee0182007b8067801ee00ba007b8019801ee0f72007b85b0801ee163a007b81b8801ee075e007b8163801ee194e007b839b801ee06ae007b81cb801ee06de007b81b9801ee198e007b83af801ee0196007b81d4801ee1b76007b86ab801ee0632007b81ad801ee19be007b816c801ee1ad2007b8137801ee129e007b8104801ee0d06007b8455801ee1062007b81cc801ee0616007b8357801ee0742007b8198801ee18a6007b8668801ee0432007b8589801ee0712007b803d803360f4a00cd84d7803361df200cd840e803360eaa00cd85f0803360caa00cd878180336022e00cd80538033603de0164803dc331c00f7075f003dc25cc00f700d5003dc01ec019b00cd007ec045c01fb00fd00b3c059402cf01ff00b3c07bc02cf045100b3c12c402cf05df00b3c35840a11016580b28059e03e20167822b8059e1bc2058880b2c0ec402cb03af00b2c141402cb044d00b2c362c02cb05db00b2c135c02cb04af00b2c046c02cb00f507164045e1332011786328045e0f92011780f88045e03de011786c3827c201fb00fd008bc07fc022f01ef008bc1dbc022f0509008bc3b440f89) (ReplayFast.packedGroup 3 0xa180a080286188200a18334831fa008f0e470023c0174008f0be30023c0304008f0beb0023c1d74008f00330023c004c008f09730023c0ec4008f06a30023c1b1c008f02750023c3c7c008f06d70023c3c9c008f0bc90023c2504008f067d0023c0d5c008f0cc70023c3c64008f00170023c22fc008f00470050c275c01430e350050c3c3c0143079b0050c082401430d9f066740076131e001d83ae800760ec2001d83b2800760f92001d8663800760ebe001d83d1800760eaa001d8320800760f06001d82bd800760ae6001d82188007607c2001d855a80076002e001d87178341200370e47000dc3c7c00370973000dc1b5c003706c7000dc09d400370f27000dc2f24003706a3000dc004c0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d878f8007612e6001d836b800761e4e001d85e4800760f72001d81d8800760026001d85b0800761282001d833e800761b22001d86b2800761b72001d858280076163a001d839b8007606ae001d81cb80076075e001d800e8011e008e00a18641802860ada00a183cb802860ade00a182b8802860ac200a183fb802861c4a00a180be8028601e6) (ReplayFast.packedGroup 1 0x1d87238007600ba001d8663800760ebe001d83d1800760eaa001d85f1800760182001d85f580076131e001d83ae800760ec2001d8019800760d8e001d83518007604ea))))
def a10 : List (Nat × Nat) := [(13,0x4001820be05682a408202f), (14,0x3e01e00e006b830415c0ad05482840bc04101f00dc06002e), (61,0x4001fc0c105f02b4152041), (101,0x7b03a81c80be05b82a412c036), (102,0x6360e284001fe0f807b03c01dc0ea072038019c0c805f02b815209e04b02400ac04101b00a8040008), (106,0x3e01e00e0067030415c09e04801980bc05602080c405e020), (136,0xe283e01e00e0067032012007802700f806002f015008001c008), (139,0x1c507f03e01e00ce050820409c041)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b007ec177c01fb05db007ec35cc01fb064b007ec039c01b500d5806e8035600ea00d5806d803561ae600d583258184a019b076d0066c033401ab0de1006ac185401ab0ecf006ac35cc01ab0b91006ac01d4117d00cd83b68033613b200cd83fb803360c0e00cd82ff803360baa00cd830180336178600cd80998033602fa00cd846080336035608c88064c1d84019307650064c1f24019309f10064c3c6401930de10064c22fc01930e490064c2a640193007504bd4030e1c8e00c380238030e006600c3813a8030e1e3e00c384b98030e0dae00c383638030e1e4e00c385e48030e002600c381d88030e160a00c383518030e1aca00c386dc8030e005e00c3800d8030e128200c3833e8030e070600c381d78030e058e00c383dc8030e16c200c386c88030e163a00c3802e8030e019e00c380608030e1a3600c3800e8030e006200c381d68030e06e200c3839b8030e06ae00c386638030e0ebe00c383ad8030e0eae00c385468030e17c600c383aa8030e0eb200c383d18030e0eba00c380618032600f600c98050803260cae00c981a680326019200cd83d2803360c8200cd806d8033601ba00cd80e580336034600cd86f08033609fe00cd827780336153a04fa8064c391c0193001b0064c25cc019306a30064c1b1c019302750064c3c7c019306d70064c3c9c01930bc90064c2504019303570064c004c019307370064c3594019303710064c1ee4019303b10064c2d840193067d0064c364401930db90064c2c1401930b1d0064c00cc0193005d0064c00bc019303830064c0ebc019302c70064c033c019300c10064c346c0193001d0064c00c4019300470064c331c0193075f0064c1d6c019307570064c2a3401930be30064c1d54019307a30064c030c019300a10064c0d340193007b0064c1d640193075d0064c0aec019303ad0064c2094019307d10064c3314019300cb0064c1ab4019306a90064c3cbc019302310064c2acc0193079b0064c08ec01930d0b0064c2a1c019308590064c0e44019300c70064c3c6401930de10064c0064019305050064c192c1c5d00c785f18031e0eaa00c783ac8031e0eba00c783b08031e09fe00c7827d8031e0c960bb28061c391c0187075f0061c1e8c018707590061c030c018f0b690063c1e6c018f07d10063c1aa4198900a1803d802860cae00a180508031e1bc200c7827b8031e09de00c7827d8031e028200c786618031e03960bf48050c2f8c014307550050c1d640143075d0050c1414014301a30050c1404014300dd05fa401ee09fa007b86f08141a008f0e470023c00cc008f02750023c3c7c008f09730023c1b5c008f06c70023c3c9c008f0bc90023c004c008f03b10023c2c14008f06a30023c3594008f0db90023c00bc008f001b0023c2504008f067d0023c0e0c008f03af0023c0b1c008f07b90023c2d84008f0d910023c2c74008f005d0023c033c008f00c10023c346c008f001d0023c00c4008f03ad0023c0dc4008f07370023c0d5c008f036f0023c0dcc008f0cc70023c1d7c008f075b0023c1d5c008f03a90023c36ec008f0d570023c0c64008f03490023c0d44008f035b0023c337c008f02d90023c35a4008f0c470023c09bc008f094f0023c0824008f06830023c0e64008f0b450023c228c008f0cd10023c0cc4008f087f0023c0d94008f02930023c314c008f0b130023c0864008f0047003dc2a3400f70a87003dc19541e0900478023801ee1906007b803d802860fee00a185098028613b200a183b78028602c600a180cd828d200f70797003dc25fc00f70761003dc3cdc00f7075d003dc1d640ea9004783ad8011e0eae004781c08011e0eaa004785008011e0eb2004786ee8011e0eba004783b78011e0ec2004784ec8011e0eca004783e48011e1d9e0047806481e620063034f068a400761c8e001d81d6800761792001d81cb80076198e001d83af8007612e6001d81d780076018e001d86ae800761dee001d878380076003a00318642800c60eba0031851a800c6189600318724800c60696003181a7800c606a6003183b0800c61c9e003184ff800c616a6003183b2800c60ed6003185ce800c60f920031854c800c61cbe0031853f800c60f32003180e8800c611aa003180f5838fa005f03130017c0c2410d1001d8723800761aba001d83ae800760ec2001d83b2800760f92001d84f880076198e001d83af800761e0e001d877b80076018e001d81d6800761792001d81cb8007612e6001d864280076146a001d8625800761c92001d86c38007613fe001d85ba8007616a6001d868c80076173a001d800e800be069a002f81a8800be1532002f872f800be14fe002f80e8800be11aa002f80f2800be03da002f8469800be153a002f81b0800be01960ef8800ec391c003b0c85000ec331c003b075f000ec3bdc003b0c4b000ec3c1c003b0d5d000ec1d74003b0761000ec1d94003b0973000ec28d4003b0b53000ec2e74003b0b75000ec3464003b07c9000ec27c4003b0d87000ec031c003b0bc9000ec0e5c003b03af000ec1e64003b0b57000ec0504003b0b17000ec05bc003b08d3000ec0d84003b001d0017c00bc006300310023c0354008f0f0b0023c33f41dd1001d806583be200370e47000dc3c7c00370973000dc1b5c003706c7000dc09d400370f27000dc2f24003706a3000dc004c00370d65000dc36e4003703b1000dc25040037067d000dc364400370d1b000dc0304003700cf000dc017400370033000dc1ee400370b61000dc2c1400370b1d000dc0dc4003703af000dc0b1c00370737000dc0d5c00370cc7000dc1d7c00370bdf000dc0b040037007b000dc214400370cb9000dc0e4400370cf1000dc1bcc00370389000dc1be400370bd1000dc033400370825000dc2de40037001b000ec263c003b07a3000ec1d74003b0755000ec2fac003b0be3000ec0074008f00d30023c3bdc008f0c850023c312c008f05790023c1604008f05630023c3c64008f00170023c3c2c008f0d610023c0504008f07450023c00e41a09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x103872c8040e1632010380cb82caa01ab00d50081c3784020700fd0081c22fc020700dd0081c01d4020700db0081c23040207064b0081c065c02070d87072c403f6156a00fd808d8176201ab0c83006ac044401ab08bf006ac192c01ab00dd006d40336002a00cd81d880336075e00cd8066803560cae00d5806a803f601fa010380818043e1182010f85e08043e0322010f80798175a020700e70081c01d4020700db0081c22fc0207064b0081c04cc0ba500fd84cc803f60f9200fd83b4803f60cae00fd8625803f60c0200fd82fe803f60a2600fd82fd803f608ca00fd82e8803f60c9600fd8078803f601e600fd806d803f6141600fd86e3803f603d20a6c806ac378401ab00d5007ec22fc01fb) (ReplayFast.packedGroup 2 0x81c00c4020703ad0081c25cc020700150081c03340207034d0081c0354020706350081c18ec020706570081c040c021f0c830087c0444021f05f90087c17fc021f05d50087c22fc021f01bf05614040e0eda010381d88040e075e010386f08040e0bba0103853f8040e0c16010387688040e01e2))))
def a11 : List (Nat × Nat) := [(13,0x2000c105f02b4152041), (14,0x2020f607803a81c80d4067030417c0ae05482781200840260104062020), (23,0x7883b81ce0d006682c015a0a9), (24,0x4041f20f00608104060020), (35,0x1fa0c105f02b4152041), (61,0x7e03c019c09e03e00f805e02a0100078022008), (80,0x1c507e03e01e00e0067032013c04101f00c005e02a0100078022008), (97,0x1820be05682a408201e), (99,0x1fc0f806702780fa05e027011408203b01800bc04001e), (100,0xcba1c507f03c00cc04f01f00c005e02a010004401c008), (102,0x7141fc0fc07c03c019c0c805702000cc04101f00c005e02a010007c022008), (106,0x7141f00f00700338190090040019808203e01e00c005e02a010004401c008), (126,0x78038019c0c8038014409e011), (129,0x2020fc07803381900c105702400cc04101f00c005e02a010007c022008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1580238005600260015878f800561ad20015818c80056018200158351800560d8e0015813a8005612e60015836b800561e4e001585e48005612820015839b8005607620015833e800561aca00158494800560cee0015842a800560d2e0015816b800560e9e0015864080056002e0015853a8005600360015815a80056056e001581bf80056160a001586dc80056005e00158019800560f72001585b0800561b220015858e8005606e2001581d780056058e001581ab80056072e00158663800560ebe001583ad800560eae0015848b80056175e0015811f8005610c60015800a801d617d600758549801d6103a007583aa801d60c82007583ac801d60f360075801b801d6016a0075805d801d601d60075805e801d60e9a0075803a8030e01b600c3877b8030e190a00c3868c8030e17360444803ac11cc00eb01bb003ac346400eb0b9b02224005612e60015804580056002a0075806a801d60376007586f0801d601fa0075845f801d600ea00c384608030e032e00c3872c8030e14fe00c380fc8361a008f0e470023c004c008f0f1f0023c35a4008f03190023c0304008f06a30023c1b1c008f02750023c25cc008f06d70023c3c9c008f0bc90023c2504008f07370023c0ec4008f067d0023c3594008f09290023c19dc008f08550023c1a5c008f02d70023c1d3c008f0c810023c005c008f0a750023c006c008f02b50023c0adc008f037f0023c2c14008f0db90023c00bc008f00330023c1ee4008f0b610023c3644008f0b1d0023c0dc4008f03af0023c0b1c008f03570023c0e5c008f0cc70023c0074008f00b70023c022c008f0d150023c245c008f0baf0023c08fc008f08630023402de17d600b7840e802de0eaa00b78318802de0f3607588023c25cc008f008b0023c0054008f00d50023c3c4c008f01bb0023c18c4008f0de10023c16f4008f01f902dd400760ebe001d84c780076135e001d831881e6a002f0e47000bc006c002f0275000bc3c7c002f0973000bc1b5c002f06c7000bc3c9c002f0bc9000bc004c002f03b1000bc2c14002f06a3000bc3594002f0db9000bc00bc002f00c1000bc033c002f0033000bc1ee4002f0b61000bc2504002f067d000bc3644002f0b1d000bc0dc4002f03af000bc0b1c002f0737000bc0d5c002f0397000bc0dbc002f0373000bc1f44002f0a1f000bc0a7c002f0a77000bc24a4002f0d69000bc0e64002f0677000bc1a5c002f039b000bc0c64002f02d7000bc2154002f0917000bc1d3c002f0017000ec0de4003b0b4b000ec08dc18a5001787238005e053e001786408005e0552001784b98005e104a001781bf8005e198e001783af8005e0762001781d78005e003a001780238005e131e001785ff8005e199a001783ae8005e17c2001783b08005e006e001783b28005e016a001783e48005e017a0017805b8005e13e2001785818005e002e00c386428043a002f098f000bc1d74002f00170061c3c6401870dfd0061c22fc01870ef702c24011e1c8e004780458011e002a004780668011e16060047861c8011e1b520047872c8011e1d9e0047832f8011e1332004785c88011e135a004786e38011e117e0047803a82302003b075f000ec1d6c003b0757000ec2fac003b0a93000ec1d54003b0ccd000ec1d64003b075d000ec1e6c003b0761000ec00dc003b0765000ec02d4003b00bb000ec02f4003b01af000ec309c003b0c67000ec1fdc003b0797000ec007c003b0b9d04684006e1c8e001b83638006e0d46001b813a8006e1e3e001b84b98006e0dae001b87938006e1792001b80678006e00ba001b80098006e1aca001b86dc8006e0762001b84a08006e0cfa001b86c88006e198e001b83af8006e1a36001b80618006e0036001d85b2800761e36001d83e8800760d520cc4800dc391c003700c3000dc011c00370033000dc09d400370f1f000dc25cc003706d7000dc1b1c00370f27000dc2f2400370013000dc0ec400370b05000dc1a8c00370d65000dc36e40037002f000dc006c003b0941000ec19f4003b0383000ec0ebc003b02c7000ec1ee4003b0b61000ec3644003b0b1d000ec0174003b00cf000ec0304003b0d1b000ec007401bb0031006ec0eb401bb0371006ec1cdc01bb0397006ec331c01bb075f006ec037401e30beb0078c1d5401e307590078c1e8c01e3075d0078c1d8401e301030078c1e5c01e3043b0078c10fc01e304290078c110401e307f70078c28bc01e3064b0078c05f401e300f1008dc195c02370a25008dc332401b5010385f58040e0eaa010383ac8040e0eba010383b08040e0eca010383e48040e13e20103800f8040e0206011b853f8046e1c92011b86c38046e0cae011b80cb8046e0c96011b84608046e01ce00da8081c2fac020707550081c1d640207075d0081c1d84020707650081c064c020708c10081c039c020701ab0081c040c02370657008dc036c0237064b008dc1e0c02370aef02154040e085a010386118115201bb0e47006ec030c01bb0047006ec00cc01bb0275006ec3c7c01bb0973006ec1b5c01bb06c7006ec3c9c01bb0bc9006ec004c01bb03b1006ec2c1401bb06a3006ec359401bb0db9006ec00bc01bb001b006ec250401bb067d006ec0e0c01bb03af006ec0b1c01bb07b9006ec2d8401bb0d91006ec2c7401bb005d006ec033c01bb00c1006ec346c01bb001d006ec00c401bb03ad006ec0dc401bb0737006ec0d5c01bb0397006ec331c01bb075f006ec040c01bb098f006ec1e8c01bb075d006ec1d5401bb010f006ec005c01bb0f19006ec22fc01bb00dd008dc067c02370111008dc192c023700db008dc38bc02370657008dc2f8402370583008dc159c0237093d008dc05f40237039b039540446131e011183ae804460ec2011183b2804460f92011184f8804460f06011186c3804460aca011185778161a021f098f0087c1d74021f07610087c15d4021f07970087c15bc021f05730087c1584021f06570087c1fdc021f0a2f0087c05f4021f064b0087c03c4021f0a250087c332401b5) (ReplayFast.packedGroup 4 0x561c8e0015800b800560036001581bf8005604ea0015878f8005612e60015836b800560d8e001587938005617920015800980056076200158582800560d46001586b2800561b7200158017800560182001580198005606e20015839b8005612820015833e80056198e001583af80056075e00158494800561ad2001581ac800560cee0015834b8005606320015816b8005610aa001583a78005619020015802380056002a007584c7801d60f46007584d7801d60f36007583aa801d60c82007585f5801d617c20075801b801d6016a0075805d801d601d60075805e801d60e9a00758413801d60fce0075867e801d614920a82800ac391c002b00c1000ac1a8c002b06c7000ac09d4002b0f1f000ac25cc002b06d7000ac3c9c002b0bc9000ac2504002b0013000ac1cdc002b03b1000ac19f4002b0d65000ac24a4002b0677000ac2154002b0697000ac35a4002b02d7000ac1d3c002b0319000ac0174002b0017000ac006c002b08a5000ac0ad4002b02b7000ac2c14002b0db9000ac00bc002b0033000ac0ebc002b02c7000ac0e5c002b0cc7000ac1d7c002b075b000ac1d5c002b0015003ac345400eb030b003ac2d0c00eb0ded003ac328400eb00d3003ac357400eb0ef7003ac022c00eb038b003ac1d7400eb079b003ac113c00eb0445003ac392400eb0a93003ac00dc00eb01d3003ac058400eb0d55062f400561c8e))
def a12 : List (Nat × Nat) := [(10,0x3041740ae05682a408201f), (13,0xc105f02b4152041), (14,0xcbc0ba05b02b806602e), (91,0xcbc0ba05b0240066010), (136,0x5c01f80f8078032015c08003c013c06002e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90459402e6110e00b9835a82202016b075d005ac2654016b0759005ac1d5417dd00b381ae802ce1e3200b38556802ce0e6e033e803ac10c400eb0783003ac080400eb01ff003ac312c0f31005d83d980176197a005d8374801760dfe005d85258017605ce005d8424801760d1a07468023c2a24008f0c930023c2f54008f08b90023c1d4c1a1d00338723800ce1a1600338168800ce05a600338180800ce05ce0033837a8294a00370e47000dc006c006701fb0019c07fc006707850019c185c0f01001b853f8006e03f20d86800cc391c003302d3000cc305400330cc1000cc1bdc003306fb06684005e1c8e001781ce8005e179a001783f981e8a002b0973000ac0ec4002b0013000ac0054002f02d9000bc0b5c1065001587238005612e6001581d8800560d46001583638005604ea0015878f800560dae00158793800561792001584a0800560cfa001586c8800560026001586b2800561b720015800a8005e1b3a001780678005e00360017815b8005e1dde001781388005e199e001781048005e0432001783418005e06aa001781d78005e058e0017815a8005e002e0019853a800660556001981ba8006606fe0019858280066005e001980608006600ba00198019800660f72001985b080066163a001981b8800660e6e001981ab80066072e001981b78006606e600198663800660ebe001983ad800660eae001983f680066188e001985a280066114600198668800660032004784198011e127a004781ad8011e1232004784918011e0d7e0047843f8011e0742004781d38011e008e00758546801d617c600758544801d6150e00758649801d60eaa0075832a801d60eb2007583d2801d60f3600758318801d601660075805d801d60172007583d5801d61b2e007584f7801d60c360075833382b62008f0e470023c0864008f0a750023c331c008f075f0023c25cc008f0047003ac01d4016b079b005ac264c016b0759005ac3a5c016b0761005ac1d54016b0765005ac3c3c016b0be7005ac2f84016b07c9005ac39ac016b0655005ac0454016b00df005ac05ac016b074b005ac16fc016b05b9005ac16bc016b0e6f0530401d604320075803a802d60f4a00b583aa802d617ce00b585f0802d6006e00b58415802d601760806803ac193c00eb0631003ac02cc00eb0f09003ac03ac00eb01e7003ac1d5400eb0759003ac1d7400eb0761003ac1d9400eb07c9003ac27c400eb0115003ac1d2c00eb0a35003ac312c00eb0e49003ac2a6400eb0b53003ac1e5c00eb0b9d003ac397c13d1004783af8011e0eb6004783ab8011e17d6004785498011e1d3a0047840e8011e1516004783aa8011e1d8e004783ac8011e00860047841581e6a00330e47000cc25cc003303af000cc0ec400330013000cc0b1c003306a3000cc1b1c00330275000cc3c7c003306d7000cc3c9c00330bc9000cc25040033067d000cc359400330015000cc09c400330ccf000cc1a0c003300cf000cc006c003302b7000cc3bbc00330209000cc1cdc003302b5000cc2c14003307ed000cc2d14003307b9000cc0aac00330b61000cc364400330db9000cc2c740033005d000cc311c003308a3000cc33440033038d000cc367400330219000cc09b400330a77000cc0e6400330017000cc29d400330375000cc0dfc0033002f000cc030400330033000cc0dc400330383000cc0d5c00330397000cc0dbc00330cc7000cc1d7c0033075b000cc1d5c0033039b000cc0c6400330917000cc249400330949000cc2ebc0033087f000cc0d7c00330365000cc0064008f0047003ac2fac00eb0a4d003ac207400eb00b7003ac2a2c00eb0755003ac3b1c00eb0759003ac02e400eb00b503cd4011e1c8e004784a48011e04320047853a8011e198e00478023801d60f36007584c9801d60eb20075874b801d60ec2007583aa801d60eca00758787801d617ce007583e4801d61172007584f8801d60092007580d0801d612c60075804d816d2008f0e470023c2524008f02190023c29d4008f09730023c193c008f00a10023c011c00eb075d003ac1d6400eb0e97003ac1d5400eb0631003ac3c3c00eb0be7003ac02d400eb00b9045c4011e12920047810c8011e008e0075803a8124a0143009b0050c1d2c01430aad0050c06c40e55007583b0801d60eca007583e4801d613e20075851a801d61896007582d2801d60a2200758231801d61532007582cb801d60b4e00758724801d614fe007582c8801d60b3e007585bf801d616a6007584e6801d6137e007580ca801d61c820a608023c1d84008f07650023c1f24008f09f10023c193c008f06310023c02d4008f00eb0023c02e4008f01730023c1d2c008f0ec70023c28d4008f0c4b0023c2a64008f049f0023c12b4008f0b530023c27541305001983af800660eb6001983ab80066151a001985f1800661512001983aa800660eb2001983d2800660eba001983cd800660c620019832780066016a00198075800660172001983a58006611760019874381402002b0e47000ac25cc002b03b1000ac1b5c002b06c7000ac09d4002b0f27000ac3c7c002b0bc9000ac004c002b03af000ac0b1c002b001b000ac0adc002b02b5000ac005c002b037f000ac2c14002b06a3000ac3594002b0db9000ac00bc002b00c1000ac0174002b0033000ac1ee4002b0b61000ac2504002b067d000ac3644002b0b1d000ac0dc4002b0737000ac0d5c002b0397000ac331c002b075f000ac1d6c002b0757000ac35a4002b0015000cc0c64003302d7000cc3c1c00330a8d000cc2f8c00330d15000cc1d5400330759000cc1e8c0033075d000cc1e6c0033007b000cc0284003308a1000cc0e4400330cf1000cc031c0033001900644005e04ea0017836b8005e1aca001783518005e0d8e001784a08005e0cfa001786cf8005e051a001781488005e051e001786678005e129e001781048005e06160017800b8011e12320047835f8011e122e004786ab8011e06320047816c820c2002f06d7000bc24f4002f0227000bc0b5c0fbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x325006dc0dfc01b70cd7006dc20c401b70987006dc30ac01b7039b006dc1c6c01b70e65006dc1ac401b706e1006dc2c1c01b70b2f006dc2c2401b70675006dc334401b702f9006dc21fc01b70923006dc093c01b70951006dc341c01b70385006dc34ec01b708cd006dc06c40fb900d5808c8296201a7011903e5403361c8e00cd85f18033619d60be08064c1c5c0193084d0064c212c01930d470064c0d0c019306910064c30dc019309450064c2174019307d90064c0c14019302dd0064c1f8c019306e507344031e06ca00c7801b8031e10960be28061c1a2401870685042e403060cee00c183398030605aa0834805ec02ec017b0285005ec1a24017b06850430402ee0d0600bb8343821820013) (ReplayFast.packedGroup 2 0xdd8723803760e1200dd841880376126200dd85fc8335a01b70e47006dc05e401b70397006dc1c7401b7077d006dc0c0c01b70097006dc191c01b7036f006dc0e7c01b70d31006dc3b9401b7075b006dc1d5c01b703b1006dc2f2401b70bcf006dc0cac01b70db3006dc21f401b70cb3006dc30a401b7))))
def a13 : List (Nat × Nat) := [(4,0x88014006002d0100074022008), (10,0x6082b4152041), (11,0x18d8bf212e077839019e03e01b80c0054029), (12,0xee07203741a80cf066831411c04e), (13,0xe7e0fc07c03c0102041), (25,0x100070837419e0cd062828011c04e), (35,0x5d208c027813809801c00dc04402000f0028010004), (46,0xfc07003741a80d006783281900a004f827011c04e), (58,0xdda0f80780380102041), (80,0xe0067032010007103601a008203e01e00e0040011), (89,0x32e87141e00e006701c40a2011), (90,0xcb80dc0460100038018), (92,0x10007c83d81d00d8), (93,0x1a00b0050025c122087), (94,0x1a00be05c02dc1640b0050024410e036), (96,0x1a20c5056027011a087), (97,0x1600a70500244118087), (99,0x2e802f814009604700ec03a01b), (100,0x38a101077830417c0ba05802a81500a7050027c1380960488238116084), (102,0x2e8035019e0be050021003c01c), (105,0x1d58e0617007202000e206e027812406002d), (106,0xb802000e206e0278124082029), (109,0x38a10007f83f41f20e40708320180071037019c082029), (110,0x4001fa0fa07c83941c20c5)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10383bd8040e132a010385f58040e00fa0103836d8040e0db2010383678040e13360103853f8040e17c2010384c98040e161a010384478040e104a010381548040e0422010385f38040e0c46010380818042e12ee010b81b58042e04d6010b812b8042e0f32010b85f18042e02a6010b80628042e02c2010b800f82ea202070e470081c188c020702a90081c27c40207031b0081c1b6c02070a7f0081c1b64020702e30081c0b7c02070c4b0081c1ac4020706ab0081c0d34020703410081c0ae40207034b0081c1e64020702830081c345c0207085f0081c361c02070c5b0081c25b4020703610081c13c40207035b0081c0314020701610399403ce1c8e00f385e7803ce16e600f383af803ce0eb600f3839e803ce0e7e00f38190803ce020600f380798042e0122010b80448042e0f46099c8081c391c02070bcf0081c2dcc0207075f0081c1d6c020703b10081c1c140207073d0081c1cfc020706b70081c1ac4020703770081c0c840207031f0081c2c340207088f0081c042c0207099d0081c1e84020707590081c1e8c0207075d0081c02340207008f0081c2e2c02070ea30081c1dec0207079d0081c2fac020707f70081c0b7c020702e30081c1b6c020706d90081c1b3c020702110081c276402070be10081c1e6c02070be70081c1db4020701030086c0eb4021b034d0086c0ae4021b0a130086c217c021b011d0086c28fc021b035b052e4042e1c8e010b835b8042e06ee010b85e78042e0762010b83828042e0d62010b84478042e0642010b818f8042e161a010b85b98042e0ebe010b839e8042e0e7e010b80498042e012a010b80418042e0ef6010b84008042e0f46010b84c78042e05be010b81718042e0db6010b836c8042e0d9e010b83aa8042e0eba010b83cd8042e17d6010b85f08042e1716010b87518042e0422010b83fb8042e17ce010b84ec8042e0eda010b80818042e075a010b81a68042e0572010b85098042e10be010b808e8042e147e010b81ad82972020706230081c1fdc020709d90081c0aa402070a9f0081c25dc020707830081c0dac0207026b0081c095c0207066f0081c07d40207064d0081c284c02070be30081c296c0207011d0081c054c02070e1904e9403ae0ebe00eb83ad803ae01d6010380798040e0122010380448040e0f46099c8079c263401e700830401403ae01d600f383aa803ce133a00f38049803ce012a00f38041803ce17d600f38400803ce0d8e07c28075c1d7c01d703770075c1d6401d707a30075c023401d7079d0075c1b1c057900e5836f83a9a01b70e47006dc03ac01b700df006dc038401b70777006dc0da401b70c33006dc2b6c01b70d17006dc213401b700cd006dc2f9c01b70365006dc360c01b70361006dc195401b70649006dc188c01b70909006dc259c01b705ad006dc25f40b1900d981b58036610ae00d984508036605e600d9858a8036605fa0e4c802bc0dac00af037d002bc195400af064f002bc313c00af079b002bc1d6400af0755002bc2f8400af00cd002bc0bf400af00570405400060fee000184ec800060ef2000183be80006075a000180f88000603fe000180fd800060406000183b7800060f06000183b6800061426000180788000600a60001800080366031a00da8029c391c00a70bcf0029c1c7400a703030029c0bb400a702f70029c306c00a7089f0029c2f2400a70cd70029c0cac00a70325043e400061c8e000183be800060fee000184ec8000603e2000183b780006075a000180ff800060f06000180fd800060eda000181018000614260001807880006179e0001838e8000606060001804b8000606de000181cf80006145e000181d880006075e000180008014e184a0053843e8014e1966005381918014e064a005381bf8014e1602005385e48014e19ae005383ff8014e0cca005383338014e01e6005386148014e130e005386158014e0b1a005382d68014e0d62005383708014e0c62005385848014e099a0053817c8014e15ca049a8000c391c000303ad0000c1fdc000309d90000c07c40003076f0000c07fc000307830000c07ec0003076d0000c080c00030a130000c03c40003077d0000c0c0c000300970000c28bc000307790000c0ec4000303af0000c0cbc00030df50000c0cb40003037f0000c0d1400030cd50000c37dc000309b70000c271c000306cd0000c000400a7010d0029c1f3400a701930029c042c00a707ff0029c03cc00a70d890029c163400a7049b0029c157c00a7064f0029c0acc00a704ed0029c014c01b30abb006cc038c171900018723800060fee000184ec8000603fe000183c1800060406000185098000603e2000183b7800060efa000180fd800060eda000181d68000601e2000186fa80006068a000181968000619aa000184db800060d9a00018359800060d62000181958000617920001805c800060e26000181cc80006138e00018181800061bee000181bf80006065e000185e7800060e3a0001804b800060c8e000181b780006073e00018517800061a6200018772800060eb6000183ab800060762000181d780006000200d983768036605fa00d9866b803660dc600d98665803660ce600d9833a803660d0200d98495803660f6200d9812880366189a00d981598036605d200d9869d80366112200d9865480366070a00d987328036601b200e580728040e0362010384668040e0cc6010384088040e1462010384ce8040e0f42010380c08040e0f46010383d28040e17d6010385698151a000300970000c191c000308970000c227c000308650000c0e6c000303850000c0bc40003036b0000c2334000301b10000c069c000307dd0000c18dc0003064f0000c238c000308050000c001400030001020c4036e1c8e00db83be8036e01e200db85e78036e060600db81cb8036e179200db806d8040e06560103843e8040e05da0103817b8040e064a0103866b8227a01e30e470078c0ec401e303af0078c1c1401e302c90078c037401e3032d0078c334401e30cd50078c0c940171) (ReplayFast.packedGroup 4 0x2170e470085c28d4021707670085c1d8c0217075f0085c312c021707750085c1dc402170e730085c2d7402170c870085c19040217007f0085c2f840217075d0085c3b6402170a390085c153c021705490085c15440217054d0085c1d840217073b0085c19bc0217077f0085c1d94021701cb0085c077c0217078b0085c1f24021709610085c2404021707690085c06dc021701b90085c260c021707910085c074c15450103851a8040e0ece010383b18040e0ebe0103873b8040e180a010383b98040e0ee2010381bb8040e153e010384278040e07460103813f8040e0502010383f58040e108a010384218040e0732010380818042e1ce6010b86438042e00fe010b876c8042e0422010b82a78042e08fe010b82a48042e0aa2010b80fc8042e028a0d588081c28d4020707670081c1d8c020707770081c1dc402070a190081c1504020705c10081c3b34020705c70081c020402070b490081c191402070a8f0081c0834020702110081c3374020704990081c21b4020701450081c13ac020708e10081c0704154100f38723803ce0d6e00f38358803ce06ee00f38190803ce063e00f385e7803ce063600f381d7803ce076200f3839e803ce16f600f385b9803ce059600f38382803ce059200f383e4803ce0ebe00f384f8803ce0eb600f383ab803ce01e60103851a8040e1896010386088040e0eba010383ac8040e131e010385ae8040e0eaa010384ce8040e0102))
def a14 : List (Nat × Nat) := [(0,0x1ac438a0c004081c4082029), (41,0x8003fc1fa0f9072038419e0c9), (43,0x19782000fd072835019e0cc064031417c0ba042010407a021), (108,0x17482000fd07083781ae0d005f0238082021), (109,0x5d00a083781a80cf066032017c0ba057028013e08e04201e8082020), (114,0x3f41d80e505d02c015c0ad), (117,0x197838a100066032017c0bc05702b00e2031), (120,0x7142000ff07e83e41ca0e1), (121,0x7141fe0ef06782f4158031), (129,0xe204001fe0fc07d03c01ca0de06783201800b805702b014809c04d01c006202f), (133,0xe203f01e00ea07303201800ae056027010007002080f006202f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35700a4c0c44111d013d80e0804f603b60e00809bc1dd4026f066f009bc1dc4026f002b009bc3244026f0143009bc1914026f017d009bc04bc026f0105009bc299c026f09f5009bc057413a5011b87238046e0106011b84ce8046e0eb2011b80478046e0112011b80468046e1ade011b83b98046e06ee011b873b8046e134a011b82008046e0f3a011b83528046e0d86011b83ad8046e170e011b851c8046e1dc2011b83b18046e0f42011b84d18046e0a86011b83b38046e0206011b85578046e021e011b823e8046e023601378509804de05e201378131804de02660137834f804de0436013783ea804de041a08928099c337402670ccf0099c085410bd011b802a80432021f0e470087c2054021f07770087c1dcc021f0d270087c348c021f07230558404360282010d80fe80436025e010d84ce804360eb2010d83ce804360ec6010d83b3804360fee010d84ec804360eee010d8082804361bf6010d84738043611d6010d81c78043602ba010d84e9804360296010d80a4804360eda010d829f80436065e0d348082c0504020b01fd0082c05f4020b07710082c1914020b07750082c1dcc020b016f0082c0734020b0ac30082c21c4020b06710082c06e4020b00a50082c270413a5010384ce8040e0eb2010383ce8040e0ec6010383b38040e0fee010384ec8040e1472010382a18040e02fa010384d28040e0eb6010383d08040e08ba010386028040e102a010383bb8040e0eea010383b98040e0ee2010381ca8040e1b0a0103825e8040e00ce010383b68040e065e010383908040e18860103835f8040e1426010381af8040e025e010380fe8040e0282010380288040e01e60103807c8040e01f6010384ab8040e11ce010385f18040e02d6010380e68040e1bb20103857a811f201f7038f007dc054401f70d35029f403e602da00f980e1803e6195600f98473803e610e200f9832d803e6029a09d28079c37ec01e7016d052a401461c8e005181b5801461a1a00518028803ce1b960be28033c1dc400cf06450033c35bc00cf07770033c1dd400cf066f0033c07d400cf00fb0033c06dc00cf01b90033c28c400cf00670079c259401e70a5f0079c078401e709d30079c04f41571004587238011606ee004585e780116072a0045817580116063a0045819080116063e0045818d80116073a00458358801160d6e0045835c801160d76004581be8011601e6004583b8801160eea004583bb801160d9e0045836a801160516004583698011605120045873b8011606de00458022803e601f2010386b78040e011a010380418040e011e010382a28040e08ba010384ce8040e097a010382008040e0eb2010385c38040e1472010383ce8040e1346010382a18040e0ec6010383378040e03ea010383228040e0ece0103807d8040e036e010380dc8040e1462010380338040e12ca0103852f8040e03c2010384e98040e027a0ab8807dc05f401f70645007dc07d401f7066f007dc18c401f70961007dc070c01f701c7007dc072401f701e1007dc240401f70965007dc28c401f7005f007dc02a401f7095f007dc197401f700fb0081c274c0207013d0081c055c02070aa30081c18ac020700b10081c02bc020707ad0081c23c40207095d0081c32540207061b0081c187c15b100f9873b803e60eea00f983b9803e60ee200f981bb803e6072a00f984c7803e600d600f983ce803e60aba00f9829a803e60ec600f9804a803e60ece00f98205803e6147200f982ad803e61d9200f9807c8040e170e09a2807cc191401f301f5007cc19bc01f3098f007cc1e7401f30763007cc1d9c01f30187007cc12fc01f30377007cc0e5401f3017d007cc232c01f3012f007cc049401f30a13007cc267c01f30955007cc03fc01f30961007cc2e4c01f301c1007cc078401f301d5007cc074c01f307cf007cc2adc01f30997007cc28c401f3038f007cc274c01f3078f007cc03e4020701370081c0b140207095f0081c229c0207036d0081c028c020702f50081c211402070e890081c3a7c02070357047c403fe0c8a00ff80fa803fe0cde00ff80db803fe037200ff804f803fe146200ff8528803fe00ca00ff80f0803fe14be00ff855c803fe027a09d28035c269c00d707770035c1dd400d700930035c321c00d7009d0035c267400d707a10035c14f400d70ed90035c28e400d709370035c1e8c00d7053b0035c3b2c00d7075f0035c1d9c0ec50045873b801160eee004583ba801160ee2004581bb80116072a0045851a801160ece004583b1801160ebe00458022801ae0ab2006b853d801ae131e006b829c801ae0b06006b8739801ae190e006b8320801ae0eba006b85c3801ae1db2006b851c801ae0ec2006b83c3801ae0b02006b83b2801ae0cde006b80fc801ae0f92006b849b801ae0396006b80ef801ae12c2006b8528801ae036e07f88022c28d4008b07670022c1d8c008b075f0022c39dc008b03770022c011400d70b870035c3bcc00d70a8f0035c02040a81004586b780116146a004583b3801160ec600458625801160eea004583b8801160c620045848a80116180a004583b980116072a0045808180116075a004580858011614320045854b801160a82004584ca801160b82004582e48011600d200458040801160ec200458547801160eca0045851c801160f920045844d801160b8e004581c9801160cde004583228011614be004580358011612c2004580e180116038e004580f08011614a2004583fc8011602f60045802f8011615f2004584af80116119e004581b0801160cba004584dc801161306004582758011602ae0045831580116008a09568035c19bc00d70a5f0035c191400d707c90035c1da400d706310035c06dc00d701b90035c029400d707910035c281400d709830035c294400d701d30035c04f400d701570035c379400d7062b0035c076c00d701e10035c256400d7095b0035c2b8c00d708df0035c01ac01ff00ed007fc188401ff0873007fc00dc01ff00ff0082c379c020b01050086c23e411ed) (ReplayFast.packedGroup 4 0x1ae133a006b83d1801ae0ebe006b83b1801ae0ece006b84d3801ae0f42006b83ba801ae0ee2006b81bb801ae072a006b864e801ae1472006b873b801ae134a006b829d801ae170e006b8327801ae013a006b83fd801ae0c82006b8035805261db2014984d1805261886014983ee8052602fa014987458052602ea014980e580526025e014980a0805261bf6014985618052610e20149833880526037209d2808dc245402370c05008dc1dd402370773008dc0ddc02370395008dc35bc0237008d008dc020c02370089008dc023c023709ab008dc046c02930c9d00a4c315402930c8900a4c2a9402930c1d00a4c1b0402930beb00a4c0edc02930a1500a4c0fcc0293040900a4c0f9c0293040700a4c0eb4029307a100a4c1a940293065300a4c2f5c0293075b00a4c1d7c0293076300a4c1d9c0293014900a5c1e4c0297025f00a5c0f540297006700a5c268c0297031100a5c084c111d014981bb80526193a014985f5805260f42014983ad805260ebe014983b8805260c8a01498337805260eea0149832980526142a014983a98052614e6014982018052618aa014981b58052607ce014983b9805260d82014984d5805260c62014980a1805260292014b85ea8052e1046014b870e8052e07aa014b862b8052e02a6014b86ad8052e0f9e014b80ce8239a0293014300a4c0e540293076300a4c1d9c0293013d00a4c1a940293077100a4c04dc0293096b00a4c268c0293))
def a15 : List (Nat × Nat) := [(34,0x1fe0ef06782f4158031), (40,0x2e8030017c0b704e018404201d), (51,0xd621c403e81e40e206e032012407802f01600a003a012), (53,0x7101fe0f007282b815809103880c405c02c), (121,0xf2071030816c0b005001d808003a014), (124,0x1ac423a08003c81a00c205a02c014004001d), (125,0x3f41f40e506002f015806102e810005801d), (127,0x35882dc0fa07903b81c40c804901d80dc05a01d), (129,0x3880ff07283001780b8056029013809104301c40dc04902000bc058028), (130,0xd621c40b081e40e206102480f804001f), (134,0x7101fe0e506002f0158079038818409204001f00b004001f), (135,0x7101ca0bc0548274132091), (141,0xe203fc1e00e506782f015c0ac03881b806202f), (153,0x68033c1600a004e824410c084), (155,0x358871010007d03c81c40c204901f008003e019), (158,0x1ac438811903e81e40e2064)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd700a6c050c029b066f00a6c1d64029b0e4300a6c1d74029b076100a6c1d94029b07c900a6c01b4029b03db00a6c094c029b0a8d00a6c00ac029b0c9100a6c01bc029b062700a6c1894029b098300a6c38e4029b01c506c9401be0cde006f83ba801be0ca2006f83b8801be0c62006f83b9801be18ae006f8701801be14a2006f80db81fe200db066f0036c050c00db07750036c194400db07710036c191400db06310036c1ddc00db07730036c188c00db01530036c315c00db07cf0036c23d400db006f0036c01b4029b00b100a6c1e9c16a9014b87238052e06ee014b862a8052e06d6014b85398052e12e6014b864e8052e1ade014b851a8052e0ece014b83b18052e0ebe014b83ad8052e0eae014b86258052e0eea014b83b88052e0236014b80348052e0102014b85f58052e142a014b81f78052e0896014b82228052e089e014b85458052e0eaa014b875d8052e0efe014b83378052e04aa014b83ac8052e02a6014b852f8052e151a014b83ae8052e1c0e014b83b08052e0eca014b84c18052e0c560c9a808dc391c02370c55008dc0dac02370a73008dc28d402370767008dc1d8c0237075f008dc1d6c02370c4b008dc1dd402370771008dc143402370551008dc117c0237054d008dc2674023707a1008dc152c0237066f008dc1dfc02370759008dc2f6402370d05008dc34040237075d008dc1d4c02370153008dc1d8402370cdb008dc381c02370765008dc326c0237062b008dc18a402370983008dc2b1c1c710011872380046146a001183b3800460ec6001183af8004618960011848a80046180a001183ba800460ee6001183b88004606ee0011828780046131e001182bf800460a72001183d1800460eba001183bf800460eaa001183b0800460eca0011876780046023600118779800460822001186b1800460ab2001180088052e0d8e014b862a8052e1912014b85528052e14e6014b83a08052e06d6014b82c08052e0eda014b82bc8052e0cde014b80a5805361a0a014d86808053602a6014d801b805361c0e014d85aa805361936014d80ee805360c56014d84808260a0297066f00a5c1dc40297064500a5c0dac0297098f00a5c1d740297076100a5c1d940297077500a5c19440297063100a5c1dcc0297014300a5c3b140297062300a5c054c02970bb100a5c315c029708fd00a5c296c02970a5100a5c1f3c02970c9903d34046e1c8e011b84c78046e0eba011b83b08046e0eca011b83e48046e13e2011b82878046e146a011b83b38046e0ec6011b83af8046e0f46011b83aa8046e17b2011b83a98046e0eea011b829c8046e0ca2011b82308046e1896011b86028046e102a011b83bb8046e0ee6011b81bb8046e193a011b851c8046e1cee011b83ce8046e0b02011b83528046e0d86011b85c38046e1db2011b82b18046e00d6011b808d8052e0916014b80a28052e0292014b81d68052e0036014b86248052e19c6014b866b8244a0293077300a4c1b0c0293077700a4c1dd40293077100a4c24dc029300df00a4c072c02930af500a4c2bec0293039900a4c0d5c111d011b81788046e0d4a011b81bb8046e04ce011b81088046e19ca011b84478046e19ba011b838182ac200d703770035c327400d70ed90035c1dc400d706410035c1fec00d707730035c39dc00d706c30035c28e400d707c90035c1dd400d70e8b0035c01d400d70ba10035c050400d700e10035c037c00d701cb0035c027c00d708450035c223c00d7027d0035c0e6400d70d590035c21c400d708df0035c01ac02370be7008dc06e40237063f008dc19c4023708a9008dc260c02370a5505f04027e0422009f85f38027e06ae0ae68035c1dc400d706410035c1dd400d70d590035c21c400d708df0035c2f9c00d701b90035c18fc00d706710035c097400d709830035c295417c1003f848a800fe06ee003f808d800fe00d6003f8049800fe012a003f801f8027e00e2009f864e8027e191204148038c102c00e30a3902ad400fe122a003f808d800fe00d6003f804a800fe0122003f8038800fe0126003f84c7800fe0ee2003f81bb800fe072a003f80a4800fe1cee003f84d2800fe0f3a003f8205800fe170e003f83d1800fe0ec6003f82a9800fe0eaa003f83b3800fe02fa003f83fb800fe13b2003f801f8027e1426009f81788027e1886009f83b68027e03ea009f87648027e027a009f84658027e024a009f84cf8027e00ca009f81338027e04b2009f81318027e1d12009f85f18027e17c2009f80a282a8200cb0cd30032c337400cb021f0032c083410b5003f8723800fe02fa003f83b8800fe0c8a003f83ba800fe0ca2003f83b9800fe03fa003f80a0800fe025e003f809b800fe0352003f80d7800fe0366003f80e7800fe1586003f8438800fe1052003f831e800fe0ce2003f80dc800fe013e003f8518800fe13a6003f8032800fe03ae003f86fd800fe1ada003f8472800fe0e86003f801f83442029309a700a4c1d5c0293077300a4c1dc40293039500a4c327402930c5500a4c2a9402930c1d00a4c29cc029306c100a4c2fac02930cb500a4c0fd40293041700a4c0dac029303ad00a4c103c0293075500a4c1a94029307a300a4c1d7c0293076300a4c1d9c02930ec900a4c04f40293013700a4c268c0293031100a4c223c0293035700a4c33840293021300a4c0d6402930a8b00a4c050c15b9013780be804de025e08ca8035c269c00d707730035c1dc400d703770035c0e5400d7099d0035c1e8400d707a30035c1d7c00d707630035c1d9c00d707f70035c276400d7006b009bc3bd4026f03ff009bc14d4026f0b97009bc3154026f0c89009bc2a94026f0c1d009bc29cc026f06c1009bc0dac026f053b009bc1db4026f03ad009bc14dc026f0645009bc04f4026f0149009bc268c026f0c17009bc04dc02970c310681405260d4a0149867d805260622014984478052606ae01498670805260426014981ac8052608f6014980a182b72026f0771009bc1914026f036b009bc305c026f0d03009bc04dc1a09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14d8318805360c8a014d80a58053606c6014d80a68055e0102015782868055e0aa20157822f8055e133a015783d08055e0a96015783298055e0cde015783ac8055e17b2015780a18055e0eba015783a98055e0ec20157866d8055e0eca015787618055e06ce015783118055e02a6015786e68055e17620157862b8055e1ab60157852d8055e14ae015783e78055e11ea015781b48055e11d2015780e98055e11f6015780c481eea029b014b00a6c0ddc029b0c5500a6c0dac029b0a7300a6c3274029b0d6f00a6c28d4029b076700a6c1d8c029b075f00a6c1d6c029b075700a6c312c029b077500a6c1dc4029b040500a6c2fac029b03ef00a6c0ef4029b0a9500a6c1114029b044f00a6c1d54029b) (ReplayFast.packedGroup 2 0x29b077300a6c0ddc029b03ab00a6c3274029b097300a6c3224029b0aa500a6c3074029b03ad00a6c053402af044d00abc02040a9d014d81bb8053618aa014d81b5805360ee6014d83608053614e6014d851a805360ece014d83b1805360ebe014d83ad805361896014d83ba805360ee2))))
def a16 : List (Nat × Nat) := [(8,0xe203fc1e00e506f033c1780ae05601c006202e), (31,0x7101fe0f0072833c1780ae05601c40dc031), (50,0x34019e0cd05802a4140091), (53,0x1c08d5e5d00e203c01c00ae05602901220790248104078031), (54,0x38808003e81e40c2031016808003a019), (55,0x740376871010007d03c81900b002d010006402c014), (56,0x7101800ae03c010005c010), (79,0x174038817808c02a412208904001e40c2020), (141,0xe203f01e00c105802b010007903800bc058018), (155,0xb802000f207103701b00c2049), (164,0x3880b0054829010007902c0104040019), (165,0x7101f80f006082b010007903800c405e018), (166,0x7101fe0f006082f0158070032013806202f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d851a800f60ece003d83b1800f60f3a003d83ac800f60eaa003d8352800f60d86003d8770800f61afa003d8625800f6102a003d813e800f604fe003d84dc800f6109e003d8275800f60666003d801e801be0932006f8026801be0d7e006f8381801be0e46006f8447801be1a72006f8106801be0712006f8667801be0092006f8265801be04c609388026c0d7c009b006d0026c2f84009b004d0037c388c0091006d8178801b604c6006d834f804ca009307750024c013400930de90024c374c1305003d8723800f605e2003d83b9800f60d86003d8133800f60422003d86c0800f6115a003d8032800f61142003d834e821ba001f0e470007c0c6c001f0bcf0007c0e54001f00450007c2454001f039d0007c0c84001f003f0007c0bac001f00110007c0534001f007f0007c2654001f07610007c1d94001f0a350007c1d9c001f0e770007c0ddc001f01570007c1084001f0b870007c1e1c001f07630007c1e74001f07590007c1d54001f0d7d0007c01a4001f07750007c1944001f07710007c0594001f06450007c1dcc001f06c30007c1a94001f0d6f0007c312c001f06310007c3014001f08150007c1ddc001f031d0007c0c7c001f003d0007c0cbc001f07210007c1afc001f035f0007c0154001f03410007c0d1c001f0e830007c003c009301410024c3a24009302110024c34b40093010f0024c21140093088f0024c13ac00930be10024c0db4009307010024c014400930af30024c21ec009308cf0024c0e3c009308190024c255c00930d6b0024c05b4009307a70024c23a40093067105534003e1c8e000f80b28003e146a000f83b38003e00fe000f84ca8003e06ee000f80ab8003e0842000f85c38003e0f0e000f80a28003e06c6000f840a8003e0d4a000f83b98003e0d86000f83908003e0d7e000f81af8003e0ec2000f83b28003e0ec6000f83ce8003e0eb2000f83aa8003e1afa000f80348003e0eea000f83288003e074a000f86b78003e1896000f83b88003e0c62000f81ce8003e1d06000f85a28003e00da000f81b68003e04fa000f80378003e1a6a000f843d8003e0b86000f83808003e0246000f84478003e06ae000f80168003e0092000f85578003e1a22000f86868003e001e00e88016c1914005b01b90016c00b4015b00a90056c02b411f1006f81b1801be06be006f84ca801be0ec2006f83b2801be146a006f83b3801be0ec6006f83ce801be0eb2006f8210801be1afa006f8625801be0ee2006f81ce801be071e006f8377801be00de015586db805560092015580b582b5200df0e470037c28d400df07670037c1d8c00df079d0037c1d6400df07550037c108400df07770037c2abc00df04eb0037c246400df02290037c048400df020d0037c19fc00df02db0435401261ade004983b8801261b6e00498024801be00ee006f864f801be119e006f84c1801be1032006f8338801be1ad60a368036c391c00db03630036c205400db06a50036c1dcc00db06c30036c1c8400db06bf0036c0d7c00db07710036c191400db07eb0036c211400db08430036c0a1c00db087b0036c0d5c00db020d0036c0e6400db03610036c0e3c00db06ef0036c23e400db09190036c012400db016b0036c070400db0aaf0036c327c00db0ad50036c237c00db067104c1401560e4200558197801560d860055842780156115e0055813f81faa007b0e47001ec0e54007b0915001ec0044007b014d001ec01fc007b0995001ec1d84007b0765001ec1f24007b0769001ec28d4007b0767001ec39dc007b0377001ec055c007b0421001ec2e1c007b0787001ec1d8c007b079d001ec1d64007b0755001ec2a5c007b0775001ec1944007b0165001ec0e94007b0d6f001ec1724007b003d002ac3a0c00ab089b002ac050400ab0167002ac126400ab0155002ac015400db03690036c2a4400db0d110036c343400d90055824c801560cde005584ca801560ec2005583b2801560f920055851a801560ece005583b1801560f3a005583ac801560eaa0055854b801561896005583ba801560ee200558275801561e1e0055802a801be1922006f8037805a60c4e098280b3c19bc02cf077100b3c191402cf077300b3c1b0c02cf06a500b3c301402cf021100b3c043c02cf084500b3c223c02cf0be100b3c09fc02cf039900b3c054c02cf084f00b3c2d8c02cf03a700b3c078411e9003d80ab800f600fe003d8210800f600d2003d80b2800f60ee6003d873b800f60d86003d8352800f60ee2003d81bb800f605e2003d801e8059e1d12016781338059e0422016784228059e10c20167842d8059e04fa0167866e8059e0cfe08ac801ec391c007b0421001ec0bc4007b066f001ec2654007b0761001ec1d94007b07c9001ec1da4007b0a35001ec1d9c007b0b87001ec1e1c007b0763001ec1e74007b0759001ec1d54007b06a5001ec1dcc007b06c3001ec3b84007b0a97001ec1dd4007b0651001ec35bc007b0c4b001ec2054007b0145001ec059c007b036b001ec0194007b0169001ec170c007b0a1b001ec03b4007b0155001ec260c007b01d5001ec297c007b0ae3001ec00f41a21015583b8805560c8a015583ba80556149e01558016805560392015580f080556144e0155852881e4201db01550076c288401db00ed04ac4059e146a016783b38059e132a016785c38059e0f0e016780a28059e05e2016783378059e0ec2016783b28059e0f92016783b18059e0f3a016783ac8059e0eaa016783528059e0ee6016783618059e1dc20167854b8059e0eea016783288059e1896016783b88059e0c620167840a8059e072a016780b3805ce00ca017382e1805ce1436017380b4805ce17620173862b805ce1442017384b48260a02d306a500b4c0d7c02d3062300b4c1afc02d304cb00b4c1c0c02d3013300b4c0834111d016781b18059e0ee20167812c8059e04c6016787878059e17c201678311801ba02cb015700b2c058c02cb007f00b2c108402cb0a3902e34058e0a9e0163851c8101202af008100abc022c0a81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x39d0007c2f3c001f03210007c0114001f003f0007c0bac001f00110007c0e54001f09150007c0534001f01650007c055c001f07730007c39dc001f06c30007c1a94001f0d6f0007c28d4001f07670007c1d8c001f0c4b0007c3014001f08150007c1ddc001f07710007c0ddc001f007f0007c01a4001f0d7d0007c1e74001f04210007c2654001f07590007c3b84001f07610007c1d54001f07650007c003c007b03ad001ec0154007b05c9001ec07dc007b05c5001ec00f4009b08450026c210c009b020d0026c0844009b07030026c1264009b06bf0026c013400df04eb0037c09641b91003d8723800f60ee2003d83b9800f60eee003d8602800f600aa003d82e4800f6132a003d83b0800f60eca) (ReplayFast.packedGroup 2 0x26c0ddc009b07710026c1dcc009b07770026c3014009b0e770026c0594009b03a50026c2d74009b075d0026c1d84009b07650026c1f24009b09f10026c00f4009b06a50026c1b0c009b0ee10026c2e1c009b07750026c193c009b06bd0026c01b4009b010b0026c0154009b02ff05e2400f6075a003d802a8006a001f0e470007c0c6c001f))))
def a17 : List (Nat × Nat) := [(7,0x7101fe0ef06782b006202d), (22,0xf205802b80f806e0320130064028008), (30,0xe7e0ff07c03c01ca0de05f02ec16e0b00548204082037), (36,0x1c08d5e1c403e81e40ac03e015007c03a019), (38,0x3880ff07803a81cc0e5070837819e0c005702b012a091038010406202f), (118,0x10007d03a01b00b00550268124078014), (171,0x3c01800ac03800c405e011), (177,0x7101e00ac03c01c0058010), (178,0xe203c01800ac03c01c006202f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d8368801b6102a006d8353801b61476006d810e801b60e0e08388035c099c00d702f10035c25c400d708610035c081419dd005580428015606ee005580458015617d600558034801560d4e00558022801560a56005582978015608b60055853e801561472005582988015612e60055876c801560eee005583b98015600aa006b85f1801ae0452006b8006801ae0a5a006b8178801ae04b2006b86a883722001b06230006c1dd4001b064f0006c1dc4001b06410006c1fec001b09730006c2e84001b01430006c0804001b00df0006c302c001b0b4d0006c2af4001b00e10006c188c001b0d950006c279c001b0ac50006c003413ed004583b9801160d860044802ac188c00ab0377002ac022c00ab0beb002ac01a400ab0973002ac3b6400ab0085002ac1ddc00ab0775002ac1dcc00ab06a7002ac00dc00ab006b002ac1c0400ab00550036c323c00db052b0036c1b0c1a3d005584b9801560116005585f5801561db20055851c80156010a005583b88015606ee005580218015600aa006d8616801b60a62006d85c38176a00d70e470035c1dd400d700370035c1ddc00d706d10035c193c00d707710035c190400d706310035c1fec00d709730035c301400d703770035c28a400d708370035c0d6c00d7029b0035c20ac00d700e10035c2bdc00d700d70035c0e8c00d703ad0427401a61c8e006985ed8325a00ab0775002ac193c00ab0771002ac190400ab0631002ac1fec00ab0973002ac010c00ab00e1002ac2bdc00ab0ac1002ac06f401ad00458723801160eee004584a3801160ee6004586e0801161dc20cce800fc391c003f0bcf000fc003c003f06a7000fc0ddc003f02eb000fc0c84003f031f000fc0c6c003f039d000fc0ebc003f03b1000fc1cfc003f073d000fc2dec003f0c11000fc1c24003f0705000fc1c2c003f02c9000fc0b2c003f0ecf000fc1d74003f0759000fc263c003f0d5d000fc2e54003f0755000fc01cc003f0cdd000fc004c003f0779000fc0b7c003f0d09000fc0dac003f001f0022c1ac4008b037d0022c1b7c008b06dd0022c1b44008b0b0d0022c210c008b088f0022c3c74008b076d0022c2f84008b09930022c34a4008b036d0022c0d5c008b02110022c39f4008b0be70022c0dc4008b06970022c1924008b0045002ac2f8c00ab0037002ac357c00ab0079002ac039c00ab00bf002ac329400ab00d7002ac0764100d004581b58011605620045812c8011610da0045873f8011604f60045811a8011610ea0e80800fc0dac003f073f000fc004c003f0779000fc0ebc003f03b1000fc0b2c003f0cdd000fc1d64003f0755000fc263c003f0b7b000fc1f24003f09f1000fc1c14003f0709000fc312c003f0ea7000fc3c9c003f0c59000fc3b8c003f037b000fc1b2c003f06c9000fc1b0c003f0371000fc0d6c003f0221000fc33bc003f022b000fc361c003f0be7000fc2644003f0be1000fc3a14003f0655000fc188c003f036d000fc1a2c003f0039000fc2f8c003f0db5000fc0abc003d00398311800e61abe0039803c800e600ee0039845b800e615820039801c826fa003f0655000fc0dac003f0075000fc2254003f00d7000fc21b4003f00e1000fc0d94116d000f87238003e0642000f818f8003e179e000f818d8003e008a000f80078007e0e7e001f839e8007e16e6001f83af8007e003e005585ae80156007e005583ae80156146a0b8a800fc1cfc003f073d000fc2dcc003f004d000fc2dec003f07c9000fc0ebc003f03b1000fc0b2c003f02c9000fc1c2c003f0705000fc1c34003f0377000fc1dec003f0055000fc3044003f075d000fc1d64003f098f000fc1d54003f099d000fc020c003f007d000fc0204003f0c4b000fc3b3c003f099b000fc2fac003f06c7000fc2cfc003f0b0d000fc0844003f02a9000fc2a94003f0be7000fc24fc003f02bf000fc1ca4003f076d000fc2f84003f0919000fc0dac003f0257000fc1e64003f0623000fc054c003f0735000fc2f8c003f0161000fc264c003f00c5000fc007c1751005583bd801560e7e0055839e8015616e600558026801560ebe005581d8801560e0a005583868015606ee005583fb80156146a005584ec8015600aa00698048801a6012a00698041801a61006006984c7801a60f4600698363801a60eba006983aa801a6161a00698447801a61d46006985f5801a6055200698552801a6183a00698108801a6127e00698394801a60eda006981a5801a617ce006985f0801a61426006983c1801a602a60069851f801a60cde0e0e802ac1fdc00ab09d9002ac1dec00ab0b73002ac1d7c00ab075b002ac0ebc00ab03b1002ac0b2c00ab02c9002ac1c2c00ab0705002ac1c3400ab0377002ac267400ab07a1002ac1d6400ab07a3002ac1d7400ab0089002ac023c00ab0ea3002ac263400ab0beb002ac1b1c00ab0b3f002ac2c3400ab0211002ac0aa400ab0c1d002ac2f9c00ab093f002ac0afc00ab0729002ac1d0400ab034b002ac2f8400ab0919002ac0dac00ab0257002ac284c00ab0783002ac1cd400ab0be3002ac047400ab0a3f002ac050c00ab079b002ac031400ab001f002ac00dc0e89004d83af801360022004d85c580136146a004d801f801361002004d83ce801360106004d83ac82672007f008d001fc024c007f07a304ce400460eba001185ae82652001f0e470007c0114001f03770007c2f3c001f03950007c0bac001f031d0007c0c84001f031f0007c0c6c001f039d0007c1dc4001f07730007c1dd4001f07770007c2054001f0c050007c2454001f003f0007c28d4001f0c4b0007c1d9c001f07630007c1d7c001f075b0007c0044001f014d0007c39dc001f06a50007c1b0c001f01570007c0594001f03a50007c003c009b05410026c1e84009b04050026c193c009b0b5d0026c2e1c009b0ee10026c1d74009b07870026c1d84009b07650026c1f24009b006b0026c27c4009b02f10026c00f4009b004d002ac1afc00ab0703002ac1c8400ab088f002ac042c00ab020d002ac098c0265) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5583b2801560f92005584f88015600aa006f85f0801be1a22006f8110801be147a006f841c801be0fae006f8299801be0036006f81cd801be0532006f806b801be1b5e006f806f801be0396006f80ef801be17ce006f85a3801be149e006f86d28260a00ab0e47002ac1f2400ab0085002ac0ddc00ab008b002ac2fac00ab0069002ac1a9c00ab0045002ac14ac00ab0a39002ac14c400ab0973002ac3b6400ab0775002ac193c00ab0771002ac190400ab07fb002ac312c00ab00550037c2f9c00df0d2d0037c2f8c00df006d0037c337400df006b0037c14b400df00750037c2e8400df01510037c038400df00e30037c302c00df0acb0037c255c00df0619071c401b60ee6006d8362801b60eee) (ReplayFast.packedGroup 2 0x1561c8e0055804580156010a005583bb801560da2005583ba801560c9e005583b8801560c82005583fd8015612e6005583b9801561896005583538015606ee005585f58015614720055876c80156008a0055829880156172a005585548015608b6005583ae801560ea6005583b08015619b6))))
def a18 : List (Nat × Nat) := [(6,0x1d00388079039018409a0410100074032012), (7,0xff077833c158031), (8,0x65c06002b8158031), (15,0x35807141fe0ef06781c0082031), (28,0x3811abc0f206e02780f807803701780a804c02000f807403200c), (31,0xc6c0ae05601c4082031), (34,0x3880b005682a4148091), (38,0x65e0e283c01980c806002b8158031), (42,0x17e8ba01c407f83c01cc0e506f033c15c0ad038010406202f), (52,0x3880e606682c015a091), (53,0x38419e0b0056826412208e), (54,0x7101ca0b00568264122085)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c3000fc249c003f068b000fc0d6c003f0221000fc3a9c003f0783000fc26bc003f0be1000fc0514003f0655000fc188c003f0989000fc2f8c003f02af000fc0964003f086d000fc284c003f0247000fc1cbc003f014704cb400360d92000d810882d62000f0e470003c2f3c000f000f0003c1a9c000f03770003c0c84000f07670003c1d8c000f075f0003c001c001b008d0006c025c001b0ef70006c263c001b07a30006c266c001b075d0006c30440089000787238001e0ece000783b18001e0ebe000785e78001e001e000783538001e06ee000781758001e06420007818f8001e06360007800f8001e0ee2000783b98001e0eea000783bb8001e12e6000783fd8001e0c82000783278001e00aa0007867e8001e131e000783d18001e0eba000783aa8001e0ec2000783b28001e0f92000784f88001e004a0007851c8001e128e0007876c8001e00d2000783c68001e00fe0007806b8001e01c2000780068001e0916000786968001e00da000782738001e19ba000786918001e00d6000785f08001e0af2000786478001e02a2000783148001e15960007800381e22001b0e470006c25cc001b03210006c1d8c001b075f0006c0c6c001b0bcf0006c0c7c001b02eb0006c003c001b00550006c1e8c001b07550006c3b64001b07fb0006c1dc4001b06410006c1dd4001b064f0006c1ddc001b098f0006c1d74001b07610006c1d94001b07c90006c27c4001b0a390006c01fc001b00d70006c0384001b03770006c1a9c001b00450006c266c001b0ecf0006c1e0c001b031d0006c00f4001b000d0040c1e1c0103017f0040c05141ab1000d8353800360eee000d84a3800360da2000d8177800361a42000d8006802061dc6008184358020605c208888006c263c001b075d0006c1d84001b07650006c3b3c001b0a390006c1e0c001b09730006c3b64001b057f0006c1184001b0a7b0006c1dd4001b021d0006c0884001b0d130006c2f84001b06230006c003401030c8f0040c15e40103025905f1401fe1c8e007f81d6801fe0036007f8197801fe0e42007f85f6822ba007b0e47001ec263c007b075d001ec1d84007b0765001ec3b3c007b0a39001ec1e0c007b06a7001ec0114007b0973001ec3b64007b0777001ec251c007b07c9001ec27c4007b057f001ec1184007b0a7b001ec1b44007b0915001ec0e64007b0841001ec1c14007b0703001ec1c04007b02ef001ec3484007b0a29001ec0874007b0221001ec33bc007b0cdd001ec344c007b0be1001ec0b34007b000d001ec0b9c007b088b001ec15e4007b07f1001ec0e2c007b0307001ec30f4007b001b06ac400960ece0025802a80096131e002583ae800960ec2002583b2800960f92002584f8800961d9e002583b1800960ebe002583d1800960eaa00258602800960eee002583b9800960ee2002583538009606ee00258208800961d6a00258012800f600fe003d8245800f60102003d8187800f60622003d83c1800f6007a008383c38020e028a01488040c1dcc010306c30040c1ddc010306d10040c2054010307710040c1a9c010303770040c2d64010308430040c253c0103027d0040c02040107067b0041c19e4010706bf0041c1c1c1071008184b9802060eee008183b98020606ee00818667802061556008185f0802061d82008186ed802061b920f06803fc1dcc00ff06c3003fc263c00ff075d003fc1d8400ff0765003fc3b3c00ff0767003fc1d8c00ff075f003fc1e8c00ff0755003fc1ddc00ff06d1003fc205400ff0771003fc1a9c00ff093b003fc01cc00ff0d2b003fc2d6400ff0843003fc0e6c00ff0315003fc0c5c00ff0707003fc09fc00ff0583003fc1e3400ff0b4b003fc0d7c00ff069b003fc08fc00ff0be1003fc220c00ff0159003fc2b2400ff0783003fc07741b4d00738723801ce0eee00738368801ce102a00738353801ce0e0600738380801ce147600738514801ce106e007383498333a00ab0e47002ac1ddc00ab06d1002ac301400ab0815002ac1dcc00ab0763002ac1d7c00ab075b002ac1d5c00ab06a7002ac0ddc00ab008b002ac015400e707550039c31d400e707590039c1b0c00e700450039c1d7400e707610039c1d9400e70ecf0039c01cc00ff0a8b003fc24ec00ff007f0040c1c0c010307010040c28ec01030a290040c20dc010306930667401fe1c8e007f8353801fe008a007f83b9801fe0d86007f83bb801fe0da2007f84b9801fe102a007f83ba801fe0ee2007f83af801fe0eb6007f83ab801fe1a56007f85ac801fe1086007f81cd801fe062a007f818b801fe0e0e007f813f801fe0eda007f8219801fe1696007f81af801fe047a007f811f801fe0d36007f86e5801fe1106007f81ed801fe151a007f876a801fe089a007f80ac801fe191e007f80ee8369a00fb0311003ec084c16b100738353801ce008a007383b9801ce0d86007383bb801ce0da2007383b8801ce0c82007384b9801ce0eea007383b1801ce0ebe007383ad801ce0eae007381b1801ce00fa007381ed801ce1d3a0073869d801ce00e6007f8188801fe00de007f85ac801fe1086007f84a7801fe0cea007f8139801fe06ae007f813e801fe1d82007f8630801fe1b92007f81ad801fe151a007f8415801fe00860ec68039c0d8c00e707610039c1d9400e707c90039c27c400e706a70039c011400e707730039c1b0c00e707770039c1b4400e708150039c1e1c00e70073003fc1c7c00ff030f003fc2d2c00ff0b59003fc19ec1779007d81b1801f60ec2007d83b2801f60f92007d84f8801f60d4e007d8022801f60ee6007d8361801f60eee007d83b1801f60ebe007d83ad801f60eae007d8555801f600de007d83c3801f600f2007d8039801f606d6007d8639801f613d60dc8803cc1dcc00f306c3003cc1ddc00f306a7003cc2aac00f3006f003cc011400f306d1003cc205400f3071f003cc0c3c00f30b4b003cc1a7c177900738602801ce0eee007383b9801ce0ee200738226801ce007a007380a28052200df03110037c338416b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3610014c26c40053016b07354009617c60025878d8009600520dfe800fc1d7c003f07a3000fc1d54003f0705000fc0034003f0be7000fc1924003f0a2b000fc28b4003f0bd9000fc1d4c003f0cdb000fc3424003f036b000fc0b24003f078f000fc0b2c003f0709000fc1a9c003f0119000fc03d4003f001f0012c0d5c004b02070012c33b4004b022b0012c1d44004b09470012c250c004b06dd0012c2f84004b06230012c0094007b0a13001ec0964007b0be3001ec32ec007b0f1b001ec2cdc007b002905d5400961666002580b5834ba003f07a3000fc1d54003f000d000fc2f9c003f0d09000fc0dac003f07f7000fc2764003f06a7000fc223c003f0e85000fc21ac003f06b1000fc1b2c003f) (ReplayFast.packedGroup 2 0x53000d0014c2f9c005306490014c28ac00530a2d0014c2f64005307530014c336c0053036b0014c0d5c005302070014c33b40053022b0014c1d44005309470014c250c00530e7d0014c1e6c005306b10014c1b74005306970014c2c3400530be10014c0094005302b10014c09640053086d0014c284c0053))))
def a19 : List (Nat × Nat) := [(3,0xd600ff077833c082031), (6,0x1d00b005682a4132091), (15,0x1ac4cbc0ff07303941bc0d006283001600ae05682a412208e04001c40a804f024811408202e), (18,0x32f17401740ae04f013c09a04101d8074032007), (20,0x1ac4cbc6352e803fc1d80e807303781a80c505802b815a0a9052028412208e04482101000540278134082004), (55,0x3941920b805802b415208a), (57,0x1c407483981ca0b805802b4132086), (60,0xe203e41ca0b005682a413a098), (62,0x3941920b805802b4152099), (63,0xe7e0ff07c03c01cc0e505d82b4102041)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d10020c2054008307750020c1a9c008303770020c28d4008304cb0020c1564008304990020c1084008307670020c01f40083093b0020c0084008307630020c1704008300730020c34ac00830b590020c0c54008303170020c1c1c008303570020c083c008305c90020c170c00830b4b0020c05640083000b0020c049c0083069d0020c08f400830e4b0020c13ac00830ed50020c3a8400830041046c401561c8e0055848a80156180a005583bb801560ee6005583538015606ee0055851c8015600d2005584a380156193a005584ca801560ec2005583b28015600aa008180408020e146a008386258020e0996008382e38020e1afa008382e18020e1d9a0083824c8020e0ece008383f28020e1a5a008380368020e0ec6008382758020e19ba008386678020e0f3a008380358020e040a008381178020e0eb2008382e28020e0eaa008380288020e02a20083804180216006e008581d68021603ee008583b680216065e008583908021617da08ae8041c391c010707730041c301401070c9d0041c28d4010707670041c1d8c0107079d0041c1d64010707550041c132c010705c50041c0144010700690041c170c01070a390041c1ddc010706d10041c2454010707710041c0e14010701230041c1edc010705c10041c0b34010708ff0041c0b9c0107027f0041c1fc4010703330041c1bf401070bf70041c1c8401070bed043d400de0eea0037801b8020e0ee20083802d8020e154e008385d28020e0e62008383148020e02de0e388040c391c010303770040c3274010309a50040c1d6c010306a70040c0114010300690040c28e4010309150040c1dd4010307730040c1dc4010300890040c149c0103099b0040c148c0103079f0040c11dc010304b90040c1d6401030d2d0040c01b4010307e50040c1e74010304df0040c3374010307630040c00dc0103006b0040c1d9c01030a130040c1fdc010301fd0040c0144010301510040c04a4010309d90040c00a40103005b0040c274c01030e070040c05740103063f05d24016e0272005b83f08016e02da08e6802ac391c00ab0377002ac327400ab09a5002ac1a9c00ab0045002ac01a400ab0a39002ac0d7400ab0915002ac1dd400ab0773002ac263c00ab0559002ac155400ab0481002ac01c400ab0517002ac12fc00ab07a3002ac1e7400ab0d2d002ac01b400ab0063002ac1f9400ab0755002ac1d8c00ab04e3002ac337400ab0767002ac01ac00ab07f7002ac155c00ab09d9002ac07f400ab0051002ac04a400ab0029002ac00d400ab0139002ac03e40fc1003580a8800d60eea003583b8800d613a600358603800d601f200358703800d60c7e0c8e8014c391c005301290014c07f40053015b0014c378c00530cad0014c0d6c00530a3d03b64007e03fa001f83ba8007e006e001f86188007e0ee2001f83228007e01c6001f80ba8007e1816001f84c28007e121a001f80ad8274a000f0e470003c2f3c000f000f0003c1a9c000f03770003c0bac000f03210003c0c7c000f031b0003c001c003f0a35000fc0234003f0097000fc026c003f009d000fc269c003f001f0014c1dc4005307730014c1dd4005307770014c25cc005307fb0014c193c00530029001ac00d400ab003d002ac015400b70069002dc011400b70d2d002dc01b400b7079f002dc146400b704dd002dc30fc00b70cdd002dc353400b707b5002dc00dc00b7006b002dc038400b700e3002dc05d400b70a13002dc261400b7090d002dc1f8400b7015b04e9401560ee600558362801560eee0055836880156102a005583ba801560ee20055804680156134e005583ab80156013a005583fb8015613b2005583538015606ee005581ca8015611620055849d8015600e6005586958015616b20055842180156062a0055838380156041e0055813f801560eda005585a5801560d3a0055811e80156047e005587258015611060055869f801560f0600558765824da007b0e47001ec1dcc007b06c5001ec1ddc007b06d1001ec2054007b06a7001ec0ddc007b069b001ec1afc007b0707001ec1c0c007b0723001ec34ac007b0d2706d5400d6134e003583ab800d6151600358022811d200530e470014c1ddc005307730014c269c005307570014c1a9c005303950014c0d8c00530029001ac1d54006b079f001ac1e8c006b0045001ac1b0c006b075f001ac00d4007b0aab001ec01e4007b006f001ec1054007b09a3001ec0514007b0149001ec016c007b0c73001ec35e4142500358723800d6196a003581b1800d60eea00358327800d60ee200358320800d612e6003583bb800d60ee6003584d3800d60eae003581eb800d61a760035849b800d601c20035806f800d6006a003d867f800f61a6e003d820a800f6027e0148801ac0d8c006b0e9d001ac284c006b089d001ac2954006b0903001ac274c006b013b001ac3024006b0dd1001ac2d34006b0dc9001ac00ec0fb500298723800a60eea00298327800a612e6002983bb800a60fee002984ec800a617d60029851c800a600d200298022800a61db2002983c1800a60a320029849b800a61d96002983b6800a6147a00298621800a606b600298110800a61426002985f0800a6025200298311803a2003f0e47000fc0c84003f031b000fc001c003f0a35000fc0234003f098f000fc1d74003f009d000fc1fdc003f09d9000fc28b4003f0a2b000fc2f3c003f000f000fc1a9c003f0377000fc0bac003f031f000fc0ebc003f03b1000fc1cfc003f073d000fc2dcc003f0ea3000fc1c24003f0705000fc0b24003f02cb000fc2eec003f0013000fc1d7c003f0779000fc3bdc003f07a3000fc0b7c003f02e3000fc1d54003f0d09000fc2f64003f036b000fc1d4c003f0cdb000fc0034003f0be7000fc007c0053055f0014c3114005301130014c00a4006b088f001ac21ac006b06cb001ac1b0c006b035b001ac0884006b0217001ac1e0c006b09af001ac2f84006b0789001ac1954006b0623001ac03a4006b0a13001ac0964006b0be3001ac00d41bbd) (ReplayFast.packedGroup 3 0x40b0025c1e740097007d0025c24ec009709a30025c01cc00970d2b0025c2d640097039b0025c0c540097020f0025c1574009700270025c138c009703170025c1554009701590005c002c009707750025c3a840097004b0041c042401070dcf0041c1d44010700ef046d402060ee6008183618020606de008183bb802060da20081840a802060ee2008183538020606e6008181bb80206072a0081804780206151e008181dc80206078a008183b18020600fa0081849d802060ece008184d18020600e6008183fb802061a56008185ac802061086008184ec80206062a008183838020604fe008183b68020616960081803380206047e0081844181e0a008307730020c36ac008306c30020c1ddc0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x830025c1f94009700810025c12040097040b0025c24ec009700730025c34ac00970b590025c1c1c0097020f0025c2d2c0097069d0025c08f400970e4b0025c012c009f004f02714020e134a008383ad8020e0eae0083825f8020e011e0a928025c1dcc009706c30025c1a9c009703770025c1f94009700810025c263c009704810025c33dc0097) (ReplayFast.packedGroup 1 0x8307770020c1b44008309150020c2054008307730020c1a9c008303770020c36ac008306c30020c01040097))))
def a20 : List (Nat × Nat) := [(3,0xff077833c082031), (5,0x5540e2021810806c02e014009a049010007c03a011), (15,0x1ac438814103c81c40c204d01e008003e01d), (20,0xed61c407302c015a07903881840b604d01e008003e01d), (26,0xd621c407c02000f206803081680a8050026808003e01d), (27,0xe046af2aa071010007903081700a003c017808003e01d), (30,0x1c407803941800ae0568274132031), (32,0x3880f0073039419e0c005702b41380900370100062018), (42,0x7101fe0f007503981ca0de06782b815a09c0488100062018), (45,0x10007903081700aa05001d808003e01d), (64,0x7101cc0e506002b415209003881b808003c01880bc03a018), (65,0x6002b8138090038810006201c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8f0043c1d8c010f07670043c0d8c010f07770043c1b44010f08150043c1dcc010f03950043c0dac010f00870045c1c8401170c430045c2fb401170eeb05a54021e1c8e008785478021e0ec6008783b38021e0fee008782128021e028a008786b78021e0846008783b88021e0c86008783ba8021e0c62008785fe8021e084e008780e68021e0392008780f08021e0cde008780fa8021e12ca008785188021e00be008780db8021e143a008780548021e0056008781ef8021e1af20087820f8021e025e008784e18021e1bf609d28020c391c008300070020c2f3c0083000f0020c1a9c008303770020c0c840083031f0020c0c6c0083039d0020c0104010f00870045c00f4011704990045c39ec011704810045c11dc0117008f0045c01140789008787238021e06ee008783bb8021e0d4e008785558021e06ce008783688021e180a008783ba8021e0ee6008783b88021e193a0087862a8021e1b1e008785398021e15a2008783608021e154a008783a08021e04be008786828021e06d6008783aa8021e0eb2008783ae8021e0ec2008783b28021e0f92008784f88021e00aa008780378021e1842008780438022e0116008d81e580236079e008d81e880236078e008d81e4802360c8a008d8337802360282008d8097802361586008d80a780236039a08e68045c023c011704890045c12340117048f0045c120c011704850045c19bc011706530045c05041dbd008783bb8021e0eea008783b98021e0ee2008781e68021e1b0e008782458021e14fe008782388021e095a0087824f8021e0946008780108021e0cde008786b78021e0ca6008780a08021e13c60087857e8021e02de008780b88021e0162008780578021e118a008780518322a00ab008b002ac023400ab0479002ac021c07990041872380106001e004183bb801060da20041848a80106180a004183b980106000e004181bb8010605d60041818e8010606420041818f80106179e0041818d80106073a004181d58010600aa00418020802461b1e0091836080246154a0091860e802460e820091819e802460122009780498025e00960097804a8025e0976009781ed8025e010e04c2804ac0254012f03d3004bc022407ad0095804780256013204b68049c0f04012704690049c023c08d9009181bb8024618aa009181b58024614e6009183b8802460fca0091804280246004600918025802461dba00918027802460122009380478024e0796009381e78024e07a2009381e38024e0c8a0c168048c2f9c012307550048c1d640123075d0048c1d84012307650048c1f24012309f10048c1ddc012307750048c1dc401230c4b0048c0f3401230d870048c29fc012304ad0048c127c0123066f0048c054c012301410048c04c4012308e70048c29a40123016d0048c0734012300b10048c075401230dd10048c2afc1305002381bb8008e18aa002386b38008e0eba002383b08008e0eca002380118024604aa009180468024608f20091804380f32011b00890046c023c0785002387238008e1ade002381bb8008e18aa002381b58008e14e6002383ba8008e0ee200238011802360112008d8047802361352008d81f28023607ba008d85f58023607f6008d81fe80236076a008d81fc8023607ee008d85eb802360f3e008d8337802360efe008d80a9802361c86008d83ad802361c0e008d83af802361936008d83b1802360c56008d8314802360ece008d840c8023613a6008d85638271200470e470011c1f24004709f10011c0ddc00470c550011c0dac00470a730011c1dd4004707710011c28d400470c4b0011c361c00470a7f0011c1d9c004709db0011c2774004707990011c19bc004707630011c1dfc004707c70011c054c0047075f0011c27cc0047075b0011c1d5c00470bd70011c008c011b0a8d0046c390c011b0e070046c326c011b062b0046c18a4011b09830046c2b1c1c71002387238008e146a002383b38008e0ec6002383af8008e0eb6002381bb8008e14e6002383e48008e1896002383cc8008e02a6002384ed8008e0efe002383378008e13ba002386b78008e18aa002381b58008e0eea002383b88008e010e002380108008e1552002382708008e0ea6002387038008e19b60023864d8008e006e002383158008e0046008d855383832010b0e470042c0ddc010b0c550042c0dac010b0a730042c1dd4010b07710042c263c010b075d0042c1d84010b07650042c1f24010b09f10042c0214011b008b0046c0954011b00910046c023401270a350049c312c0127057f0049c361c012705790049c160c012704e70049c1d9c0127077f0049c19bc012701530049c1d8c01270e070049c1d7c01270c9b0049c1e8c0127062b0049c18a4012707550049c2a9c012709830049c346401270ac7071a402461c8e009184c7802460eba009183b0802460eca009184d3802460eae0091862a8024606d6009183b9802460d8200918539802460eee0091836880246102a009183ba802460ee2009183538024617d60091820980246151a0091820a80246082e00918207802460eaa009183bf802461862009183378024602a6009183d1802461c0e009183af802461936009183b18024606be00918315802460ece0091835f8024613a6009183838024614be009181b8820da011b07750046c1dc4011b00990046c009c011b099b0046c146c011b051f0046c1474011b04dd0046c1e8c011b01530046c19bc011b005b0046c1d7c011b0e070046c1d8c011b07670046c274c011b015b05744022e134e008b83ab8022e0916008b85458022e013204748042c3154010b036b0042c29cc010b07710042c012c010b0be70042c1224010b048d0042c123c010b0edd0042c1d54010b06450042c1e8c010b075f0042c013c010b048b0042c305c1345004f83b98013e0d82004f85398013e0eee004f80378013e04e60eda8025c1dcc009706c10025c3154009707770025c1b44009708150025c1a9c0097093b0025c01cc00970d2b0025c2d64009707070025c08f41695) (ReplayFast.packedGroup 3 0x2780228009e00be002780478009e159a002780138021e0ab6008782ae8021e0aa6008783ce8021e0f82008780fa8021e02fa008783b18021e039e008784658021e0736008780c28021e1452008781138267a00bf0771002fc190c00bf0775002fc18c400bf0777002fc1dcc00bf0395002fc102c00bf0a8f002fc108c00bf0425002fc107400bf0d6f002fc1d8c00bf0767002fc1fdc00bf0087002fc2ff400bf0427002fc072400bf01e1002fc19bc00bf01f5002fc259400bf0a31002fc017c011b01b70046c02a4011b002b0046c0f7c011b09eb06e44022e1c8e008b83bb8022e0da2008b840a8022e0ee6008b81978022e0e42008b851e8022e17da008b85a58022e049a087a8043c391c010f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c3002fc1ddc00bf06a7002fc2aac00bf006f002fc011400bf0771002fc190c00bf0363002fc1b4400bf0815002fc28a400bf0837002fc089400bf0371002fc2ef400bf0c8b002fc1c0c00bf00a3002fc2d2c00bf035f047c4009e1c8e002781bb8009e0116002783b98009e0d86002783bb8009e0d4e002785558009e00de002781b18009e00f2) (ReplayFast.packedGroup 0 0x2fc391c00bf01c7002fc070400bf0d6f002fc1dcc00bf))))
def a21 : List (Nat × Nat) := [(17,0xe204041f80f8078030415c0a804802000fc03c01880bc03a018), (19,0x1c407f83c01cc0e506f033c1800ae05682a413a0710370100062019), (32,0x3880ff077833c062018), (37,0xe203981ca0c105802b4152099), (39,0x1c408083e81f00f007303941920c105802b415209f), (42,0x3c015c0a804c0240062018), (47,0x7102f20ec07303941600ad05482740dc0580178064022008), (66,0x38810107e03e81f00f007303941820ae056827012008001880b803a018), (69,0x1c407f83f41cc0e505802b415209d), (73,0x7802b813809804800c4038018), (74,0x2b815009c04801c406201c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d10002c3014000b07750002c0ddc000b07d70002c0dc4000b02990002c0a6c000b0bf70002c25d4000b09b90002c0164000b06230002401861c8e006185e780186001e006183538018606ee006183bb8018606420061818d80186073a0061818f8018605d60061800380186008200618001801861b56006184a38018600d20061851c801860da20061860280186102a006183ba801860ee6006183b880186063a0061804c80186147a0061841c801861dc6006183eb80186073600618383801860e02006181b88018605320061814d801860d7e006181af8018600c20089833d802260d420089803b80226000a0089811480226181a0089856d8022604b20089814082fda00ef02ef003bc222400ef02e10435401861b56006183b980186199e0061802f80186000a00618177801861a420061816682222000b0dab0002c28e4000b035d0002c1dc4000b06430002c1dd4000b002b0002c026c000b06530002400ae0a4a002b8293800ae0a46002b8290800ae0a52002b80a2800ae02fa002b80fa800ae1572002b8092800ae039e08ca8002c1dc4000b06430002c1dd4000b06310002c026c000b00630002c35f4000b05590002c171c000b05c10002c13ac000b0d6f0002c0184000b01450002c19bc000b00050015c00ac00ef08f9003bc01dc011307a90044c233c0113062f040c4018e0ee2006383218018e0112006380318027600e2009d82aa802760aa6009d80a28027603ea009d855c80276024a009d80e78232a01370995004dc1d8401370765004dc1f24013709f1004dc29fc0137008902ae402660d4e009981bb802660eee009986d580266128e009980348026606c60099836880266122a0099840a8026606b60099810e802660442009986778026619ba0099802c802660fca0099804680266012e00998177802661a420099816680266004e009983f8802660dce0099848c802660d7e00998756802660e060888804bc188c012f0dab004bc28e4012f035d004bc1dc4012f0643004bc1dd4012f0631004bc3014012f0773004bc023c012f0091004bc0224012f0cf7004bc01c4012f0555004bc1574012f0553004bc1f04012f0159004bc19bc00750091831180246132a009183b0802460eca009183e4802460ed200918321802460c620091854b802461afa009182e3802460b86009182e4802460b82009180a28024602b2009183378024602fe00918002802460076009186ea8024611c2009181d6802460746009180db80246014a00918427802460f220091847c80246074e009180c18024603b608f2801dc070c007707bd001dc23c40077003b03c44023e0a4a008f82938023e0a46008f82908023e0a52008f83e08023e02b2008f83378023e03ea008f80c28023e03c207ce8046c391c011b06d10046c1a9c011b032f0046c1c84011b0bed0046c21ec011b06bf0046c1bbc12310059826580166097e00598044812e2008705250021c170400870da302e24009e05de0027816680b9a000709a50001c1d6c000707570001c1dc4000706430001c0d8c000707770001c1b4400070c050001c2054000707730001c1a9c000703770001c0e54000700450001c1b0c000700270001c000c008704210021c2a3c008703e90021c2854008703d90021c3a74008707630021c1d4c008707670021c1fdc008709d90021c010c00b30675002cc09cc00b309ed002cc1f5c00b30315002cc1c1c00b30701002cc1fac00b30087002cc1a4400b3068f002cc1db400b30b4b002cc2d6400b3027d002cc09fc00b30919002cc0d5c00b3086d002cc273c00b30c5d002cc2f5400b30783002cc04f41d8d004387238010e0ee6004383618010e0d4e004380228010e06c6004383bb8010e0da20043840a8010e0eea004383b88010e00de004380438010e1346004385148010e106e004381ad8010e0532004380108010e00be0043862e8010e17aa004386168010e0086082a8010c19e40043067f0010c223c00430703035f4000e1c8e000383b98000e0d86000381bb8000e0d4e000380228000e06c6000383bb8000e0da20003840a8000e0eea000383b88000e00060021825f800861d3e002180108016600de005980438016614520059841b8016606b60059814c8016600b2008d833c802360cfe008d8447802360e0606be802cc1b0c00b3006f002cc154c00b3098f002cc1e7400b30763002cc1d9c00b307f7002cc276400b30363002cc2ef400b3030f002cc1e0c00b3005f002cc051400b304e3002cc2a8400b30043041540086131e002183ce800860ec6002183b3800860fee002184ec8008600b20021867b800860d8600218321800860da2002183538008606b200218139800861b3e002185038008613da002183eb800860aaa0021818a800860fd600218348800860d1e002183b68008604fa00218436800861b32002182718008600860ec68001c1dcc000706c30001c0ddc000706a70001c0114000703630001c1ddc000707710001c023c000700210001c132c000700030046c0c44011b006f0046c253c011b0b590046c210c011b06750046c0d5c011b027d0046c36f4011b0ec10046c372409d5000387238000e0ee6000383618000e0d4e000380228000e06c6000383bb8000e0da20003840a8000e0eea000380438000e0b82000385148000e106e000380018023604e6008d814c802361b7a008d82758023600be008d833c802360cfe008d8447802360e0606be802fc333c00bf0ce7002fc08cc10d9002787238009e0ee6002783618009e06ee002783538009e008a002783b88009e0c86002781b18009e0eee002783688009e180a0027840a8009e0eea002785558009e00f2002780378009e0116002780138017e0ab2005f82108017e0b8e005f82e48017e0b82005f80a28017e0cde005f80018017e010e005f85148017e106e005f802f80236044a008d814d80236177a008d81cc8023611c2008d846f802360746008d81d68213a010f06c30043c1c1c010f07010043c2d2c010f0b590043c19ec1779) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd21003bc018c00ef0839003bc3b8c00ef0701003b4018e043a006386778018e19ba08fe8002c391c000b06a70002c0ddc000b07770002c000c000b0dab0002c251c000b00690002c28e4000b06d10002c2454000b07750002c2104000b00050031c28a400c708370031c223400c7035b0031c087400c702210031c0a6c00c7094b0031c016400c706ed0031c1f9400c7087b004b400160d4e000581bb800160eee00058001800161b56000584a38001600d20005851c8001606ba000583b8800160c8600058602800160eea000583b98001607360005818a8001600560005804d800160ca60005803180016000a008981ad80226043a0089811080226012200588002c36ac000b0a390002c1ddc000b) (ReplayFast.packedGroup 0 0x2c09e4000b02770002c001400ef))))
def a22 : List (Nat × Nat) := [(1,0x7101fe0f007303941bc0cf06002b815a0a90370100062019), (2,0x7101fe0f407803bc1d40e6072837819e0c005e02e416e0b005702b414809604a024411406e02000dc062019), (16,0xe505e02e01640b0054829011a085), (19,0x6f033c1940c9048823810e04e), (21,0xfc07c03c01980c806002a00dc06c02000e0050019), (29,0xaa817904502100e805c01e00ec070032014807402800c), (33,0x2300f007003201800a8038010003a019), (44,0x78030015c0a804e010006201c), (47,0x6f033c17c0b704f8268114084), (48,0x7101fe0ef0678300170031), (49,0x67832415a0a604b024411a088), (67,0x3b41ca0c805e02dc1640b005682a4130090), (70,0x3fc1fa0e607282ec1700b20568270130084), (71,0x7e03e01e00cc064030015004001e00a003a019), (77,0x7e03c01800ae03e0100062029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1950 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1950 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1950 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1950 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1950 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1950 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1950 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1950 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1950 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1950 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1950 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1950 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1950 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1950 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1950 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1950 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1950 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1950 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1950 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1950 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1950 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1950 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1950 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1950 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1950 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1950 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1950 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1950 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1950 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1950 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1950 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1950 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1950 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1950 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1950 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1950 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1950 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1950 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1950 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1950 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1950 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1950 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1950 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1950 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1950 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1950 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1950 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1950 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1950 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1950 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1950 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1950 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1950 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1950 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1950 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1950 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1950 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1950 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1950 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1950 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1950 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1950 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1950 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1950 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1950 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1950 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1950 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1950 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1950 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1950 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1950 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1950 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1950 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1950 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1950 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1950 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1950 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1950 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1950 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1950 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1950 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1950 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1950 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1950 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1950 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1950 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1950 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1950 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1950 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1950 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1950 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1950 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1950 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1950 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1950 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1950 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1950 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1950 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1950 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1950 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1950 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1950 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1950 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1950 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1950 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1950 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1950 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1950 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1950 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1950 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1950 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1950 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1950 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1950 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1950 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1950 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1950 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1950 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1950 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1950 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1950 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1950 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1950 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1950 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1950 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1950 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1950 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1950 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1950 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1950 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1950 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1950 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1950 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1950 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1950 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1950 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1950 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1950 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1950 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 24, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1950 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8920) : outRef i%2≠0 → outRef i/2<1950 ∧ newAt (outRef i/2)=i := by
  by_cases he0_70 : i<4480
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
    · by_cases he35_52 : i<3328
      · by_cases he35_43 : i<2752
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
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
        · by_cases he43_47 : i<3008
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
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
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
      · by_cases he52_61 : i<3904
        · by_cases he52_56 : i<3584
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
        · by_cases he61_65 : i<4160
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
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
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
  · by_cases he70_105 : i<6720
    · by_cases he70_87 : i<5568
      · by_cases he70_78 : i<4992
        · by_cases he70_74 : i<4736
          · by_cases he70_72 : i<4608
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
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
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
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
      · by_cases he87_96 : i<6144
        · by_cases he87_91 : i<5824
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
        · by_cases he96_100 : i<6400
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
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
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
    · by_cases he105_122 : i<7808
      · by_cases he105_113 : i<7232
        · by_cases he105_109 : i<6976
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
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
        · by_cases he113_117 : i<7488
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
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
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
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
      · by_cases he122_131 : i<8384
        · by_cases he122_126 : i<8064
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
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
        · by_cases he131_135 : i<8640
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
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
          · by_cases he135_137 : i<8768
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8920 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8920 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8920 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8920 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8920 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8920 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8920 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8920 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8920 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8920 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8920 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8920 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8920 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8920 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8920 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8920 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8920 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8920 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8920 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8920 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8920 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8920 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8920 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8920 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8920 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8920 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8920 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8920 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8920 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<8920 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 30, newAt (1920+i.val)<8920 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1950) : newAt i<8920 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
