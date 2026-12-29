import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x370d61437294f19e18b7c585cbb9472cbb3547551e25ed06b25c54ec1e1113d1d5d3169f3a7ad9e6678310167ac9e627829e481cc1acc6e72a646812b0cc8a29fa781375a7969e008ee2eb833e2ea8ba79dfc8e725b495d06fc95f06f450d0c484010fd83ef0c182be0abc2aa0aa4188 else 0x6290b4a69147c31ed87b81ef87bc66707b462687b763ce8089e284fe630453e62f440f103983760d035b62f98b662d42c960a82c86091823076585b6144142050583c60d813d60bd82d9ff67ec9f867d29efa7b19e7678738c8e6e5b493fe56116833710dcb4cb54f23704dd24cd951b) else (if page < 3 then 0x5a61a7c69c563058f5a705909a746cea84ea11680b9f5e78d6975b93693152c54d9a4b54e5a4e6c86844a02a7e69ed678c6c9934c670d9c567219c24a3928b461118346418ae46318ac462d8ab6c6682fa0267e59f567c29ed27a09e2da58378d9b533a990233a4ce869a8b3d2d40b3c else 0x89022ab7f15fc27f2e1527f0e219853221b7ab62167aae2138849eaa7686154767614a766e1478519d9a7f31e987ef9fb77601f357a0de3278b5e2f736dd6f75b9ad06b45ad96de579b6b6db7a6b71b7d6e9e853a142847a0367c65bd5a966d4d6f6a13e846a0327e89f627b79e8e78e)) else (if page < 6 then (if page < 5 then 0x8c8980693425078b0a482941a20157795f1578d5df592a223906e21f84d94bd53554c753015468e220cc91120ae82ee47f82ea3cc90ea0a790e5fcf7f623839059fd47b164187b124149045ec19041db676d638576d1db28de9db18de6079870602b896e044810e18e8ab605486ae1aa else 0x9afe7379b027389272499926a49b928269591be6999cf672f8c9632a8cb26a78a222918a6268f8a521ed87da1f39b76687839e69d9955fb067499cf67419d17d3262299bdeca99aa669793263f6115844613184b61262e75d6176d5d657fc60217f88c7580a5fe6320601631a60317fa) else (if page < 7 then 0x6c1dadf6a69a8169d5a62693da3367f590d62c16fd5a6959551994484db1290475119241dd0173cd0dfe33acbc02d5098424047ca15104130d702d10768148980a6079812608982a6059826716982e60d9d567039616587964e6fc961a59296566f09cea73b946251a948a6e494866bd else 0x27289c927209c626e09b626909a2268499f217c85520f481e190c642190464018f063b18e863518d063318c4626187861717805de17705d117405cf17345cc16ac5aa16a45a616945a3166458f15e057715a854c5dd66136085bc46f09bbe6eb5ba96e55b916df9b576d11b3b6cc1b22))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3464d183458d0d3430d0a3424d08341cd063414d0433f8c7331c8c7131c0c6d31b0c6b3194c64318cc613128c4330bcc23303cc0d2ff8bfd2fe8bd52f50bd32f40bc329a4a672998a612980a5f2970a5a295ca48291ca442904a3e28e8a20284ca0027fc9fe27f09f727c49f027a89df else 0x568d48d4bad24048fd23e48f123b48e923948d523448cd231487d21847f11fb444110e4421107441910344050fe43d10f343b50e543850c2424d092424508e4234f953e1cf7a3db4d863610d823604d7e35f4d7c35e0d7735d4d7135acd693594d603570d563508d413478d1d3470d1a) else (if page < 11 then 0x3361276332968a49d55fd334127057f0b3145ccb175628b3045c94ef2c9916d23fc0015a648fa565101056090033d80f523d448e820287fc0d0433f0c601c20d201c9064688ea201b976d89ab76ad9ab26ab5aac6aa18ec637588d6231889620d88161bd86d61b186961995c456b15a6 else 0x954e1da8fa21d28f8a4ff841a35d955a358953e4ea93a24e6938dd258d39d077415d047abde9a7a2de897a19db7767dd88760dd7475c5d247419ceb73a5cde7371d7a737dcd168c5b8e6e15b826e051d36ce1b3441cd01260fd83e3ea0fa73e98bbc26048fc60f583b60e9a2621d086a)) else (if page < 14 then (if page < 13 then 0x841cd1f2964d7335d8914342cec64409750261838c5add6bd84bd76c62666d09b4a7299d4a41e908a6769cfe4209cfa73c8e3e6458e366449cc235a98ca63198c27319c9a72299ce22988a26f8858e1629b8a64285866dc98ba62d9b2e6df9b326c8732226696c627b913256889c2567 else 0x5dc15f66b35a0a6648c7829b1b176bd9af5699da2368898f06de1b336cc805b6249ba06e99773977d71565f656457ea4fc539dbc16ee688da21e87fa1fa87da1ee87aa1e6878a1de876a1d687359d5d64829252d7be8590873a42b7e7575c9a72696998dd469274e522448d9f05e6653) else (if page < 15 then 0x7c15eb0732895b6f255bf9194a2926a99076b9688494061207340c7929b4a686ae9b9e85add537e99f996fc80379a6def98d9c15f7b4dcfd6e758d959c9ae64654f3866f8cc16c928815d7d9bf931e2a179e1e679b6a70e1f80f463d10f3f1fa07e723308c823408c9537d2fe490d113 else (if page < 16 then 0x7875dec7701ed476fe30f8c4e4c8931a5437799fe297365cf9745f747da5f847599df8992e39e8e8239c991dff57fddff699ea4297c3a33b6fd1bf390aa42877c5e7298066fe94a9d398b4c262020d9b7a22d5353f920898f44fda552974b8bba0eb17d6199022ce2693ad65055fa558 else 0x55f56b85ae846e11b4476123d9e54f8d3e4083836808d088008b4385229838d07d5d1c7469fa974b64cb965258a962de1b843a0f97b95d4785023159acdeea7b91cd2780e37379ea4097c9da76882e5cc96aa5d2992a171694e23188ca67888cdf6d7e5df988da24cc9ad24c30f5a311))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x3dadd119601fa095fe03846025738c097487e7d7645d95de026202e505bc2e405d816e88925fd7995d5275764f77999e639bd1e649579d557551c739b18e780e3caf822747901ba487e55e56610cb92805d25f6c18595766a1d67d59d0ec36788ece3b04fbf3f703c109cc26f55c1571 else 0x4a95244445189363c58f249151156651acc69a177257e14e14c01894682d0994269aa16349a026839676961153124123480e5d2e15d6dd3c90354b26050fd184d4aad40808a45ce82763eed56546d51ad46d095946d8ba14150b9e255817b25446fa587e51592bc1a476c10c958d5ea1) else (if page < 20 then 0xa214fb521e9b146cf81fb23d5ee109f08aa1918f37681c39347c1acb0e7029766ac79c0a5928961cd87466f5d3b10b026e2024fb6a22422c1c7008578003806b8d86721fc73267f842a3ed08796e1e88c1d99a036848367669c02f07d1a5658cd634868e3125af031c74fda0f6a78ddd else 0x558c74f37b62c5534dce12419a4a29d15216ed5b6f16b057a2738bdd26b4d106db111287952f452a22819a4cfb71f484d74dd422740701e43a1c6c122803ce0decfd21a95a20117c6623a15740589974d5d4a2f745c4fe370f95f0655def753262b766a03310d15b746b913d4231829a)) else (if page < 23 then (if page < 22 then 0x7315b092d3c10885d4a9b13cdcd46c126d4378174c6098457815cea245951667ebd5d97e1df8d5b4539a0301fab66f06a18e5dd576ba4e6f2bf06c30d882a51e0472c39fc9052bacfc208581e01e146880df071a2b9c50f32a0f3903200b53ac53882d747423ab45954f89768082563f else 0x5b78d20191c98b2f70a6e6804d8c31e95d23d3cf5033bccee8ba5e0183b22b28aa131864b473d6e265473bd174f2295a3d2095dc81a1c65b1e94cdf554d6624f5e6d68bcdb9b9920eb32a924b17ea92a60849b08668e72d0529d3e9cb15e19b5657274f55721a247de555842110a03ac) else (if page < 24 then 0x463501824008f26a7597f8e422037c35d02509198564b21051f1152e3cb517f3ef24007e40f8968f03db6a946b70f180457498e249818fbd9675b769b801431af9ae1114e34d32f8dd76eca5a81d0c6f092554c19cac43468dc38e39c1a0d59e8c1c208d9c09451e397fae0f06db5a5b else 0x3c323563c5e0687439f7353d8cb6605e36d57d0be37b7a6c3712c0597884e58361c0583cb89ae2f889d0290d2ed8ad9c3969414987dc9d4b7881c357525c3070ea5097531c371fedc3c6f2c14b67918158db80925ac96a43a0a5c633b15ec5579d5e07f1e1132bd3d25ce57667338722))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x2d4c8a745f0b5b97be5c07c78a8f110c6c87088c7c0ddd802715111b8f38b1435e9024515d45652e4567547223b5e4d7922a858037e895336ac5ba497fdb668065b673614d7f6ac0d0f51654586ad67201f44e9c1b1090f753944136a5dc977922d77c3079d1d3074b3cae4903c64f1c else 0x1121a053a865bb6e88e997c51c2509017e64e55b1aa209aa37e3dc925b3e3957a30549458ca9f2a7429b1a988a1447c6780b7c370388c74032606ef5ce041e4570e840ed07563aace65330101a108c2006f7200e8e501610c30ae852cc41a22be5c8869cb5733083a41b1c3132c60cc4) else (if page < 28 then 0x74312e6461cfb119c86e86e8d7515350ce251ad66906c169c9004afe42763d584a974a6b5628d9625161502dbfb75f1d8b08889975ffce597dddf718afe5710e114a066907c088262e668ed40774a0caa57b94c67c69d92360d3871d1667985962726dcc0127aa2494843020d68d1cbb else 0x8a99cb38bd2012878e50b70b59ce71a61b886a5caa96f61a670bdc2b7eb62d0922a74c924a2af6b89fa39a2defe7bfced765b1c2a9cd64e29b1630e927e49e7e0e0fd8b766a085825b76d6e21d9ab1b806dfe6a18b7a6ad907e4988b626c19c7a1e888163fd519e88f6dee5ad09165c1)) else (if page < 31 then (if page < 30 then 0x86b059293844171055bed9155d681bacf1e7e9d5cc73d1d108041cf38405ed5576df5a4991c4a3f9dcec71413a7939408a6c0dac793b9c198b50f1493825ec59b4c5f7965e5774c408d70b9f761ab65118598748274467a1d44f2c08860be1bc867181a5cb67e96308949e60c9695eed else 0x2efd92f1c9dde592de5f192c873386204467bad019651d9623179f9b5b7dc6e8dde40e7735d4f833a05888c143080b5c66777140a74b15ef5055ccf7e8541f7eb1dfd37a8bd188fe60e6c9687277c859797d90ba2f64152a1c4ed042c12f547bccd561c073b1cdd00b2732198462a245) else (if page < 32 then 0x89e623a53590881efd47853091da89acaec42264ad1daa50533841db73c17fe537a2061cd1cbc31dd5e597f197919e50bb40b55301bc562e3ecc6456e71bb4459da3e23bdaaa1dd466d76e0eca3a9caa366764254ea60644df64264f659ad4aa52a84a5d3b63794e176abde121a499f1 else (if page < 33 then 0x2af17eb6ede2c155e9abd2a4c09a2bb981085d165e633cd8e1f756c751a8a2b7df17e151d95f59a695cd79a62bd8b954748ae45e22f10ae084c23c98f6e20891dd4db55624c91189b567e2969b5745c0c6dddbb36eb95f331d91de2f255d52f791eb533a52857295e9894622f89dcbe0 else 0x28924e353855a84d8a923e493451c65049b93801cf864c1070a4a38f9f955b262465f9de6c02846771a0d39e68b1aa26af86bf2be96d85b5d5cf5689a986855c38633937e941222c))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x874467e5c4556476028ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff462d4bfa3fd733464541757f8f3a5cc1d413be9a1a3c0a8ff053dc8da3fdbd95cc44417124f397d317355ca9e2b75ecf045ea4aff0351e5da3fd4cd48acdd843a187b3ab57375cbdd865c268ff76497025ca573600046c5 else 0xa3fca1ca3fe8ff95dd5fba3fe8ffa3fd261a3fe8ff787481b71224ab351d1bd46846b21a3cbd45b2660aa3fe8ffa3fd448680c2a67b78507a3fe8ff5b45a7f5249cf2242df023ce28ff58b40af1bb96d0581e2e04ae072c1b18f1b7699ec776968ffa3fe8ff0de68ff5ce630f78f9e5b) else (if page < 3 then 0x508dc1aa3fd6821f9d6ce6a28b5ba3fe8ffa3fdf3fa3fd18a67f4963a3fd960a3fd7c057f28ffa3fe8ff793a8ffa3fe8ff55e95bc4ad581fa3fe8ffa3fe4eea3fe8ffa3fe8ffa3fd96b57e9d73a3fd1f60b6a8ff1d528ff1b9a8ffa3fe8ffa3fe8ffa3fe8ff461d18661f14d2a3fd12e else 0xa3fe079a3fe8ffa3fe8ff391e8ff93828ff6fe68ff321e8ff608654d53528ff275e8ff5c0e5d6a3fd701a3fdfd5a3fd81e4641cb9086dedd377e009a3fd4d6702a8ffa3fe8ffa3fd2b9a3fe8ffa3fe8ff71ce8ffa3fe8ff4ade48d6849603572a8ffa3fe8ff482e8ffa3fe8ffa3fdbfc)) else (if page < 6 then (if page < 5 then 0xa3fe8ffa3fe8ff7cdc29325568ffa3fe8ff534e8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fd6eda3fe8ffa3fe8ffa3fe8ffa3fdb2aa3fe8ffa3fe8ffa3fc1f1a3fe8ffa3fe4eba3fd498a3fcea3a3fe8ff08928ffa3fe8ffa3fda6ea3fe8ffa3fce79a3fe8ffa3fe8ff7f768ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fd2c5a3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff) else (if page < 7 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff) else (if page < 11 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe2aca3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fda80a3fe8ff)) else (if page < 14 then (if page < 13 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff) else (if page < 15 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else (if page < 16 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff) else (if page < 20 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff)) else (if page < 23 then (if page < 22 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff) else (if page < 24 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff))) else (if page < 29 then (if page < 27 then (if page < 26 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff) else (if page < 28 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff)) else (if page < 31 then (if page < 30 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff) else (if page < 32 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else (if page < 33 then 0xa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff else 0x28ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ffa3fe8ff))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x10407e03700fff02080fc0770407e03b00fc101f80ec06f3b088ce817407a01e00ec06402a00d5d81ec07e03bbb01f80ec0377603f01d80aff01d80ac037fc0ee03f01bdb81dc07e037b701f80dc02f6e03f01b809ff01b809c02f6e03f01c80df880c405a011e203101680a7101680a4023c4082031017cb42532d08ecb42332d088ed016809401b2908eca423329088c9c22fb80a404e007c202100c80470808403a011c202100e8066100e80640238404201f00ce1010807c03b0807c03a0198f8447f817c07e01f8e84663a111ba01d00d8057f01d807c0376c03e01b005db01d80740376c03e01d00dc642236403201700afe03700f805e100f806402f5c032017003d700f806402ff00c805c00f3c03e011007cf008803c0173405a01d006cd016804401b6807402200db403a00d005c9014806401324052011004c900c804401348064022009c8044012007,0xa750a470a1909eb09bd09a70943091408e508b60889085b082c07fd07ce07a107720744071606e906bb06a5068f067906630635061f060905f305dd05b005820554052604f904cb049d0470045a042c0416040003d203a503770349031b030502d702aa027d024f022101f501c70199016b013d011000e300b500870059002c0000) else (0x790308164093840b205700cf903081640afc40c2051008f10288124023840a204d008f1028813c023840a204f008f1030814409f4409e049008e1028813c0934409e04d008e1028813c09b4f0a0d3c2234e03701780a004f025011801d9e06f027812f3c0a204f007e7814409e04bda04d0228036e813408a00dda05d02681176814409a045d604f025802f5816c09e04bd604f026812ed813c09a04ba20490228026c81440920459204702280274812408e045b204902381173813c08e007ce057027811eb813c092047c5032811400b8a0550228017140ca055022e2815409a045c5024811400b8a0650248117140aa049022d0427741097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001050018008002080f807803801060820408203fc102080fc0638204101f80e70408203f01eff01f80dc03ffc07e03b00fff01f80ec05ffc07e03b01bfe03b01b807ff810407e01ffe04101f80bff810407e037,0xb3f0b110ae30ab50a870a590a2b09fd09cf09a109730945091708e908d308bd0859082a07fb07cc079e07700742071406e606b8068a065c062e060005d205a405760548051a04ec04bd048e045f0430040103d203a3038d03770361034b0335031f030902f3028f022b01fc01cd019e016f0141011300e500b7008a005c002e0000)) else (if page < 3 then (0x3e81ec0da03dfa07b0368177f81ec0d605bfa07b02d80efe81ec0d603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc8506f2129bc8447c81dc0d20598103f81e40effc0ee06702bf903b815c06fe40ee06701bf903b819c0affc0f207701bff03c81dc0affc0f2077033dc42c3710a0dc425b7108edc4223c40de06d034ff037813c05ffc0de067027ff03781ac09ffc0e206f027f1037819c09ff40e206d016f103681ac05be40d2049014f10348124053e40e2069014f903881a4093e40d2067014f9034819c093c40d2067014f1034819c093e40e2069033d8429f610a0d8425b61094d8423f6108ed8423361088c081840ba059c205f027807ff81840be04ffa06102e8077e81840ba04dfa05d02d8077081740b601dfa06102e816fc8164092019f206102c806708164092019,0x9d209a409760948091a08ec08be089008620834081e080807f207dc07c607980769073b070d06df06b1068306550627061105fb05e505cf05b9058b055d052f050104d304a504770449041b03ed03bf039103630335030702d902ab0295027f02690253023d0227021101fb01cc019e01700142011400e600b8008a005c002e0000) else (0xc1050827c13b820bf050827f7c13e097047cf826c12e08fdf050827c11fbe0a104f825e8413e097047ef828413e09ba104f826c12fb60bb04f826eec13e09b045ed82ec13a09bbb04e826c117b609f04e826eec13e09d04dcf827413608bd705b825c10fae0b704f825edc13e097043eb82dc132097b704c825c10fae09f04c825edc13e09904bcf826412e087cf057827c11f5e09f047822f3c15e091047d7827c12208f9f048823c10f620ad0488236b412208d045d882a4122089a104c824411392099048822724132089042d4824411208799048822410f020790388186040fa071030c081f40f20618103e81e40e30207f0308106040fe079030c081fc0f20718103f81f40c30207f03e81c6040fe07d03cdfc2fb7f0b8dfc2c37f0a0dfc23ffc0f607701fff03d81dc0bffc0f6077037c081fc0ee03fbe85c6fa161be8506fa12dbe84a6fa11dbe8466fa111,0xa780a490a1a09eb09bc098d095e092f090008d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e105b205830554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029302640235020601d701c101ab0195017f0169013b010d00df00b0009a0084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x80830417a0a1c105e82c40830106082f4163fe0bf05d82defc1760b704fdf82ec16e0afc105f82ec16ff40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f40bc05d82c815409a01d7d82ec13603bfb05d82cc137f60bb05982aeec1660ab04dfb02f81700b7059029812d7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02f81700b7053025806dee0b705380dfdc16e0b3053f88304162091f106082c415b820b10568247c41620af048f883041620afc105882bc123820b105782a7c41620af056d882bc15a091c105882bc15b5e0ab053823fbc1620af047f782c415e0a7ef05882bc157620af055823fac15e0ab045f582ec15e0abbb05782ac117d60bb05682afac15e0ad055d782b415608bbb05782b4157ce0b7053821f9c15e0a7043f382dc15e0a7b7057829c10f6e0a9053821f9c15e0a9053d782a414e087b705782a414fc20c10508247841820a104ce08284132091e1060828413bc20a104e82470414209d048e0828413a099e1060828413f820a104f82478414209f04ce0828413e099,0xd480d180ce90cb90c8a0c5b0c2c0bfd0ba70b510afb0aa50a4f0a2009f109c20993093d08e70891083b07e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x8083c41da0d18083c41da0e98083c41de0d18083c41de0e9ff077833c15fde0e706782bfbc1d60cf057f883bc19e0aff1077839c15ffa0ed0728337f41e20ed056fe83c41da0cdfd07883b41d7f20f1074839f841b20d1050f0837c1b20a1e106f8374143fe0e106f833ff41ba0cd04efe83741aa09dfd070837413bfa0e106e8337f41ba0db04efc8364192099f90708364133c20d906b8267e41c20d906bf883841a20cdf1068833c123e20e1068833fc41a20cf064f703781a00cf065031811dbe0cf047813f3c18e08f027e7832c11e04fd1067823c09fba0cd06282377419a0cb062f5836c19e0cbcf066832c117d60cf066832f6c19e0cd065ec832418a089e706b833c18fca0c504281175418a085022f2835418a045d5066831408baa0c90628116000c105f02f01700b00506082f81780b805802800810006082f81780b80580102000c105e02e01600a00204041820a1020c041820b1020e082c41420418083041620a1808304172041c105c82840830106082e4143820b90588107041720b1050c041820bd020e082f4142041,0xc900c600c300c000bd00ba10b720b430b140ae50ab60a870a580a2909fa09cb099c096d093e090f08e008b108820853082407f507c6079707680739070a06db06850656062705f805c9059a056b053c050d04de04af04800451042203f303c403950366030f02b90262020b01db01ab017c014c011c00ed00bd008e005f002f0000)) else (if page < 7 then (0xe5032f081877c0bfba05ddb02dec81675c0afaa055d1028e68137240937e03fbd01edc80e6cc06762031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083c41c20c18083e41e20c18083f41c20c18083f41e20c18083f41f20c18083fc1c20c18083fc1e20c18083fc1e20e18083fc1f20c18083fc1fa0c18083fc1f60f78083f41da0ddfb075836c177fe0fb06d82effc1f60eb05dff83ec1d60dbfd07d836c177fa0fb07582effc1fa0fb05dc041f20e906cc041f20f5074c041f20f7074fb839c1ae0b7ff07b835c16ffe0f707382dffc1ee0e706bfc83dc1ce0b78083c41d20d1,0x828081307fe07e907d407bf07aa07950780076b07560741072c0717070206ed06d806c306ae06990684066f065a06450630061b060605f105dc05c705b2059d05880573055e05490534050404d404a404740444041403e403b403840354032402f402c5029602670238020901da01ab017b014b011b00ec00bd008e005f00300000) else (0x1fc09e04c01f803c018fc04f02600f801e00c7c027813007800f0063c013c09803800780315809e04c00b003c018a804f026005001e00c7f027013007e00e0063f013809803e0070031f009c04c01e0038018f004e02600e001c00c67032009c048009f802e80e003a009fc02b00f002c009fc02780f001e009ff03f012007e03e0043f81f009003f01e0021f80f804801f00f0010fe04801f80e6010fe07802400fc0700087e03c012007c0380043e01e009003c01c0021fc0e004801f80c0010fc07002400f80600087c03801200780300043c01c00900380180021f80cc04801f0098010fe06402400fc04800866032012004c0240043f815809003f00b0021f00ac04801e0058010f005602400e002c0087f02a012007e0140043f015009003e00a0021f00a804801e0050010f005402400e00280087002a01200600140043f813c09003f0078021f809e04801f003c010f804f02400f001e00878027812007000f00438013c09003000780219809e048013003c010ac04f024005801e0087f027012007e00e0043f813009003f0060021f809804801f0030010a804c02400500180084f024003c01300867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067,0xee90ea00e570e0e0dc50d7c0d330cea0ca10c580c0f0bd30b970b5b0b1f0ad60a8d0a440a0809bf0976092d08e4089b0852080907c00777072e06e5069c0653060a05c10578052f04e6049d0454040b03c20379033002e7029e0255020c01c30187013e0128011200fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x38015809e03000b003d9c0ac04f013805801ec8056027809002c00f7f02a013c07e014007bf015009e03e00a003df00a804f01e005001ea804f01cc05001ef005402780e002800f7002a013c060014007b3815009e02700a003d980a804f013005001ec8054027809002800f5602a013c02c014007bf81f809c03f01f0039fc0f804e01f80f001cfc07c02700f807800e7f02700fc07300e7f03c013807e0380073f01e009c03e01c0039f00f004e01e00e001cfe07002700fc06000e7e038013807c0300073e01c009c03c0180039e00e004e01c00c001cfe06402700fc04800e66032013804c02400732017409c02400e8039900b604e012006c01cfe05602700fc02c00e7c02b01380780160073f015009c03e00a0039f00a804e01e005001ce005402700c002800e7f027813807e00f0073f013c09c03e0078039f009e04e01e003c01cf004f02700e001e00e56027813802c00f0073f81f809803f01f0031fc0f804c01f80f0018fc07c02600f807800c7f03c013007e0380063f01e009803e01c0031f00f004c01e00e0018fe07002600fc06000c7c03801300780300063c01c00980380180031f80cc04c01f0098018f806602600f004c00c7003301300600260063f019009803e0120031c00c804c0180090018cc064026009804800c6402e813004801d00632016c09802400d8031fc0ac04c01f8058018fc05602600f802c00c7c02b01300780160063c015809803800b0031900ac04c0120058018fe05402600fc02800c7e02a013007c01400638015009803000a0031580a804c00b0050018,0x122611dd1194114b110210b9107010340feb0fa20f590f100ec70e7e0e350dec0da30d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x3301900ba0260120075980c805b0130090036fc07002b80f80600177f03f015807e03e00b3f81f00ac03f01e0059f80f805601f00f002cf805601e00e602cfe07802b00fc0700167e03c015807c03800b3e01e00ac03c01c0059fc0e005601f80c002cfc07002b00f80600167c038015807803000b3c01c00ac0380180059fc0c805601f809002ccc06402b00980480166602d815804c01b00b32016c0ac02400d8059fc0fc05401f80f8028fc07c02a00f80780147f03c015007e03800a3f01e00a803e01c0051f00f005401e00e0028fc07002a00f80600147c038015007803000a3c01c00a80380180051f80cc05401f0098028f806602a00f004c0147f032015007e02400a3801900a80300120051980c80540130090028cc05b02a00980360147f02b015007e01600a3f01580a803e00b0051f00ac05401e0058028f005602a00e002c0147002b015006001600a33819004e024008fc017407001d008ee816c03a01b008ee815c03a017008ff81f809e03f01f003dfc0f804f01f80f001efc07c02780f807800f7f02780fc07300f7f03c013c07e038007bf01e009e03e01c003df00f004f01e00e001efe07002780fc06000f7e038013c07c030007be01c009e03c018003de00e004f01c00c001ef806702780f004e00f78033813c070027007bf819809e03f013003dc00cc04f018009801efe06402780fc04800f66032013c04c024007b3017409e02600e803d900ba04f012007401efe05602780fc02c00f7e02b013c07c016007be015809e03c00b003de00ac04f01c005801e,0x11f211a91160111710ce1085103c10000fb70f6e0f250edc0e930e4a0e010db80d6f0d260cdd0c940c4b0c020bb90b700b270ade0a950a4c0a0309ba0971092808df0896084d080407bb0772073606fa06be0682063905f005a7056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 11 then (0x3e80f403bf407a02df405a01dfa04101ec101e80b7e80f4077e80ec03be80ec05b0407a03bf203900cf901c80a790148067c81040730407201982039014f901c80df901b8067901b80a7a8057a8097a80f7d00af501cf2025f4073680a404b5808e7011ca023e806402bb009d40272c03600bac03600bac01e00b9c02e0078c0171801ec00fd00e5bb08d5ffc0fc07c01f80f8078fc07c03c00f80780387f03e01c007e03c0183f01f00e003e01e00c1f00e003c01cc0c1f80f007001f00e0060f807803800f00700307803800e60700307f03e019807e03c0133e01c00cc03c0180099fc0f806401f80f0048fc07c03200f80780247f03c019007e0380123f81c00c803f0180091f00e006401e00c0048fe06603200fc04c0247e033019007c0260123e01980c803c0130091e00cc06401c0098048e006603200c004c0247e03c017407c03800ebc01980ba0380130075c00c805d018009003a,0xace0aad0a8c0a6c0a4b0a2a0a0909e909c909a80987096609460925090408e308c208a20882086e085a08460833081f080c07f907d907c607b307a00781076f075d073c071c06fc06dc06c906b606a5068d0675062c05e3059a0551051504cc0483044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1f20c105ce082e4133820b9054dc82dc133720b7054e082e416fe80bc05c02c8148094f5052fa82e6e414b7a0b9f5059de82cee4167760b7059f2829410b5a0a9052ea825410b3a095042cc825410b5609b045d5823c1179608d045d582341173608d045e3829c10f4e097043d3823c10f2e08f043d3822410f2e089043e2829410b8a095042e2823410b4a08d042e2822410b4a089042c5821e2c10b0e085fa07502afd03c81d7d81cfb81cfa81cfd81ac057ec0de06bde06d035e9033809f2811404bb40ca045d2065022eb011e7011e5011dd02d806ec815c02f5408a015ea055022dd02a8116c815408b740b2055e6013aa013,0x7a507830761073f071d06fb06d90690067b06660651063c0627061205fd05db05b90597057505530531050f04ed04cb04a9048704650443042103ff03dd03bb0399037703550333031102ef02da02c502b0028f026e025a02460232021101f001cf01ae018d016c014b01370123010f00ee00cd00ac008b006a0049002800140000))) else (if page < 14 then (if page < 13 then (0x7a03041760b705202538a0ac04f021405801e80830413007e03c01800310106082780fc078030007a020c104f01f80f806000f4780bc03e010007c03401680830415009e03f01f005001eb002000c205e02e01400410106082a00fc07c03000a2000e106082f81780b804f81028413c06002000780380188003081700b005001e008003a0140065f80fe07a03b01b80bc03ebf02000fe07a03b017807dbc0be050027c134096e106082f81780b805801038a04d024fa83941abfa0f506afc83d41cbfa0f907af5832c157f60eb055fd83ac197f60ef075f683ac157f60ed075f783b41d7ee0e7053f7839c18fd20e7053f4839c18fee0e9073f2831414bea0e5062f6839418bd20e5062f5839fac1cbce0e5fb06d832f7c1b609bdd06d826fec1ba0dbf706b825f7c1ae097f706f835f7c1ae0c7d906b825f7c1b20d7f506a8317741aa0c5f506c83576c1afb60d5d706af203501980c80628212f415a09dfd06082f70417a09dc105e82b7f417a0bbbd05d82770417a0bb,0xbbf0b760b2c0ad50a7e0a2709d0096c091508be085a08040787073006d90690063a061705f505d305b1058f056d054b0529050704e504c304a1047f045d043b041903f703d503b30391036f035a03450330030e02ec02ca02a8028602640242022001fe01dc01ba019801760161014c013700ee00cc00aa00880066004400220000) else (0x65e31a8300081978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf82700396a0afe09800c72c38b83980cdcb0e060e403271637683900c9c08db20da02d6da35883500a9b60d5e0d402a6b03438330099d58e820f003875639683a80d5d00e2e0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e38a0ce02071419c0c0e28138081c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce7c717e046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57fbe01fc0fa07a03c8170079cc0d6064031c10de20cf05f02bc1540918003e41ca0d806282e37017209d04d02338a0cc064027012001c0087883841820be05e02c0133f80ed0738330159dc0be05802bc14c08e80030417c0bc05b8280081fc0f007783a81cc0cee2839419bc507283273813c090047822810d0007883b01d00d0057d0018008002080f80600208f013c07c02000f806802d6004001840b804f026808003f46033015809004700371419a0c9,0xc330c010bcf0b9d0b510b1f0aed0abb0a890a570a2509f309c1098f095d092b08f908c708880856081707f207cf07ac078907660750073a0724070e06e906c406ac0694067c0664064c0634061c060405ec05d405bc05a4058c053504f904b00466042a03d3037d034102f802a102580235021201c9017f012800d1006d00230000)) else (if page < 15 then (0xf506e028013a08cee05f02c015e09b045fe83d41980c80628212f816c0a004f826813008e045805b201500980448218109c00cc06402e80c003a8003f41e80f106e02b7301900ba04c00e8031c5066032013809800e00638a065026f4037681a80cc064e046b1ff077039c1bc0da05f02e816fc80cc064031412be20e406a034419e0c50425a604e0072d30260031c507c033019009803c00638a0fc070033019007c0307141f80f806603200f80788003e01c20dc06a03401900a004c6b02781300970437702f81600af055023bb817c0af055029811d9809c0480234114084aa800a0030013f81c00df06d035819db80bc050027413408ccf05f02c015e0aa053554042802800d920b0050024411c08cd006282c0140091042f6b08083040f8078e006601a80cc0640300132f808003e81d00d805c01e75638181a80cc0649601c40ca03c01800b4055f80e406f03501980c804e017008bab1c0c0e206f032013e8207902a80f00700320120077ab1c0c1c807903881a80d3bb0d5fe20c105f02f01700a002075638183900fe06f032013fe41e20ee0760340161c00df06d035819c09eea06d033019608ada05d027813608afe07c03dc1cc0d6fc07d83bc1bfc80d406603201680ac054011004aa207203501980c8022a381c80d4066032008a3607203501980c80228d81c80b405602a004a2e07202d01580a80129681d007803801900900291903a00f007003201200528207401e00e006402400a4740e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028,0x120c11d01187113e10ce1085103c0ff20fa90f520f2f0ef00ed80e750e390de30dbe0d990d420ceb0c940c230be70b9e0b550b0c0ada0a910a4809ff09cd0984093b08fc08a6084f081007b9074a06fe069a0641062905d3057a053104e804ac0470043404050396034c030202b8026e022401cd0176011f00c80096006400320000) else (if page < 16 then (0x7403601a00c90630223601700a004c8258111a00a00488238118088d0058028012208e04658028012208e0460223841bc0dc06c03401410007083781b00d00504001e20ee07603401610007883b81d00d00584001f20f40740360171b00b80500264128088e005082781380980484001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817dbc0be050027c12c08ebe050027c1340960476f02f814009f04d023b1814c096047022010f700b00548298148088f807803a41cc0e40647c03c01d20e406402a3e01e00e90730390151f00e907303901900a8f0070034419c0cc06470034419c0cc0640243c01c00d10660320121e00d10670330190090fc07803b41d40e40667e03b41d40e406602b3b01780b00568290119d80bc05802b41540a4cc056027011a08a0426602b012008d0450213f01e00ed0720330159e00ed07503901980acd80608274132088ea05d02b015608afd07d03e41b80c18003f41f40ec06e4001f20e806a8314171c50648217fc1c20dc06c030413f1803a816004001900455400f804401e004d620d5030817c09fd00e077804001e40e807103380de000fa07403580ec06002d01278833c17c0af0530247c41ca0b705782a65804d01e00c005a02a01271416e037c105f02e016009f04e8103f41c20de06e03401820a0d805c028013209604a5b024006c01080030417c0b004e8266aa00bc03e00f0025000fe06102080f00700300178083880b3e282ec0777804001f40f207603400e3fc1dc0e706f035c17c0ba,0x118f114610fd10b4106b10220fd90f8f0f450efb0eb10e680e1f0dd50d8b0d410cf80caf0c660c1d0bd40b8b0b420af90ab00a670a1e09d5098c094308fa08b10868081f07d6078d0744070806cc06900653060905e6059d0553051404d504bd0466040303ba037e0327030402ae0258020f01e00196015700e600d000ad00560000) else (0x5e010007903b01d00d0038bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f007c0340160074780bc02000f806802c00e8f017807c02000f805801d1e02f00f804001f00d003ae008003881b80d80680285c010007103701a00a0030b802000e206e03601400611002800c0040011007002220050018008002200e0064600b003801000640280088c016007002000c80580291801c008003201600a00223803c01000740340140064700b803c01000740340148e017007802000e80500191002800c004001100600237018a0bc04e826810b8a0bc0500274134085ee06082ec15e0ad0476282f01600ad0550216000f707883b01ce0b08003f41f40f407602ee000fd07a03b01b80bb8003f41f40f406e02efa01b00cd0648318111e80dc06c0354188094dc05e028013a09a04a6e028013a09a04a02333815c090047822810dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d0dc05e028013a0940465e028013a09a04a023310148094046022010bd00b805802a4148088f607703a01ce0c60536502a813408e046022fe81dc0ec0758328155d80dc068033419408cbe02000fa07a0360173e81bc0dc06d8328135fe0fa07b03b81bc0befd07d03d01d80dc05e4001fe0fa07b03b817df00e006c83581a80c8e006c83581a80c804c5e010007903b01a00b1c00dd06d035019809cfc06e83681a80cc04e7e03801ba0da06a0333f01c00dd06a0330139bc0be04f826812c08ebe05802bc1540a60477702c015e0aa053023bb817c0b005782a814d0007883b81d80e80584001e20ee07603a01a1e20ee07603a01a00b09601b006002d0150032000e106e03601a00a0,0x1357130012a9125211fb11a4114d10f6109f10480ff10f9a0f430eec0e950e3e0de70d900d390ce20c990c500c070bbe0b740b2a0ae00a960a4d0a0409bb0972092908e00896084c080307ba0771072806df0696064d060405ba0571052804df0495044c040303b90370032702de0295024c020301ba0171012700dd0094004a0000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x9601b0078030016808f6018a0b8050026410b0007e83e81f20cd05df702f815e0aa054823a000ff07e83d019a0bbdc066830413a09a048de00fa0790308124053fe0fd07703781820bb8003841b60cf0668282000c105d827c132040c105b82bc1540a90477083041760af0548102000c105d82bc152040c104f826412c0940446082840c001e00e00623405a01d007803600a8b015806c01e00b801a3405a01d007003600a93019806c02e013801a2c05601b006002e006fc07d83a817409bfd07c83a01b00c1df04f027013608ab604f026012e086e605b02a014e086f807b83981ac0b6da05d027013608aba04f027013608afe07e03ec1d40dada04f027013608afc07d83a81b40bad605b027812e086d605b026012e086d404e026012a084fc07c03d41c80d48003c81d80e806102f01600a00380104001f40c205e028008003a01400658010006102f013c09202000cc600d204902280e004001900a5000fe06102080f006e030008cb008202d015009003a0118c012407002000c80580297804001e40ec07103280e2f808003e81e80aa04501e4700b803c010007402800bbe01f40f4074038818405b00070830417c0bb04c8103fc19e0be04f826812c08ea801c00c005102601200217804001e40ec07402c00e2fc08003f81e80ec06e02f5f010007d03d01d00d803cbe02000fa07a03a01700796004001840bc0580280082c008003081780b805802858010006102f01700b0020b002000c205c02c01400412803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c00520260120022f007903b01d00d005801c5e010007903a01a00b0038,0x1384133a12f112a7125e121411cb1181113810ee10a4105b10120fc80f7f0f360eec0ea20e580e0e0dc40d880d4c0d100cd40c980c5c0c200be40ba80b6c0b300af40ab80a7c0a4009c3095308ef088b082707d00779072206cb0674061d05c60570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x18d816c0ae01b00bae982b005974c150028cbe0c802468906601335703300997e015802cbf00a80146ae067013b6d83800c1b6c1b405acb80c002065c05d00eb1a02d806d8d015c02ed0c0c80246b106b03500ac054ba20ac05400b00517e81580a801600a38b03901c0064030687067033009c04ce046af02d01580a9c08d5e0d702d0152f808003e81e80f205c01e4001fa0f4070836c1777803c81d80e807102c00de3005801b808003a01900b7101b20d506082923803c01000740340190066b006702b809c02e80030417c0b005001038a0cd042e582b81580abbe05c02c815c0a8053825810c036e2030408328038819c06e03001480938a0c105b82c815e0a604b7d03c818409204500e80665007103280e006002901347009a03c0100074034014c105f02ec15209904881025003701800b40520260044a009203801800a404c024bc02000f207603a01240717903d01b80d806b02500aa5a07a03701b00d604a0155c40f406e03601ac09402abf81d80bc05802b811802d7d03d01b80d806b02500aafa07a02f01700b604a00d5840ec06e034019c08c026b081e80bc05c02d81280356103b01780b0057023005a22046013005801c008003c7c0ec05e02c015c08c016b001fc0fa06102780740237e03f81f40ec05e02080effc1f40f9077030416f00078839419e0c50584a00d0030014803c00fd00b805802a4148087cc06402d81500360145f00fe07d03c8170077760b0056829012208b,0x10ed10ae10891064103f101a0ff50fd00fab0f860f610f3c0f170ef20ecd0ea80e830e440e050dc60d870d480d090cca0c730c290bd20b7b0b3e0ae70aa80a5e0a3b0a0c099c0979092208cb0876081f07c80772071b06c4066d061605bf0568051104ba0463040c03b5035e030702b00259020201b9016f012500dc009300490000)) else (if page < 20 then (0x757358eb1011eb1009f5638181f40e206d0337f033015807e03e81c40db40070030010006402c0140088038011fc0ac04e02600fc02c00ade02b41540a90488232fd17442500ac05400dc0600260044001f40f407402e00ec04001f00e8052bf0240021c80e006d03501980c804c016008b6d1abc1c20d904c81580a9d007803801900c005a02a01200500198d01820b101700b35883800c1c408c80c005a024010007403200caa80290088028013abc1c007f02f815009f7004001fc0e206c02780c00235500320110050027a01bb40fa06d03300b758197438a04c0246ae0e28130091da8d5e071037819009ff20dc06c035419a085aa8110028013406002000c804401d2801c00c00520230044600b00380100064027d00dda023e7c6ed8c00e00400190098022aa04400a004d01780a4040011aa804f008803c009f20f105782a4148088aa8110028013c08a0300100044019da8d5e06a03301933019006a03301900980488003081780b005001c008003201600a58010007d030816009a020008eaf07001800b405602a44009e049018008003201100776a357808f811abc027c08d5e073ed470394019c09203701800a4023ac40b405602a6b103f81840be0548003081780b8050018008002200e00670235781840be054027d601b008803c01700500180091002780c00400110060023811abc0f206102d0166f808003e81c40d605c01ddf010007f03e81b00b803be2040018209d04cfe83841bc0d80680282fc08003f81cc0bc03e8e00f004001d00d005002200bd5c1c5042eb106b81680a9d001c006a03301900c1abc1c00d402f815009e01f,0x12c312ab1293127b122f11d9115d110710be104b0fce0fa90f3a0ee10e650e260e010d900d510d050ca10c620c160bd70ba50b590b100a9d0a530a0909e409cc0982091c08dd0894082107e2078c070f06ab065f05fb05d605b1058c0574051d04eb04ac042f03e30381032a02de0287023001f301aa016000fc00d700a500590000) else (0x2f007903a01c40c204901c4001c40dc0490148098023abc1c007f02f815003ff20d7067832416e09ff906b82ec16e09f01b5d828013e09d0460216300580208074032016bc01fc0f2068030815e3805c0208074034019bc01fc0fa07902480df9f83f81f807e03e73f07f03c00fc070ba409e048007802174813009000c0042e9027813001e00c5d204f027003c01cba409c04c007003169c15009e014007b9f83f01e007c03855507f02a00fc028e203e41c20c104cf4107802b80e002ee005b02140c0036e204001c20c104efe83e81e20e1066f03011de010007903a01a00c005a02a01200700180096002000dc04101f00f007003001780a801d8008003881b80d805002080f807803801855408802100a004f02280c00400110044001f40f407103280f0070030014809b801800a404c024010004401c00c0044001f40f407403081700b005001e00825811c01800b405402000e80680230007903a01440920450100064029a007803801800b4054029013003388124070029012008002200c8003e81e40ce03701800a40491802c015c06e0290100064023ac41a807f03d81e40ee06402a4b80dc04101f00bc0540110074001840b004d01e0074028011fa07403881840bc04d01e00830417c0b80578274122040be02000fe07d03a0134077f20e106082f817609d0207c83841820be05e027c0810007083781b00cd0628282f008003e81e40ce037014cb00e206b01d80c005a024d806402e01500a004c8250120084db05f02f01760b205500eb9c1bc0d0067832811c04edc060827413208cc680f605f02e016409601b4001c20c105e02e01600af04feb1030817c0a804f8e00ec05a02000e80640172c01d80c005a02400e802f5883c00e1ac40d40660325c0100071034019c0c204f0187d03d01d00d805c01e00e006402400a5540148064014009,0x153a14e3148d144113f813af1366131c12d21288123e11ff11c011811142110310c41085104610070fc80f8b0f4c0f100ed30e970e7f0de70d5d0cd30c530bd60b5b0ade0a6d09fd098e092c08c9086507ff079b073806d60680062905d3057d052604cf0478040803b2035c032002c70263022401cd01760151011f00bb003f0000))) else (if page < 23 then (if page < 22 then (0x8003f41d80e4066032018a0bc04265f0e281975881e40b405900cf803801800b405402000c8058022005f80700364190098f204902080c005202400e80675884b80f6077037019007c030017803adc14009f04c822010bac038a085032eb032e87141abac40be054027807e000e106082f817009d02065f0628130090045ce04001b80c205e027812408a030010004401d0006082f81700ad04f8246c008003081540a004501076a35785c010007d03881b80a0030014f5638185c010007d03881b80a0030014fb839c17c0b0057823bd41b60be05d828013e08e01d7703ac1b40be05802bc13809b0476c835c17c0a004f823b1b02d815c07f02080ffe81d00e206e02e014009a0410185540a081780ae04901f008003e0190027703ac1820be05782b411dabc1fc071037819009fc409a03c01680a4040019008c001f20f407803601900c505c02a3781b60be05d82d814009f04c021bab1c0c1cc0e40330193000fa06102f014009a04101f00e0041c08d5e16004001840bc05002680800330007d03a01c40b802d01000740340119203c01800b4054024010004401c00caa805002780ec06001d00c80440137c09602000fa06102680c005a011d6216003f81f40c205402480800230007d03a01840bc05b02800ec041c08d5e118030816806e01d00c805a000f206102f01400920290100066000f207603a01a00600290130092f016007c02000f806402c00e0045001d80c005a02400880380160088003e81e80e8071037014005a011aa807d038813406001d00c80478812406e02d014808002200caa8110028013c05a0290100046000f207102480c005202000cd54088013c08a030010004401f7c08e02000fa05b01d808003bf00f007503501980c80540117203501980c802c0140094009c80b405602a00700300150027d03881b80d006102f0134041f40e8071037018409a03c01858410007d03d017004001d00d4a00e204901c00a4048011b001fc0fa0610278134041580a804f024004a01e0085c00fa07103701a00a0030f9078830417c0bc057810220050016808002200e0045f010007f03e81d00d803b,0x186c17fb17d61797171c16e0167e15fe15b515831551151214bb147c13e5138e133712b7123711ee118b111b10d2108610170f970f410ef50e930e220db20d660ce90c690bec0b700afd0a8c0a1909a9093608c6085607e70778070806a2064005da0577051104ad044b03e90387032502c3025f020801b1015b010400ae00570000) else (0x31a02d813c04101fd55056027805801eba00900085d2060828403c01c00c55504f027003c01cba009800c76a2d381680ac054ba009e00f5d004e00739417408a04300eae8169c045748b52022b5209e011007ae9169c13c02200f7c83841820be05e02c0141f00f007203201700b00548290111b00c1050026412c094f107083041760a904fc001820bb05c02c014009fbf40ac048010406202fe283f819c0cc06401f809d74013809801080475881ce000fd07c83d81b00b88003041780b801f8087fc1fa0c105c028013e0408003081780b805001e008003a01a00a6ec0e281680ad1e02f00f804001f009e8033c15e0ad04882301110007d030817809e02d00e80640230006102f012407001900a0046fd02b01500710188046f808003e81d00d804d00ec001f40f407903b01b00d003c01c5f010007d032817008a03cd5c1c50b802000e206e036013c061ab838a0d5e204001820a0ed60ec06e03040f8078d6065d0e28330191ac42c00fc07c03801980c804c02000a80500278082000c205e028013405a01d00cc001e20e50680314161ee0e706082f815e0ad04763406082fc06c02e88013c09a030016804401c008d6065d0e2819758197438a071028813f5707141cbac0cba1c5002e5f0e282172f87141cbf40be05d82a813403acbe1c506aff83f41e80dc06082ef58197438a085bc02000fa07903401600710006102f013407801d00c80478185f82f817807201fc0fa07903901900bc05402080f8044012bf05e010007f03c81d00ce05e01f00e22007102800a403e019008803a2007102800a4040019008803a3805c010007403400c,0x12b212731234120f11c31184115f112010fb10d6109a10751050101e0fdf0f890f190ed00e870e300de40d8d0d4e0d360cec0ca20c4c0bcf0b9d0b530afd0a8d0a2a09de0987091708c0084d082807f807ac076d06c60663061905c30584052004ee04a2047d044b0426040103b80393034a031802c1025e0190011200ae004a0000)) else (if page < 24 then (0x74037681c40d4069014dfa2e882b0150025fc07c027013007c03c0056e9027813809800f00575783800d40660320183fc1f20c102777039817c0b605802bc1540a8e283e817c0bc05d82a8135e20eb05e02c015a0a40466282f01740a004f0274128085e283c01ca0ac054010406397438a0ce066032009dc507f033814207e0277e83e41760b80590290129fc0ce06401f80c2051008de00fa07903b01840b0037ba409e04e02600c2021d6207103501a408a0298003881b80d004d01c00c00520260127283141780b005682abb81820b005782a813e08e9d02e80f403e01e00ec04797c38a05a02b4001f40e807103580ec06002d00670033015807d03881b40c1c404001e40d006101800a4048019008c001c40d006102680f006002d0120032aa04400a0030010005c0220080026282e01600a90530217e81e40c205e027813405a020fd07c83d81d00c18003881b80d005001c00c00520260124001fa0e506e0314179c0c1e0070e204001fe0fd06f035f8a04d002fd03c81c40d80490180064023c0c0e406a03301922005002680c005a020008803b9018a0ac0540296e9026012006101080778803f00ff3f080838418207e03e4001fa0f407583701792c03600f005a02a01200465804101680a805201d008fc83c41dc0ec074030415fec0be05b829812c036d6065d0e283962006102480c003201100765f0e281563805c020808003a0140066001f40c205c02c013c08203e01c00835883e00c205a02c8153ab1c0c2f808003e81e80e807103300f31a037819e0be04f825805c01cc0040013c08203e01e00e004001f009f5635783c00fe06f032013ffc1f20f406c030416fac09e04c025c113c506a83041580a004e8243601820b704f8264129ac42020c103f01c2e8030414009404401e40c2059,0x14a31457141813c21376132a12fb1298124111eb1188113110e5109b10450fef0f980f4c0f000e830e3a0de40d8d0d5b0ceb0c950c170b9a0b270ade0a7c0a4009c309790954090a08e70885084607e207a6075a073706eb06a1064a05f3059d0554052204cb04a6044f03d20386030602a0022301ca0181014500ee00a500660000) else (0xba00bb05b827812208402080879018a0c105882bc14b7401380980208086000c105e02e016e0af05002475818a0b805b028013c099042ed82f814009f04b023afc07f03e81e40bc04101d80df5885801f008003081780a002000ee5f0e281078a0f907382f81700b7059029a000fc07883b81d40e806282f81760b005780eae804001820be05c02c003c01cd006783141600a00488233ec1be0d606a5d82dc13a0990488212e8026006e02200b8028009920910450227f01f20f00608104060020aaa0fc04f01f003d5f806e01900b80280097401380980308086e8030414201c00c5d0060828403c01cba00c105080780315541900980240062aa838015c0600177141f20eb06a02ec16e0ad04fd7827c11e084db60da02be362aa833016c04c01b7b83801a80be050027c12c08ead048823410d8a0a904882281133e0910478213b01760b0056823010ddc0e705f02ec1600af04702133c13e08f0424001fe0e406a033c17c0b7cd056823410d9e0910478212bf15540259e0af04782122810c084cbe1c5002c001f40f407103701b00d005c02865f06081078a0f605f02e016e0b20536b12e8027810804f00780135885f810007f03e81b80c805e02a00fb5885f81c80d404001fc0f206402a013c07d0007d03d01d00c205e02e012408a03c0104001fe0f607703581a80bee283f81c00be05d82dc15c0a804802000fe061027810406c03001700a404001efd06d82f81760b204f80eaf008003c81940b004501c7b82d81500a70435802800e006002000c805002200e0047383241700b005782a4111f40f2071030817809a02000ec001e40ec07103601a00b004f0184001fe0ee06f030417c0b805802ac11404080030417c0bc05782a4081f20f107483501980c50427f03f01f20f002080c0040011,0x1494142e13e513a6134212df1296123211bf119a1136109e10380fe20fb30f6a0f110ee20e8c0e4d0e010dc20d830d440d050cc60c870c230bf40bcf0b830b200af10ab50a860a3d09da09ab0954092508f608d108a20880085b07eb07c6076f071606960609057f0528042803d2037b033f02c3026d020b019b011000b900630000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0x17804001e40ec07403080663807d030808003a01a00a5c00f207103701400820298e01840aa03c01000740350007e83e41de0e40648306000ff07e83901a80cf05f4001fa0ec07582c015a08c8e018409a02d010007403310028010405a01d008803a3807d03080b403a01a008ef02ec16e0a004f82381097401aa0c506082ec13e01c88014008202900c8044019b60c105f02ec1640aa020e4830415e0ad04e82441092c03e81c407802d01500a78a0f605d82e016e0af054ca00e204901800b4052019f004f01c00d4066032007a000f207603280c0052026b203501980c803a01b00cec80b405602a00e806c033f605b82bc13e08701b70830414201e00c0042e816c09e02080fc06faa0c505d828013e09dbe01f40f206c02e0106f807d03c81b00b60418c018409202900e8067e81820bb05b82a8083dc0c105b82bc15208ebc01fc0fa07902c00dfa083c01c007003073f07f03e00fc078fd07c83ac1b80c1aaa0f807801e00e1fa0cd04e8264123cfc1f00f003c01c3a083e013c07800f55507802780e001eaaa0f007001c00c155415009e014007a4e0b201d00d80671705900e806c033d5e0e00398183ec1ee0ef0724041f20f1008f0235785801a808003e81840bc05002481140410007d03a01c40c202d01000740340118003c81d80c205e0280080032016ff06b033c17c0b604f826811c086bf00ac05402400632e037013c07c02f015009803fe20cf0578244118088c105b827c1320940447101fe0e1060827eec1600af05682901197004001c40d806803080c002355038812c09400b4052026008d5409604a007603801680a404c011ba009e04801840430007883b01a00cf06082bee80278130041010dd004f0270082021,0x13d1137a132312cc1275121e11c71170111910c2106b10150fbc0f650f0f0eb90e620e0b0db40d5e0d080cb20c5c0c130bca0b810b380aee0aa40a5a0a1109c8097e093f090008c408850849080a07cb078c074d070e06d10694066206330603056904ec047c040c03cd0369032002d7029a025101ed0187011400d5007e003f0000) else (0x17401820a102e014006002d00f004401dda813807d03081740ac054d5e16007f02000c2058028013c08a0208003fc1dc0e406f035019e0c705f76b08003b81c80de06a02f80fc078d5e16007e03c01a808003801840a804f0248114041d80b005682a8119dc0e406082c015e0a904f823810974023009c04c00e00400160047f03e41e80e807303801ae0d406082e014009f04b0238083fc0fc07803801820bc05c02c014004101f80c3e01900a803881a40cfda8e826afcba1c507001a80cc060c105802bc1540a604f823b5019e0bb05b828013e084c6c5d0057025c10e07f02080fff41f20f607803bc18a0c105c02a3781ac0a004f827413008e045da82aa8240024010eac703358197438a17004001c409e030014f02357955038811c08c018407802900e8067811abcaa81c408c018406002d014807403355029c0ce03701780a004f00700340130007903401840bc0500148080032011bc046010007903a012408a02000c8052fa08003e81e40e204101f80b805a0299e04902280c005a0290100074032011aa811801800a404c02000c805802800aba03d01b807c03b01800bc05a00e0066b106a01f40f206102a013c09a02d010554088821407603701680a40480118003e81e80c205e02800ec03e01dd003801800b405402901300740238a0c105f02c015209f04c8220081a00a0030014809003e019008803be81e80f207103701b0078030014fd03d01e40c205c02801240780208003081540a004501e008003a00c8003881a009a03c01800b4052011d6216004001f40c205e0280124041a2438a0ce06601f40e20610180082000fa07a036013406002d0120077e81e40ca03801800b40540290136802800c0052024010006402200ee005a029013008003a01100700234016e09d04c824411c0880427141ba0cd05802a0140098048f703b41d60be05b02c015e0a8aa812c03600ec06002d006001a800ec06001d00c804401c00ba804001e40920300148080033a80b7057828013e08e04380da800c005a01d00d006402200efa079026810405a02000e8052000ff07e83b81c80de06a02fbf81f20e1067831418209e04cf102e013405a02901000740350007d03d01540700320120077a80c005a02a010007403400c88810405a02a00e80680231c01d808003a014007802ef008003e81e409202900ccb00d804d01800b405201d,0x1b191a991a4019c0194f18dc183517f917891723166515ce15851560151414be146814021392132f12f0126311d6114910c9104c0fce0f500ed40e540dd70d570ce40c740c050b950b260ab70a4809d8096808f50882081207a3073406c6066305ff059c053604d40471040e03ac034a02e60283022101be015c010500ae00570000)) else (if page < 28 then (0x1780b7052828013a099042d55070030416207003000bba003800f206a0348180053c407f830415e0238e00f005a02000e80680320119600f006002d0118074023dac3880c103f01e3f41c20c105f02e013e040e2835c17c0b805b82c814c036d5e0e003e81740ac05400ee5e2fc831415e0ab0538114074036be02000fa07a03c813407910028013406002d010004400fc401efe83a81cc0bc05802b4155c08d5e16004001fc0c205002680800337e83880c105882bc058028e2030415e0a9d80608274132096e203fc1fa0c10578268081dac3880ff04081c40c30007e03dc1c20dd06a034013b0007f83f41ca0dc05deaf0b803e0100071037013c09a030014e3605702b00e2041018f142020ef06082f81740b005502a014e0a004f827012c091047022c109a20c5056027011a087d0058028012e091043c400a0030016808003a01100465c06e023008001c00c6082b41520418083e41e00c102080c0041ec0de06c035018c0be05d827c12c08ec105d827c13a0960474001c20c105d82e016009f8003fc1fa0ee07203841a80c105dc001e40c205002680f004001d00c8050019c507802d812005102780db8a0f00700330120051027e5d0e283c00a204f008ff83e81dc0de06e03501940be05b826bfc1c20c105e02ec1700b005070232e87140b4056c6c0ae04801c4082031eb06283041780b005682a410bc40b082000fa05c01f808003bf40c105d82c815e0aa01d7382f81700b7059025806dca0c505e02c015a08cb805b82c01520a4048821fa0871018209e03f01e003d0007d03a01c40d006102680f006100071037014009a03c01800b40480118083ec1c00dd06a0333880e0060828413c09c04c4001fa0ec073033417609ded46af07801c3d81b40cc06401100480140060027141f40be05d82bc13408b8003fc1f40ee073835c1820afe506282f01700b204a4401e00e0066032008a030010004401c008cba1c507281579019e0be05b82c015e084,0x1681162b15d21579153c14d81481144213ec1388132f12bc1265120111eb1195111510bc108c10500ff90fad0f490eff0e7f0e330d4d0d040cbb0c570c0b0bdc0b850b080abf0a6809f7096d091608bf087307f607930754070806a5064105eb0595054c04f6049d042d03b00366030f02b80286021701c0015c0113008800560000) else (0x7f837c1ba0d904f4001e20ee06a034018a0c10548212000fd070835019e0c90628283501760b704e8264123f20e10680334182099ff07e83e81e20e406a02f816fdc0e405f02dc1600af04702133c17c0b005782a8150098048823010c04ff1072033c17c0b70578244109c4070827c133800be05b828013e099e405b82bc1560a70427f83e41c80e106a033c17dc40708274133dc0e405f02ec1600af0470213b81c80c105f02bc15a08e0427141dc0cd05f02dc1600af0477c83841a80d0066830413f0007f83e41a80cf05d82bf880fd07c83c7fc1f20e406f03501820afe406782f815e0aa053027f819740aaa06a0330192000ff07203781820af054823b841ba0d6066ee03581760a004e8233841ac0bb0500274119c407f03e40fa020ee06a033c19a0c9057827c09de20e405f02bc15208e0427c83c41d40e9ba05b02cffc1c20df06a7141e20e106e03601a80d00507f83bc1c80aff1077839015fa80cf05f028013e09a0477203581a80c806282f014009f04e8253841be0d404ff0837c1a80cfdf06e835012ffe0f9072035019e0c105f74108083040fc0720387101fe0df06a02e014c09bf1077839019fd5c0e5da8e82072ff06f835019ffe0df06a027ffc1de0e4067f783a41c80abef072033c15fbe0d4067827f681ac0d4ea0730393881000708304133c407f83ac1780af04d7c83a81d20a9e200cfb41cff5887101c208103c81c7f41f40f40760384179c403c81d00c2038012008003a0190044001fe0fa077035019e0be,0x116b112f10be105a10110fc80f650f020e780e150de50d9c0d530cfd0ccd0c6a0c070ba30b4d0af60ac60a700a1a09ce096a093b08f208a9086c080907b307840762073306cf06a00671061b059e056f0540051104bb046f041803e903d103ac037d034e031f02f002c102920270024e021101c701980182016a011e00d500570000))) else (if page < 31 then (if page < 30 then (0x3880c906082bc13e099ba41c406082bc13e09000e0043f01f00e406a03301900c505e02e01658409a041018008003a014008803b0812407003000c805002200ec8054026012e0890427e83d01e20dc06082b7901820af054827c11c088043cb00d604101800b404801d008e08104043c507203041760b005782b411d820bc05d82c815409f0430210075c506402f01700a004e8264122085d706282e0140099042ea83141780b80500274132091d406282f01700a004f0274132091042ef836c1780a004e82535017c0bc050027c13a09a04702337c1a80be05e02ec16e09f04b80ebf81f20f106a03141820b6050026412208ed60170066032010007903881b809e030016fc03941c00d406403141820b605002741320910426b032e87141600a00488238100071037014009003c01800b40498a0b0050024411c085e283581a80c1057828013e09d0488213fc1f20e406a03301900c105f02741200410184001f20d806b82e81700b3b5009002780bc02400f00265d0e282140cb97438a0d5060827c0c1fe0fa07c03841bc0d606082f816dbc0d405f028013e0990470213841be0c104fdd004f0240082021f407203501980c806282f01700b2fd07d03d01e20e606283075885f010007f03e81e80f206102b00f38a0cc06402700aa01cc105d02dc1600af056029811c08ac105d02dc14009f04e025811c08ae283f01f00d405e02e0164085aa804f00f803c009e20e405f02dc1600af0470213841820b704f825811dc507c038019c07f03c018009e03001000640230007f83901a80cf06082df88100070030413c09c04c4b00e204d01e00c005a024008dd006f03601820be05b8078031c40c204d01d80c005202000e8064023c408083f81f80e006082bc14007e0140046e80710120061010e802800e006002d014808003a0110047101820af048c700c205b01d80b403a011aa807401e00ec070037012008003a01a00c804758197438a0f105f02bc140091e406782f81600af0568213fc1c80be05802bc15408eff07883841b00cd0504001fa0f906f83501780b8e203fc1f20c18003f41ee0f406f8350179c20d6060827412808c,0x189a185017ea176d16fe169c1653160a15a71543152114bd144d13dc1393133012b3126a11fa118a110010730fcf0f010eb80e3a0da30d4c0cf30cc10c750c050ba20b730b340ac40a6e09ee09a4093408c40860082107be077506dd0686062f05cb056504e9045e041f03a30373031c0282021c01c60170012700d000a000490000) else (0x5d004f02700b601be2820409d7402000fd07083781a00c105f027c09203c01c0080023f00e006a03201700a004c82501110007e83c41c80cf06682c38a10007e83c41c20ce0668306000ff07883b01a00c50586b10b003e010006102f0134040011e283301900c105d82dc14009d04cc001840bc04d018007402200edb060828013a0940466802680f007003001680a8052026ee06a033c1940c604f823809dc5057824409d980c804e01c40c205100e7141fc0f805f02e016e0b205802bc14c08ecb80ba04f010407fc80d4068833c18a0910426382d81500a7cb05d02b01579a0c5058028013e0910470222f816c0b005782a815008e0437883841980c80628304123dc0e4062830416e0af04f8247f41e20e507003501980c506082738a04e018f403041520a404c8247e41e20e406403141820b00548244109a00c506082c013e09104463605702a00e2041018e282e016e0b005782a410bf00eb07203501980c806282f81780bb05c02c815403abf40ac0540240082031e407083501a20cf06282138a0ef072030416e0b005782a411d7e018209002080c6000ff07e03e01c80be05d02d81600af0477383041600af0548290111ac40c205f02a007f880c105001c003c01ce203fc1820a004f827788179060eb103c81c40d4069d625d02aaee836818209d04c82230416209e04800b805001e0087101fe0fd06e033c1838d8ba21c406080b80517403880c104a007803955022007103080c003a019008802800dda8d5e5d02aaeaf0e203c018209f03801800417443880c103800b80517ec3880c103800bb1b17441820b101700b2f807d03d01e40c203c00eeb032e871014009d04c8130091c407e03c012007c0380084023c08c6c1c4060824005c02c01080471b17441820b105400b804b7401820b704a022003c018e203f41820af04e82675783e00e206a0348198053c406082bc13e09d,0x15af1570154d1499142913d2136e131712a4123311d01187111810b51085102f0fa40f650f0f0ee00eb10e4e0deb0d950d320cc20c9f0c560bd90b830b370ae10a3009e4098e091d08de085307fd07be0774072a070706c806a3065a05f705ad056105150495046303fd03b10372032602cf026902050192013900e00096003d0000)) else (if page < 32 then (0x8003f41c20d4068030417809de283781820bc05d828013e09dc6c5f90e2835c1820be05d829806d7e8ba20c102080b005197438a0e0028813c0239701ec0c104b00e806d8d8bf20c105d829812c036c6c5d107203041760ad04700e805c02c8003841820bb05b82c013b40040010407c03c01800800337e018204101600a3880c10587400b80380100071036018009e0300148046000ff07703901bc0be05d82dfb59d04d5e17c08083c41c00c103c81c80e005b02b015003b740aaa007ce04f024011e085e283541820b205882b01500418003fc1dc0d705f02e016e0b201b7141f40be05e02ec16409ab002000c205e02c013c040011e4067830416e0b00578212e8033c18a0c105d828013e08e00e7d03041780bb05b82680750007e83e41ce0d8060fc82e409dc409400c005a0290100074032011c681c406080b8051c40bc04a010007903b01c4052026ed617808083040f206802c00df811abc2020c103f01f40e806602e00f006002d01480740237c04001f40f206102d80eeaa008fb51554120010ed21c408083fc18207c03c76b08083040fc07cc6c5d10e204a41820b103881ac060029e046af03e81840ba056ba00c906082dc03c01d00af101e00e006081f80f00700307101e00e006081c00c002e0160046e8027013006102d80ec0700290100058023c507b039c17c0b805b82c810fc50b003f01f00cc064030412208003081780a0020b003f01f00cc06402000c205e02801200415502380c105d828013e096047021008202d00e8067c01980c8030814409f0007f83f01f00f107203781ac0cc05f02d81600acfc07c830417c0bc050024408203080030417c0bc0548280123ac42f017007e03e01e00e404001a80a004501c00c2000fd07a03c01c80dc06602f0159ac4cba1c506a833810007f03c813c061ac40fe05f02a013f2e87141fc0f106a833817609f040013c07e03c01c00bb1b03781aa0cc06403141820bb057027c108080030817808203f01e00e005d8d8ba21c507b03901820be05d82b40740360176b132e85c01980c804001e40e206e0278114061c08d860e002f813c03fac410007d03c81840a804f02480a4041c507803801980c803801839418a0b805802a4111abc2c00f80780330190080030817008a02000f8064023980c804801c40c2051,0x1a5819f41990191d18d11885183917e01760170916a51666164315b615521491146c143013cc135b130412a0124a11d711811137111510a410650ff40f8e0ecd0e760e5e0e2c0dd30d940d140cc80c6f0c0b0b9a0b0d0aa90a04097908d2088907e40774071d06760605058505460492039d03030269021d019d014600fd00490000) else (if page < 33 then (0x1ac42c00e004001c40a8049010007c033c508003f419a0c105e02e41600980488107b587101fe0cd06082c413a07ce204001fe0f706a03381820b104ff5638185e01fe0f707202dc1000790388198071ac43880ff03e01835887102f008003e81e407802000e8066aa02000bc04902080f8078030010007c0320110025f805402000f20490180080033fe0f807883901c20dc06a03341900c1020fc03dc1b20d40640262f808003e81e40d605c02080f3381980c10270132e803fc1fa0e406a030415e01ed6214107201fc0fa07903901900bc058022810407c0220096081fc09c04101fdf9064030417c0af056028013208502080e806d820ae04f81fc08203f00c7141820b7050027c13208edb06082f81760b705702b013e08a020f141820be05d82dc15e09f04280e806df00eb07203501980c8062830417c0bb05c02c815e03afe070037c1aa0cec105d82c815a09f0430210075d40cc065826c115e20e4070833c1820af04ff883841820be05e02e015e0a0d405f02f01760b7057828013e08e04200e806de20e106082ec1700af04fe340e2832009c03f01700432e033c18a0c101d00b803c01c8003a81840bc04902280e00600290100067fc1a80c1050027c1340968003fc1f40f1072035019c0c105f02e016c0b005782a6000ff07c83c41dc0e4070035019c0c105c02c0153c507d03041760b704d7142000ff07d83e01e20e406a02f81700b705802be000ff07e83ec1dc0e406a02f81700b705780dbb59ac42f00ff07d03c41dc0e406a030417c0b704001140820388003f41f20f107703401617e0ba0110064830414009d028013c09a041018004401dac0cba1c507f03c019c06fba01c506a030417609f04e823b3807bc80c105d82c015e0ad04f8210075a80c506082f015a09d04c824411c084ed473f07801c39f84041e20c103f01f3b587141dc0d406082f017609d03f01f3b818a0c105d82bc15a03aba00c506082e016c09e04c82140398d8ba20ee062830417603a01700b2e807141a80c105e02ec13a09a04700e803c01cbe05e02ec1640ad04e822c07574038a0de06082f017609d00f00731a03b01820bb056829005c02cd906b82f81700b7059026406dfa0f9075036018a0c105c76b0e283501820be05d82700fc07c01d7e836c1820bc05d82dc13a03a8003f41b60bc05d828013bc508003f41ca0e006a02f01390007e83841bc0d406603141820bc04edd00e283841820bc05d828003c01c,0x1c011b811af61a901a1f1985194618c6181f17b9172f16e61682164615e0151f14e3144913f3139c131f12a111f011b41151111510bf105c0fc50f6f0f160eb00e260dd00d1e0c790c2f0b8a0af20a2409cd091908c0085a084507d50758072606da065a06040591051e0484042103ae034802e5028f020f01ac015500f100730000) else (0x4a00ea06f03380e0060029ed414107f03f01f00f107203841a80ce066832018a0c104202000f006402f015009c03e01874037697e02fc12c07883841a80cd062830410808003f81e80c805e01f00f0061c507f03c41c20ce06681e80bc05a02b015009c03ee283e41c20ce066827803d0007c83c41c80d0066830415ffe0f907203841a80c1057f5638183900e206d03480b4053c401700b4026011fa07a03c81d80e206801e00e005b0007903b01d00e206e0340140070030e046ed2e807100420118e00f005a02000e804c023f00f006402700a004801680a404001a00c804401dc507e03e01c00cc06402b01500980480130031f00cc06402e815009804001300740300107102000ff06f035c17c09f0477f835019c0c1057827c09c04101fff83f01dc0e406a03301900c506082f816e09f04eff83b81a80c105f02dc15e09f04701078a0ea05b82bc14e08ac104001900c2054027013409004101f00c003a0110024d022810406002d014808003a019008e1024810406002d00e8064023dac1e00ec06e03040f00410187141c00cc06401800abc507003301900650307141fc0e006603200fc060ba00e0066032018207f0278104032011d6216004001fc0c20540280134040019cbc6350e283f817408502080fee8155438a0fe05d021408203fee05f02f01760b205802bc15408f04200eb8a10107883bc1d40c105d82dc15e08e02080eb5787141fc0e0066032013c05fd5e1c5070033019009e03f817c0a9820bc04e826411e084ff067030413004e0267903a01c40dc06102480e00610007f83b81bc0d405f02ec16fc507f83f41c00c105f02ec13c09c,0x12df1288115f105d0fb80f610efd0ea70e410e040d950d180ccc0c750bd10b390aaf0a4b09db093708ba087007bf074306e1067b063105e7059005100490042a03c4033a02a2023c01c90180013700d500710000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2153 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10386 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000208080000000000101020000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10387 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10387 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10387 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10387 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10387 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10387 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10387 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10387 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10387 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10387 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10387 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10387 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10387 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10387 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10387 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10387 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10387 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10387 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10387 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10387 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10387 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10387 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10387 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10387 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10387 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10387 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10387 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10387 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10387 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10387 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10387 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10387 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10387 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 41, refAt (2112+i.val)<10387 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2153) : refAt i<10387 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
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
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10387, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2153) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10387, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2153
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6af02c2c25940b0b096302c2c25c40b0b05f5066f40b26071202c985c680b2617ee02c9819b80b2605920806825ac0514096b0a07025ac1ce4096b0975025ac1b94096b0fb5025ac2554096b0b8d025ac2fdc096b06b7025ac042c096b0337025ac1acc096b0967025ac1abc096b0965025ac258c096b06ab025ac0924096b0fef05b740fae027e03eb80a280fae02a603eb839c80fae071203eb80aa80fae07d604b584aa812d61b5604b585a4812d613a204b58359812d60ed604b5807f812d612c604b58371812d60df604b5819b812d6059204b5812481fc207d7039d01f5c0e6c07d702a101f5c0dd407d7014501f5c0de407d70eed01f5c055c07d7015301f5c0e3c07d7037701f5c041c07d7059101f5c385407d703eb025ac1aec096b09d1025ac1adc096b0105025ac1acc096b0ff5025ac1abc096b0965025ac2c94096b0349025ac1894096b06ab025ac1a1c1d3d03eb81ce80fae073603eb815080fae071203eb85c680fae17ee03eb819b80fae059203eb871e80fae052207f08166c1afc059b019b0166c0944059b06d50166c1b4c059b0eed0166c159c059b01570166c0554059b038f0166c0e74059b039b0166c028c059b096f0166c1bdc059b10670166c051c059b09550166c1adc059b06810166c0a84059b03750166c1644059b06b30166c259c059b0ff50166c2584059b06f90166c1abc059b09650166c0d24059b06250166c0414059b06ab0166c09cc059b0675074f402ae031600ab810a802ae06ea00ab83b4802ae0dee00ab835b802ae0d6600ab8357802ae0d5600ab84b7802ae0d7e00ab80cd802ae04a200ab836a802ae0da600ab8776802ae073a00ab81cd802ae0b5a00ab80d1802ae015602cd805080b36205202cd83c280b3618e602cd848780b3602e602cd851380b3612ca02cd80aa80b3617aa02cd883380b3612aa02cd85b580b360d0202cd815080b36153602cd83b080b3612c202cd837c80b36020a02cd85ba80b3603b20dda8128c068c04a306c70128c1b2c04a301570128c05cc0cc9021582c3808560b0a021581cd80856120606ca80a3c40a4028f01a300a3c16b4028f017900a3c066c028f098b00a3c3894028f016900a3c2c1c028f096f00a3c2274028f0cc100a3c2c34028f015500a3c1b1c028f039b00a3c0e74028f06d500a3c1b4c028f0c1300a3c1ce4028f0a0700a3c1bdc028f0147010ac2554042b00b3010ac02b4042b1067010ac1a0412c1014784b78051e0e5a014788148051e0346014782d68051e02f2014783b58051e0336014784c58051e1c4a0147839c8051e0706014780c58051e02e2014786648051e1bd20147843d8051e12a2014781c38051e20ce014781c48051e028e021587da808560dc6021585fb80856066e021581648201a02f3019b00bcc062c02f3016f00bcc21ec02f305a1044c405de0336017780c5805de02d20177852682c2202eb018b00bac1b4c02eb033700bac3dd402eb00a500bac1b0c02eb06d500bac1a0402eb069100bac0e7402eb039b00bac0a8402eb015900bac1b1402eb019b00bac3df402eb098b00bac389402eb016900bac159c02eb05ad00bac2c1c02eb015d00bac25bc02eb02c900bac200402eb083d00bac0dd402eb061d00bac304c02eb089d00bac385402eb015500bac0ddc02eb017500bbc02b402ef095500bbc432c02ef016f05da405d607d60175825a805d612c20175883181bda02bb096f00aec3df402bb068100aec1b5402bb102900aec0e7402bb039b00aec0de402bb0e4f00aec2ce402bb06a700aec41a402bb037300aec05c402bb073900aec281c02bb095500aec1bdc02bb00ad04b04056606da015985fa80566210e015988368056604260159872780566059a0e888052c0e74014b039b0052c0a84014b06910052c1a04014b036d0052c1b4c014b06d50052c0564014b00a500aec421c02bb106d00aec084c02bb0e4f00aec0b341d11015984b780566134a015983b4805660dee0159835b805660d6601598357805660d560159878d80566073a015981cd805660d02015984b080566015a01598058805660146015987a6805661efa01598164805660da60159819b805660542015984a0805660d220159836a805661dda0159881480566218e0159872e805661cee015984a2805662192015985ba805660f160159883880566159e015984398056616f6015984aa80566069a0159810a8056604a2015987a4805661a420159847a83dfa014b09a50052c1da4014b06f70052c1adc014b06b30052c1abc014b039b0052c0e74014b06810052c2584014b00af0052c02b4014b06bf0052c25bc014b0d670052c062c014b01690052c1cb4014b09c30052c3d34014b0f7d0052c1b4c014b03370052c3dd4014b02c90052c0a84014b09410052c1a44014b06d50052c40a4014b10cf0052c159c014b00a500acc29ac02b30be700acc16b402b3092900acc04b402b3095100acc226402b3037900acc200402b3075700acc0dd402b309e700acc2c3402b3015900aec04dc02bb09d507f5404b60d02012d84d2804b60ed2012d837b804b612c2012d87be804b60daa012d82b3804b602d2012d82d6804b61252012d81c7804b612de012d81ce804b60736012d8150804b6015a012d8373804b6015e012d835b804b60d7e012d80c5804b60592012d8369804b6066e012d80ae804b6136e012d80ad804b6025a017580ac805d61102017584aa805d60df2017581ba805d602f201758510805d60c4a0ff480aec0e4c02bb076900aec1bdc02bb06b700aec1acc02bb096f00aec3df402bb06d300aec1b5402bb102900aec05dc02bb106900aec05d402bb096700aec0de402bb095500aec1bac02bb083d00aec05740b47062d02d1c40e412c900a586b380296134a00a580cd80296014e00a5839680296059200a5819b80296219a00a580528168e10fa05a380aa8168e02a605a384aa8168e02f6076a8052c05a4014b00a502d1c0e240b47019302d1c168c1cfb0e7d0868c24a421a309b70868c434412e1) (ReplayFast.packedGroup 3 0x10700b1c058c059b016f0166c05c4059b0a070166c02d41341010782c48041e020e09a080b1c20a402c70c2700b1c063402c70163044940b2612ca02c984b180b2604920fd480cdc1ad40337096300cdc25fc0337067f037e405160346014580cd8051610f6014580ab8051602a6014580aa80516071e014584c5805161c4a01458128805160736014582d6805160316014580b480516014601458814805160daa014583698051602f2014586f48051612a20145844c805161152014582b380516070e014582cd805160e720145850380516059a014580a280b26096a02c981f580b26161a02c981c180b260b0a02c987da80b220b0b06bb02c2c27440b0b06b702c2c04dc0b0b06b302c2c259c0b0b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2cd82d680b360d8e02cd839d80b36199602cd81b380b360afa02cd82bf80b3612d202cd84b980b3616de02cd87fa80b360bea02cd813980b36202a02cd861180b360b960c2a80b1c044402c7015700b1c1b1c02c7039d00b1c0e6c02c705a900b1c389402c7016100b1c054c02c7015500b1c1da402c70a0900b1c27e402c7013f00b1c03bc02c7) (ReplayFast.packedGroup 0 0x2cd84b380b360d6602cd84b280b360bc602cd835780b360d56))))
def a0 : List (Nat × Nat) := [(82,0xed41c50a083c41c20ce066817809c03e), (85,0x1c082820ce03f81f40f205e02c813807c03b), (131,0xd6207d03081740ac045), (150,0x3b507142820f1070833819a0a003e81ec0f204e), (162,0x2820ce03f81f40f407903b817807c03a), (163,0x2820ce03f81f40f205e02c013807c038), (172,0x3fc1e20e4070835019c0cd064030409c041), (174,0x3ab07142f80e106e833819a07f03e81e40cc04e), (177,0x35883c00fe07d03c81dc0c204f), (186,0x7142820f1070833819a0a003c817809c03e), (187,0x7030a083900fe07d03c81c80c805e02a010407c012), (188,0x14104001fc0fa074035817807c03c), (205,0x65e07a030415c0a404a00e806c02e), (266,0x2f807f03e81e40b2055), (296,0x7102fc07f03e81e40bc03e), (356,0x31a03c41c80cf060821006c02e), (358,0x19702f80f604202000fa0790360170074036)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f86b0812d2004301930010c0654004301970010c0584004301530010c05540043038f0010c0e4c004306c70010c0e740043039b0010c05c40043016f0010c05cc0043004f0010c008401330371004cc1624013300ad004cc02d4013300b3004cc281c013309d3004cc1acc01330967004cc02dc013302cd004cc1abc01330965004cc1b4c01330969004cc062c013306ab004cc15e401330567004cc0264014303530050c35840969002180b98008602de002180b88008602a6002180aa80086071e002181c9800860b560021836380086073a002184d0800860b0a002183598008612ce0021805b800860d5e002184b2800860da6002184b4800860d56002180108028606a600a1825a802861ac200a1813b80286199a00a18735831ea004305ab0010c0554004301530010c1b1c004301710010c05bc004309a10010c1614004303930010c0e3c004301730010c02dc004309690010c159c004305790010c1acc004309650010c259c004305e30010c3354004306af0010c1aac004301610010c065c004301950010c064c0043004f0010c16b40043039d0010c0e6c004300990010c027c004300a30010c029c004300a90010c053c004301690010c062c004302030010c00840143073b0050c167401430b710050c1c2c014302770050c168401430b6f0050c043c0143054500574013e0b5a004f81c98013e0b56004f83638013e073a004f81cd8013e0b36004f80be8013e02fe004f85038013e176a004f82c28013e0d66004f84b38013e0d5e004f84b28013e0bc6004f83558013e19ae004f805b8013e0d9e004f84b48013e0ace004f80278028612aa00a1858e802860142015785b88055e005a0157804c8055e171e015780518055e0152015783888055e0e260157838d8055e0a8e0157829a8055e0a6e015782a48055e0a96015783858055e192e015784b18055e04ea015780ab80fae0a8a03eb85b780fae11ba03eb830180fae0d0e03eb813680fae069203eb873482e8202af027500abc178c02af06c700abc2dd402af08d900abc17e402af067500abc308c02af034d00abc39a4162900a18363802860b5600a185da8028612aa00a1859a80286140e00a182c28028612d200a18369802860d6600a18357802860d5600a184b2802860bc600a181c98028604ee00a186b0802860b4200a181a98028616de00a1804c802860142015780728055e0e36015782a38055e0e16015782a28055e16ea015782fc8055e03a602588072c150401cb0543042f4013e0b56004f81cd8013e0b36004f85038013e0b0a004f84b48013e0ace004f83698013e0d66004f83578013e0d56004f84b38013e0bc6004f80bf8013e02fa004f81c98013e06e2004f82c68013e009e00e581a88039604ee00e586b0803960b4200e581a98039616de00e5804c803960e6200e58050803960a8e00e5842f80396114e00e5838a82382016f06b3005bc2594016f0967005bc178c016f06c7005bc3fd4016f0601005bc17d4016f0273005bc40e4016f0c23005bc09b4016f05cb005bc175c1855004f82d58013e0736004f82cd8013e140e004f82c28013e0d66004f83578013e0d56004f85b88013e073a004f805b8013e0166004f82c68013e0b0e004f82c08013e12ce004f80bf8013e02fa004f82d68013e0726004f83678013e12d2004f82b38013e005a004f85cb8013e0132004f80508013e0146004f80548013e01ca004f80b48013e0e16004f85868013e0a8e004f838b8013e0e32004f838a8013e16d6004f83548013e185e004f87568013e10e6004f80ab8013e16de004f85cc8013e009e03eb854b80fae026609e880abc0d3402af06cf00abc0e6c02af039d00abc02cc02af00ad00abc178c02af034f00abc180c02af08dd00abc3f6402af053300abc14f402af053f00abc09d402af068300abc258c02af00e100abc292402af0a2f00abc0164113d00b981ce802e6073600b984c3802e60f5a00b984a0802e612aa00b98056802e6016609b48016c0d4c005b04b50016c320c005b0c810016c3af4005b02a50016c17e4005b060307704008612d2002182b3800860af200218363800860d9e002182d68008602c2002180a98008602aa002183598008612ca002182f1800860f0a002181ce80086073600218357800860d560021839d8008602ae002182c4800860132002185c78008607d60021866a80086013e0021805180086014e0021805480086029e002180b4800860406002182c9800860172002182ce800861826002185b5800860e160021835480086185e002187568008610ea00218439800860042002d801682a520407039b0101c16b40407073b0101c1624040709a10101c1614040706b30101c1abc040706ab0101c2264040703930101c2d24040706cf0101c1b4c04070e250101c2ed40407076b0101c255404070b1d0101c080c0b330b7102ccc2d1c0b33071b02ccc15240b33054b02ccc325c0b33096302ccc09d40b330d8102ccc0d840b330b3702ccc23fc0b3306e302ccc090c12e50203859a8080e0bc60203813b8080e1ac2020382d08080e16de020380878080e0b320203837d8080e04060b7482d0c180c0b4301e307ec416660b5a059981cd81666167a059982a2816661a9a09d082c2c2c840b0b0bb506d54055e06a6015780ab816160d8e058581cd8161602c2058582bc816160b5a0585839d816160b1205858540816160da6058581ce816160d66058584b38161607d6058583578161612ca0585835581616096a0585813b816161ac20585873581616199a0c7a825ac31fc1d7900af80b4802be0b3a00af82cc802be015e04b58385812d60a820a4a81f5c055c07d706b301f5c259407d705ad01f5c058407d70a8101f5c259c07d7039501f5c1b1c07d7039d01f5c0e6c07d705a901f5c389407d7015301f5c055407d7039101f5c261c07d702a501f5c16fc07d705c101f5c0a9c07d708bb01f5c19fc07d7096901f5c15e407d70cc901f5c226407d709a101f5c255407d7016f01f5c2bbc0e71) (ReplayFast.packedGroup 3 0x2d700b4c08340e9100a98764802a616b200a98579802a60152068880abc178c02af05f500abc09cc02af103900abc09b402af0fab00abc175c1855014f816983c9a016b0e31005ac3cf4016b0333005ac1e4c016b0e7b005ac0b540c1d00af85b8802be007600af8643802be007200af85ba802be186200af87ae802be16de00af865b802be1a4600af80de8183a014705e30051c385401470e4b0051c07a4014708270051c07140147026b0051c09a401470275049f4028606660ffe804cc0e7401330eed004cc320c01330c81004cc3af4013306d3004cc30c401330f5d004cc32dc01330d23004cc06f40c1d004f83598013e12ca004f81a98013e0d8e004f83c28013e016e004f83698013e12d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19383478064e0d220193831c8064e0c76019382868064e09fe019382838064e0c0a0e04802cc01640327036100c9c3d1403270da900c9c373c0327096300c9c177c03270901037e405fe06c2017f86d4805fe1e8a017f82ef805fe0bee0d9c806ec016401bb0a47006ec03741491017d84c6805f618ce017d83fd805f60382017d815581dda02d3) (ReplayFast.packedGroup 0 0x64e073a))))
def a1 : List (Nat × Nat) := [(16,0x2100fe07d03d81e40ee036), (22,0x2e803141760b704f0114082021), (39,0x65c2e803e81ec0d405d821006c021), (44,0x32f18d815c08b0388104074031), (76,0xba01c507e83901a80b704f0210082021), (80,0x3f41c20d4068030417809d), (81,0x1f40e106f03701ac0d405e02ec16e0b1050027412203a), (84,0xd625fa2d4030015809004001ec0ee06e032013c08203e0178080024004), (87,0x17401fa0e406a033c18a0b704f02100c2021), (90,0xfd07203841a80cf0628304140084), (91,0x19701f40f60608210074036), (92,0x381071410a06a03301900b4056), (110,0xcf06002000e206e036013c08203e01e00e005e02a), (114,0x23805c01e008003a013), (167,0x1fa0dd0608274132088), (171,0x38a0fa07b039c1820bc05d82dc10803a), (180,0x3f41c20bc04e826812208c), (190,0xfd07083781a00cf0628280130091047023010c084), (191,0x31b02dc15c0ad04381c4082031), (201,0xe283e81ca07c030013009003a), (706,0x358197438a07203501980b4056), (720,0x7141f40be05d82c813e09d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5650000c0dec00030a7b0000c422c000310130000c314c000309670000c15bc0003009b0000c02740003009f0000c029c00030001006ac0dd401ab0103006ac1cfc01ab06d7006ac17fc01ab0657006ac1a8401ab00d1006ac1d9401ab0619006ac3aec01ab0ecb071a4000601ea000182b2800061dda0001844780006138e0001806b8000601aa000186178000610b6000186738000600020241868e83faa0317036d00c5c0e6c0317039d00c5c02cc0317109700c5c2cbc031706b300c5c1abc031706ab00c5c2dbc0317065f00c5c2584031706f700c5c1aec03170de100c5c2694031706c300c5c182c0317037d00c5c18c40317063500c5c1d940317017100c5c223c0317089500c5c0de40317037b00c5c29ec0317108b00c5c314c0317083900c5c2114031705bd00c5c173c0317104f00c5c30dc0317077b00c5c1ef403170a1700c5c3bcc0f9501718361805c606ea01718081805c60e7e017187e781b5a01fb0eed007ec2ee401fb065f007ec0db401fb0c6f007ec1ad401fb06b1007ec1ab401fb039d007ec2dd401fb0a65007ec106c01fb06ab007ec03d401fb060b007ec1abc01fb06b3007ec2cbc01fb00fd00b8c19c402e3089500b8c3dc402e3037900b8c0dd402e3032f00b8c195c02e30fcf0068403f60c1600fd85ba803f60d5600fd8627803f61dda00fd8358803f6022e00fd807e805c62052017182bb805c60ade01718204805c61ff20171820a805c6137e01718382805c61e260171880c805c6044e01718179805c605ea0de2807ec048401fb0117007ec048c01fb0eed007ec026c01fb0551007ec158c01fb0ff9007ec003c01fb0bb3007ec379c01fb0889007ec14ec0e9900d387768034e18de00d3835a8034e0d6200d383568034e035a00d382bc8034e021a00d381208034e049600d38069803f616ea00fd8532803f601ea00fd8338803f6024600fd8090803f6031a00fd804d803f6156e00fd82b183fe201a7010d0069c15e401a7039b0069c0e7401a700b30069c0db401a701ad0069c3fb401a701230069c062c01a706710069c224401a700f50069c034c01fb00fd00b8c2dec02e3082900b8c1aac02e301710134c1abc04d309a10134c2cbc0d65024b81208092e0af2024b87768092e0cbe024b84b08092e0d76024b81cd8092e073a024b80598092e06da024b80d68092e06fa024b84cf8092e2116024b85978092e0d66024b83578092e0d56024b85bd8092e16ea024b87f68092e013a024b80538092e0246024b80c58092e1362024b80818036204830eed0120c3d3404830111012040366151600d981a8803660cbe00d984b0803660d7600d981cd80366073a00d98059803660eda00d985dc80366021a00d981b680366034e00d981ca80366072e00d9807a80366214e00d9855b803661bc200d9884b80366134a00d98597803660dae00d98359803661f9a00d98600803660d5e00d98651803660d5600d984b9803661fd600d9862980366049e00d986738036616b600d9806c8092e132209668121c0204048710610121c1c1c048704130121c1e3c048706ab084c409060736024181ce809060166024183b68090606da024180d3809061e9a0241879c8090615160241835780906033a0241835980906165e024180638307a044b02090112c17f4044b039d0112c3b8c044b0ee70112c183c044b10890112c18dc044b063d0112c3b54044b10250112c3b64044b0f4b0112c2fac18b9020d83678083601ce0ac080fec0e7403fb039b00fec318c03fb02a5073c4068e1c2e01a3856a8068e1d82081c80b9c0e7402e7039b00b9c05c402e7017300d1c2684034700ad00d1c02cc09fd01998172806660d32080880b0c057c02c300bd04904055605320155814b8055603fa07e88070c390c01c302e70070c396401c3039d0070c195c01c307730070c33cc01c305bd0070c0adc180500c9872c8032618de00c9835a803260d6200c981ce8032606c200c982f5803260bda00c982ff803260da600c98485803261eee00c9871380326206200c9816380326058600c9879f8032605d600c9857f803260b7a07c28063c050c018f0141050340306018200c7806380382018b00c50064c032401c10105813c804161c3a010580ef80b020077060d001dc27c400770b45001dc090400770777001dc17141019002982b6800a6020a0029840d800a61252002982ad822ca003b06b9000ec1af4003b0b17000ec2c4c003b0b9b000ec2bf4003b0aeb000ec02ec003b0199000ec0e74003b039b000ec0db4003b0ae7000ec0d44003b0b19000ec30a4003b0f29000ec3084003b0b75000ec1b74003b003b000ec2f4c003b0029000ec21e4003b001d0439402ee13fe00bb83b4802ee0e5200bb84d2802ee183a00bb80d4802ee02c200bb80d5802ee034600bb8504802ee0cce00bb84f0802ee0d8600bb81c98293a00770105001dc2bac007706e9001dc311c007700bb001dc006400770155001dc244c00770921001dc21d400770c1d001dc0d4c0077003b0106c0e64041b08ef04f04077e056201df81578077e055a01df86158077e1c2601df870a8077e03be020d81128083606160ba08101c38c4040703290101c399c04070d790101c1f9c040702c10101c41ac040702b5041d40716186201c58737807160d4601c58722807160f3a01c58125807161eb601c58746807161cc601c587ac80b02038700190555407060b6601c1861680706045e082e8071c1d8c018500d185df8034617520e128061c0ba4018702db0061c0ac41055008b80458030e02e60d448058c175c016305d10421401160bf20a1a8003c038c000f00490003c1574000f039d0003c0e6c000f00b10003c24ac000f00070022c03b4008b09a30022c26f4008b00450061c221c01870a070061c1d34018700c30068c034401c101bf8042806fe011e01bf837f82592037b02f100dec090c0ea5019781148065e0b66019786168065e0b6a019781208065e0386019785a28065e0ff2019780df839c2032b0fd900cac175c04d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x117004dc048c01370565004dc3bb401370bb9004dc0db4013701ad004dc31bc0137039d004dc0e6c0137037d004dc1aac0137009d004dc026c014f08b10053c1e24014f03690053c0214014f007d0053c4184014f0b710053c0444014f10990053c2c2c014f029f0053c2dbc014f0c530053c1eb4014f06090053c40bc014f03430053c40ac014f06fd0053c2594014f09630053c345c014f0c2b0053c0784014f0edd0053c0d04014f05d10053c339c014f08eb04b84027e0d66009f84b28027e12c6009f84b38027e20ae009f8624840aa013b06ab004ec047c013b0117004ec0464013b0565004ec3bb4013b0555004ec15dc013b0feb004ec000c013b09c9004ec2704013b0863004ec2dac013b0bc9004ec1aa4185d0001807a800061dda0001832f8000612c20001835d800060736000181ce800060166000183b6800061772000181b680006035a000181be800061bc20001884b80006134a00018597800060d8600018359800060c1600018357800060d560001884c80006214e000180c5800060002009d833880276112a009d81bc802760206009d839f802760dae009d832b803420003036d0000c03d4000301ad0000c0e6c0003039d0000c02cc00030eed0000c425c00030b2f0000c1acc000306af0000c1aac0003065f0000c1db400030bb90000c0df4000310990000c429c00030b6f0000c2584000306bb0000c378400030a4d0000c2dac000306a90000c2694000306c30000c182c0003) (ReplayFast.packedGroup 0 0x137))))
def a2 : List (Nat × Nat) := [(0,0x38a160064030412007f03e018409a04101f00c0032011), (3,0xd625540e284440dc06402f013c09203701800a4048011), (14,0x32f974038a0cf066826011407f03c813c07c01f), (20,0x17808c02000f20760248114040019), (29,0xee068033c1900af05682a813a0980488238118084), (34,0xd806402dc1500a004c8250120084), (69,0x17407f03e81b807603001780b401c00c), (77,0x2fc07142c20c103f81840a004d02080c0032011), (79,0x1970ba01c506a030417c09f04e80e806c02e), (88,0x1b80ab050027412808b), (93,0x35885f81c80d406681fc0f206402f015009e03e), (96,0x14e03701780b204f025012408a00e), (97,0x7e83c41a00cf066827411808b), (98,0x14e037017809e04a024811401c009), (99,0x6b103f81bc0c804f), (100,0x8003f41f20f105c82a0082031), (104,0x4001fa0f4073037018a0bc), (105,0x7141900c104c02400fe07d030813408203e), (108,0x7142f816009604401900c104f81fc0fa078030813408203e0180080032011), (112,0x8003f41f20f107483501600ad), (113,0x3f41e20e406a033c19a0c504e8230116084), (126,0x38a0c8060826012008003e01840bc04d02080f8060018), (130,0xff07203781a80d0067833418c0bb05b8238108036), (170,0x2000e006082f01700b004e0260120040), (176,0xbf81fc0ce05e02c015c09e016), (184,0x1dac1ce0c103e01840b2019), (185,0x6b10e283301900ba03f81f40f6056), (202,0xe283e817c0bc05d82c811603a), (203,0xd006782f815e0ad054024411604f), (204,0x10007e03e41e20ee07383301600ac), (209,0x1c00d906a033c1900be050027c11c084), (222,0x3c419e0be05782b415408e), (223,0xcbc0c005b01fc07e01f), (224,0x33c1940bb057826811808b), (225,0x5e02c015c07c02000f806401c008), (226,0x1e20ee07203781a00cf05f02bc122084), (239,0xe406a033c19a0cb05f02dc108036), (254,0x38a0bb05b8274132091), (257,0x1fe0f107703901c20d4068033c19a0c806282f813008e), (262,0x38a0c003e81840bc04d02080f8070020), (274,0x38a0fe07e03801980c806082f016c09d04c8244082020), (289,0x31b03801980c806082d813009003f812008203f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3570125c087c049703890125c384c04970a090125c0e14049706490125c2f7404970d730125c1f0404970c410125c0d5404970b7b0125c36c41781022985b8808a6045a022982fa808a60d6e0229835d808a60ed2022984d2808a60c0e022981ce808a60736022981ad808a60452024b81158092e2152024b87098092e0d2e024b81c08092e15b6024b81358092e05de024b81c48092e04ae024b84a08092e0b72024b82df8092e0b82024b82de8092e054a024b87638092e0f5a024b85048092e03ba024b80e98092e1e0e024b83e18092e140e024b870a8092e070e024b83e38092e06ee024b86ae8092e0dae024b88598092e1ba2024b80998092e15f6024b80598092e019a024b84918092e14620c088116c181c045b039d0116c0e6c045b06910116c0a9c045b02a30116c367c045b0bd90116c08a4045b0b6d0116c345c045b01ff0116c08140e9d01e383038078e127601e381ce8078e03c6022d8113808b617b20eea80f1c181c03c7008500f1c2dc403c7106100f1c01f403c7008300f1c020403c7036900f1c309403c706b500f1c24ec03c7039d00f1c0e6c03c7105d00f1c25fc03c705f500f1c178c03c7012b00f1c250403c705bf00f1c170403c702a500f1c0a9c03c707ad00f1c214c03c7019b00f1c08b403c70e1300f1c368403c701dd00f1c385403c70ad900f1c081c03c7020500f1c426416f5012b8612804ae0d6a012b8040804ae0106012b84bf804ae0bc6012b82fa804ae1b86012b8042804ae16e2012b849d804ae0736012b81ce804ae20c2012b81cf804ae00fa012b81cb804ae012a012b804b804ae06d2012b8776804ae20a2012b86af804ae04b2012b8754804ae13c2012b860b804ae040a012b8675804ae20a60c428094c25cc025306070094c370c025300850094c1aac02530b710094c3fac0253093b0094c0e6c0253039d0094c41840253039f0094c01f4025300830094c0204025303970094c0254025300970094c0da402530c250094c1ad402530eed0094c04a40257018b0095c06b4025706b30095c2bb402570b0f0095c03d40257105d0095c25fc025705f50095c178c025710510095c357c0257025d0095c3684025702590095c0d5c025705c90095c384c0257038f0095c3aa4025703850095c312c0257022d0095c310c02570cc50095c0a44025702050095c0c540257064b0095c1f0402570b7b0095c305c025704fb0095c0d5402570ea70095c3594025705ad0095c04bc1559012984b9804a60c0e01298042804a60d56012985b8804a61fd601298830804a600fa01298041804a6010201298049804a6012a0129804b804a606d201298612804a612760129837e804a612ce012984b2804a612c6012984f1804a60d6e01298590804a61636012985cf804a6161e0129835d804a61892012980f1804a61cc201298755804a616d6012981c4804a60d5201298135804a61c26012981c2804a6045601298324804a60f82012986b9804a6101e012981aa804a606ae0129810f804a6186601298620804a60dca012985bd804a60252012b84de804ae185e012b8120804ae07d2012b809582f6a025300830094c01f402530c250094c1bf4025309630094c0da4025300850094c1aac02530b710094c24ec025309670094c2c3c02530c490094c2e7c025300810094c25940253026b0094c384c0253022b0094c203c025303570094c181c02530e610094c1924025307c10094c0d54025303850094c0e2402530eab0094c1adc025306bb0094c2c84025310610094c024c025300950094c025c02530eed0094c09a4025302410094c30bc025303e90094c2c7c0253024b0094c04a41781026b8624809ae15b6026b8110809ae19a6026b86b1809ae04520c2a8134c08ac04d306490134c1f0404d30d730134c203c04d303550134c0d0404d303570134c087c04d30c2b0134c310404d3033f0134c2dec04d309dd05204092e1276024b88308092e00fa024b84b38092e163e024b835e8092e0db6024b84e98092e0d6e024b835d8092e161e024b80418092e184a024b837e8092e12c6024b83558092e010a024b804a8092e012e024b80488092e1dda024b82a08092e0a86024b82c18092e1352024b87128092e1aae024b80a58092e0292024b84988092e16de024b86298092e19c6024b881782dea04830c2f0120c394c135101e387f58078e12e601e384fe8078e0d7a01e387df8078e0b2e01e382ca8078e0a9201e382a38078e20c201e3803e8078e010601e380408078e072e01e380498078e012a01e3804b8078e06d201e386128078e127601e387768078e03c60241837e8090612ce02418849809060962024182578090613c60241835b80906173e02418730809061d560241835d8090607120241825980906163e024185e0809061e060241809a8090618ba024186e08090619ee06da80f1c25cc03c70dc300f1c3fac03c7008500f1c2dc403c709fd00f1c165c03c7059500f1c164c03c7106100f1c01f403c7008300f1c020403c7039700f1c025403c7009700f1c0da403c70c2500f1c1ad403c7093b00f1c3bb403c7018b00f1c06b403c706b300f1c1adc03c70aed00f1c2c3c03c706bb00f1c03d403c7097f00f1c17d403c705e300f1c414403c70d5f00f1c096403c70ea900f1c2fdc03c70c1700f1c0814188501ad84b2806b612c601ad882b803d20317039d00c5c18e40317063d00c5c2e7c031706b30808404960d6a01258358804960d5601258381804960d5e01258359804960dfa012585cf83fc202370121008dc045c0237011b0092c0034024b10b90092c37d4024b0b6b0092c1aa4024b0c2f04dc4048e10c2012384708048e0b22085c807ac08fc204d00d785858035e0a8a00d785a08274a01ab0601006ac2dc401ab039d006ac2dbc01ab0ce9006ac078c202d00a783b48029e134a00a780888029e01e200a783388029e06f200a787eb8029e06ea00a784888029e18e200a783618029e1976100c804ec045c013b0125004ec2a74013b09b9004ec35441489) (ReplayFast.packedGroup 3 0x12b81cd804ae073a012b8830804ae073e012b803e804ae0106012b8049804ae012a012b8612804ae1dda012b80f1804ae0522012b8149804ae049a012b84f1804ae047e012b8127804ae16f6012b837e804ae20ba012b8095808a61b6202298001808a601aa0229819c808a6128202298152808a60f5a022982a2808a6137a022983e4808a6213202298607808a61c66022981ba81fca03c7060700f1c370c03c7008500f1c2dc403c7106100f1c01f403c7008300f1c020403c7009300f1c025403c7009700f1c0da403c7093b00f1c0e7403c7039b00f1c309403c70eed00f1c078c045306fd0114c2594045309630114c08b4045302290125c214c0497080f0125c2f5c0497026b0125c3aac0497))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9500f1c025c03c7036900f1c24ec03c7039d00f1c3bb403c7029300f1c093403c7024f00f1c2dec03c70a5500f1c36c403c70b0300f1c04fc03c7014900f1c21bc03c70cfb00f1c2b7403c7038300f1c1b5c03c706c300f1c29dc03c707af00f1c30541c29012b8355804ae0252012b8794804ae010a012b85b8804ae1fd6012b84b9804ae1276) (ReplayFast.packedGroup 1 0x3c70c2500f1c1ad403c7008100f1c020c03c7097f00f1c178c03c705f500f1c021403c70b7100f1c417403c709a500f1c1e8c03c7106100f1c01f403c7))))
def a3 : List (Nat × Nat) := [(78,0x2aa058419c08403701780a004f02280c0040011), (83,0x358858018a0c105c02000fe061027808003a011), (106,0x2e807141820bb04700e803c01c), (107,0x1ac0cba1c504001840bc03c01c0074032011), (122,0x7203041760af056827c10803a), (141,0x17402c20500278114078030016808003a011), (145,0x23811a01e00e804001e00e805001800a), (146,0x6b032f174438a0c104700e805c02c), (148,0x1ac0bf00c103f810407e02c), (149,0x32e97e018208e03f810407e02c), (197,0x35807141ca0c105d82b405c02c), (214,0x18d038a0e406082f81760ad04f80e806c02e), (241,0xeac70332e97401820bb05882b815a07f02080fc05200e), (288,0x1abcba057e2aa81a80cc064), (309,0x1ce0c105f02dc1600af056827c108036)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22f0125c0d6c049700850125c08a404970b710125c1804049706b30125c04a40497035d0125c4184049700930125c0254049700910125c1ac4049706ad0125c3bb4049702450125c3c2404970fdd0125c091c049702490125c31f4049707010125c299c04970db10125c0934049708bb0125c3abc0497024b0127c19fc049f0c2b0127c1524049f03470127c0cec049f01d70127c2d94049f08db0127c298c049f06a90127c32ac049f00030127c2be4049f09f50127c218c049f09bd0127c1c34049f0c2f0127c316c049f05ad01f24093620c2024d804180936184a024d835a809360e0a024d8124809360d5e024d8359809361276024d8358809360d5a024d81b4809360102024d803e809360452024d804280936048e024d8533809361b62024d837e80936073a024d81cd8093603ce024d86f5809361ff6024d8122809360e0e024d82f1809360252024d81ae809361fba024d870a8093616e2024d8784809360526024d81488093606b6024d830080936012a024d804b809361dda024d818b80936200e024d87e88093614c2024d81a6809360c56024d800680936115e024d8683809360f62024d80a6809361372024d81c38093613b20cb08125c0d24049706010125c178c049705f50125c22ec04970eaf0125c19fc04970c2b0125c0d1c049701d70125c298c049700030125c22140497004b04314079e010a01e7849d8079e184a01e781b48079e010201e7803e8079e010601e7835a8079e0e0a01e781148079e16e201e783578079e0dfa01e783008079e0e0e01e782f18079e0bea01e783598079e025201e781ae8079e20c201e781cb8079e012a01e7804b8079e012201e783588079e0d5a01e781ce8079e1dda01e786628079e04de01e7850c8079e069a01e781258079e052201e781228079e1e1201e787ee8079e048e01e781248079e0e0201e7870a8079e14ce01e786f78079e1b6201e781ab8079e043e01e781108079e049a01e7863e8079e1c2601e7818a8079e180201e7845d8079e1d5e01e7833f8079e185601e781a38079e03ce024f85308093e117a024f80068093e03b2024f88078093e10c2024f83fe8093e005e024f819e8216a049b0db10126c0dfc049b068f0126c1a44049b0b9f0126c031c049b0a090126c365c049b0a7d02464092e00fa024b86128092e0d5e024b837e8092e0c02024b835a8092e0102024b83838092e0bc6024b81b48092e1432024b81378092e198a024b82fa8092e0106024b83828092e1276024b81cd8092e073a024b88308092e073e024b81cb8092e0496024d8318809360c66024d834880936054e024d8151809361b0e024d8463809361c2a024d86f7809362152024d83be8093603ce024d834980936117a024d834d83d3a0497007d0125c3094049706af0125c1bf4049706010125c1ad4049700810125c1c1c049705e30125c0da404970a190125c09bc04970cc50125c24ec049700830125c1c14049702290125c17d40497039b0125c0e74049710610125c0e7c049700950125c08b4049707530125c202c0497077d0125c4244049708c50125c42a4049709410125c0a94049707ad0125c3f7c04970f410125c0c540497020b07cf408b60c9e022d8652808b61c26022d81108308a0253007d0094c020c025300810094c0214025303690094c3094025306b50094c1ac40253093b0094c0e74025301290116c1abc045b07070116c1c14045b06fd0116c1804045b02290116c2dc4045b07030116c3c4c045b10190116c089c045b0bd90116c3314045b0ca507c7408a60d5e0229837e808a60c020229835a808a60e0e022982f1808a6073a022981cd808a620ae02298114808b61dd2022d80ed808b6043e0ff28114c1abc045306fd0114c1ad4045307070114c08bc04530deb0114c30ac045301db07f94078e189201e383008078e0bc601e384078078e043e0ee88095c18040257023f0095c089c02570bd9007a404a600fa01298041804a6010201298042804a606d20129849d804a6073a01298355804a612e6012985b8804a60c0e01298094804ae0d66012b84b3804ae12c6012b84f1804ae035a012b811382f62025301290095c25cc025706070095c0214025706ab0095c2dc402570feb0095c41840257007d0095c020c025700810095c24ec0257039d0095c0e6c02570c250095c04ac03c701c700f1c1bf403c7096500f1c258c03c709e300f1c17d403c70c4900f1c072403c7094100f1c16e403c705bf00f1c170403c705bd00f1c0a9c03c707ad00f1c214c03c70b7b00f1c3c1c03c707c300f1c426403c7022b00f1c284403c7033300f1c0cdc0f8d01c783038071e010a01c785b88071e127601c781ce8071e038e01e3811f8078e044e01e3842983122038f034300e3c27fc038f076900e3c370c038f008500e3c2dc4038f008300e3c0204038f036900e3c3094038f06b500e3c24ec038f039d00e3c25fc038f05f500e3c078c038f022900e3c071c045b022d0125c0cdc1b75022d8612808b60d6a022d8040808b60106022d84bf808b620c2022d8042808b6072e022d804a808b6012e022d81b4808b61276022d8776808b6182e09e080e3c0814038f0ae300e3c30f4038f01c70116c3104045b07410116c0bfc1875022981a1808a603c602298612808a60d6a02298040808a60106022984bf808a60bc6022982fa808a60c0e02298042808a616e20229849d808a60736022981ce808a620c2022981cf808a6012a022981b4808a61dda02298114808b616f6022d8102808b615c6022d861e808b60e82022d86e0808b61282022d8152808b60f5a022d83e7808b606660eae8114c4184045307a30114c020c04530a550114c04fc04530c250114c1ad4045300810114c25fc045305e30114c17d40453105d0114c26940453007d0114c0254045300970114c0da40453093b0114c0e7404530eed0114c36c404530b030114c05240453086f0114c33ec04530add0114c0e0c045306d70114c1cfc045306c30114c29dc045307af0114c30541c29) (ReplayFast.packedGroup 3 0x24b81248092e049a024b8125809a614ce02698600809a60c62071e80ebc180403af05e300ebc17d403af093b00ebc0e7403af039b00ebc2b6c03af069700ebc3d8403af0e1300ebc1a4c03af068f00ebc18e403af063700ebc0a9c03af02a300ebc18ec03af108f00ebc1a2c03af0c2b00ebc1fb403af029d00ebc075c04d302e3040e4093e1276024f86128093e0452024f82e38093e0d1a024f86158093e0eaa024f83d68093e0422105e8125c3094049706b50125c0204049707070125c17d40497007d0125c1abc049706fd0125c178c0497093b0125c0e740497039b0125c020c049707050125c079c04970deb0125c0da4049702310125c384c04970c6d0125c0e0404970ff30125c0d240497))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d781ce8075e20c201d781cf8075e00fa01d780418075e010201d780428075e072e01d7804a8075e06d201d786128075e0d6a01d783588075e0d5a01d787768075e0d5e01d783838075e0e0a01d7837e8075e0bea01d782f18075e045201d780f38075e045e01d781188075e1bd601d787fd8075e1fe601d7812d8075e049e01d780eb8092e048e) (ReplayFast.packedGroup 0 0x1d780948075e06ba01d7849d8075e0736))))
def a4 : List (Nat × Nat) := [(148,0xc103f810407e02c), (149,0x6283041760af056827c10803a), (227,0x1ac4cba5d006082ec15a08f03f810407e029), (235,0x5f906081fc08203f), (241,0x1820be05d82dc1600af055027c10803a), (276,0x65e2fc87141820be057827c074036), (278,0x1c507d83bc1c80be05c02dc1640af)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2698040809a612ca0269863c809a616f6026986d8809a6010a026985b8809a6072e0269804a809a6012e026981ce809a6073602698776809a6068602698624809a60b72026982df809a6054e02698849809a61d8e02698587809a61e0e02698550809a60ed2026984ff809a6018e02698504809a61a4e026980a4809a62186086c8127c2dec049f093b0127c416c049f0eb10127c3aa4049f0b750127c2e1c049f0d170127c30ac049f09410127c1eb42131024d8830809360106024d803e80936184a024d80a0809360dfa024d84b1809360492024d84b3809361276024d80eb809360d56024d814980936050e024d813e809360522024d80408093612ca024d863c8093616f6024d86d880936048a024d84b880936010a024d85b8809360252024d804a809360122024d81b4809361dda024d80e68093620b6024d85ba809360006024d81268093e0fbe024f81a68093e03c2024f85b78093e001a024f86e38093e005e09468126c075c049b06ab0126c0a4c049b00830126c01f4049b0c250126c0504049b06fd0126c258c049b02870126c09f4049b02910126c0204049b09650126c31e4049b0b7b0126c0914049b09710126c0214049b0b710126c24ec049b01cd0126c416c049b0b750126c000c049b10610126c0924049b09670126c36c4049b01290126c024c049b00950126c3bb4049b03490126c087c049b01e1011ac3bb4046b0095011ac024c046b0129011ac075c046b06ab011ac0a4c046b0083011ac01f4046b0c25011ac0504046b06fd011ac258c046b0287011ac09f4046b0291011ac0204046b0965011ac31e4046b0b7b011ac4184046b0249011ac259c046b093b011ac36c4046b0085011ac2dc4046b105b011ac0914046b0971011ac2dd4046b0003011ac0d24046b021f011ac0774046b039b011ac0e74046b039f011ac0e5c046b0369011ac1f74046b0ebf011ac414c046b074b011ac3b7c046b0edd011ac0d1c046b0341011ac218c046b002306734087e16de021f86b78087e00460dc680a0c0a440283027d00a0c0214028301d700a0c1aac02830b7100a0c24ec0283039b00a0c0e740283106100a0c0e7c0283007d00a0c020c0283008100a0c0e5c0283036900a0c3094028306b500a0c0504043f01eb010fc079c043f07df010fc1f74043f0ebf010fc414c043f0625010fc3b6c043f0c65010fc362c15a501e780f58079e0b6601e786248079e0baa01e784bf8079e0bc6026e80a0c0a1c0283029100a0c0214028301d700a0c1aac02830b7100a0c04a40283035d00a0c24ec0283039b00a0c0e740283106100a0c0e7c0283007d00a0c020c0283008100a0c024c0283009500a0c025c0283009100a0c0da402830eed00a0c050403cf01e7010fc0914043f0247010fc0924043f0971010fc2dec043f01f9010fc2594043f0db5010fc1acc043f021f011ac16f4046b0ec7011ac2c3c046b0a75011ac031c046b0b6f011ac00340469021f81b48087e0102021f80418087e1276021f81cd8087e073a021f88308087e073e021f80948087e06ba021f80428087e03ae021f83558087e16e2021f80a08087e03ce021f81238087e0492021f803e8087e050e021f80fc8087e1b6a021f81228087e12e2021f82a68087e16f6021f81488087e072e021f80498087e012a021f80488087e1dda021f86248087e1856021f806a8087e0fbe021f83f08087e18ea021f80068087e069a021f875f8087e0e96021f856a8087e0c42021f810e8087e0fb6021f819e8087e1b8e021f80178087e1bee021f84308087e16ea021f81a381e42043b0357010ec1714043b07fd010ec2dd4043b0003010ec339c043b00490442407e60bc601f9882b807e604ba01f9810f830aa03cf028700f3c0a4c03cf029100f3c09f403cf0c2500f3c1ad403cf093b00f3c0e7403cf039b00f3c25fc03cf105900f3c178c03cf025d00f3c096403cf014300f3c30ac03cf05c900f3c087403cf0ea900f3c3f741885014382d88050e054a0143849e8050e1c2a014387ce8050e0c460143842081f820283008500a0c075c028306ab00a0c2dc40283012900a0c0d740283008300a0c02040283036900a0c3094028306b500a0c24ec0283039d00a0c0e6c0283014100a1c25fc0287105900a1c357c028701dd00a1c30ac028702a5070a40506010a014180eb805060d56014185b8805061276014181cd80506073a0141883080506073e0141803e805060102014181cb8050606d20141812280506048e014181248050612e2014180fc8050601aa014180f3805060b96014186158050620ae014184b280506049601418359805060286014180a080936205a024d87638281a03f301d700fcc091403f3097100fcc092403f3024700fcc0a4403f3027d00fcc021403f306ab00fcc2dc403f3106100fcc01f403f3008100fcc0da403f3093b00fcc0e7403f30c4900fcc07e4049b10570126c215c049b09650126c2dbc049b06b30126c092c049b0ec70126c031c161d01e7804a8079e010a01e780408079e00fa01e788308079e025201e780eb8079e0d5601e781228079e12e201e780f3809360492024d8123809360522024d813e8093616e2024d81ae8093606d2024d849d809360ea2024d806a809360712024d8125809360bc6024d882b809361fba10488125c075c049706ab0125c2dec049701290125c0034049703490125c021404970b710125c4184049700810125c024c049700950125c025c049700910125c24ec04970eed0125c36d4049702350125c30ac049701d10125c2dd4049705450125c000c04970ce70125c008c10c5023584b2808d60d66023582a6808d6128202358587808d60f5a02358504808d61b2e0235851b813f203cf054d00f3c091c03cf0b7b00f3c092403cf029100f3c2dc403cf093b00f3c0e6c03cf0eed00f3c0d6c03cf023500f3c035403cf000d00f3c22bc03cf005100f3c265c03cf000300f3c2dd403cf105b00f3c074403cf096500f3c36d403cf0c2b00f3c1acc03cf09b900f3c3ca4161d) (ReplayFast.packedGroup 3 0x1e5869282dba0283008500a0c075c028306ab00a0c2dc40283012900a0c0d740283106100a0c01f40283008300a0c02040283009300a0c025402830c2500a0c24ec02830eed00a0c09f40283029100a0c0a4c0283028700a0c050403cb06fd00f2c259c03cb096500f2c258c03cb0c7900f2c091403cb024900f2c2dec03cb097100f2c36c403cb024d00f2c09a403cb105b00f2c093c03cb0b7500f2c0d2403cb01dd00f2c08d403cb000300f2c087c03cb01e50139c2e1c1c2902698094809a603ae02698041809a600fa02698612809a602820269837e809a612c602698122809a612e2026982a6809a620c202698124809a612ce0269849d809a60d5602698149809a6050e0269813e809a60522))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e583558079616e201e580948079606ba01e588308079600fa01e5804080796072e01e580498079606d201e5849d80796073a01e581cd807961dda01e582fa8079603ba01e580ed80796185601e5819c807960b7e01e582de80796054a01e5882b807961e8601e5870a807961d6601e588498079612e201e587b58079606ae01e584de807960006) (ReplayFast.packedGroup 0 0x796028201e580428079603ae))))
def a5 : List (Nat × Nat) := [(160,0xc105881fc08203f), (161,0x4001ee0da06703141820be05e02e01640ae053828013e096045021408a036), (242,0x6082dc15e0a004b823811407f02080fc032011), (243,0xc6c0be05e02ec13e08f04580e806c02e), (252,0xe2830417c0bb05c02dc15e09f04b0228074036), (270,0x17401b00b8053828012c0870280104070030014809002200c), (271,0x174013809802800e006002d0100058022008), (293,0x78030416c09704802280fe06e02080fc05201d), (295,0x2e803041740b705782b014009f04b024011c08a03f813c082036)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb00e6c24ec039b0c4900e6c2504039b039d00e6c0e6c039b02a500e6c1eb4039b01c900e6c2dec039b007d00e6c3094039b008100e6c2594039b06fd00e6c3bb4039b009500e6c024c039b039f00e6c0504039b034900e6c1804039b0ffd00e6c04a4039b0b6f00e6c0034039b01d100e6c076c039b05fd00e6c1acc039b0b0f00e6c3b1c039b00c700e6c0a9c039b05c100e6c16e4039b01cd00f2c2d8c03cb069b00f2c092c03cb0b6104b84076e0c0201db849d8076e1ffa01db85ba8076e117e01db85628076e213201db830f8076e0fea01db84c68205a03a3060100e8c1aac03a30b7b00e8c1f3403a307c900e8c2d7403a3069b00e8c25c403a30b7500e8c000c0469000980a080026010a000980eb800260d56000985b8800260252000981ae800261276000981cd80026073a0009883080026073e0009803e8002601060009804080026072e0009804980026012a0009804b800260122000981b480026184a000987768002603ca000985bd80026040a000987688002604d20009800480746185601d180ed807460b8601d186e48074612ca01d183fb807460dfa01d186e580746069e00d48004c08140013039d0004c3b44001301d10004c0d24001302730004c1bf4001309670004c2594001301dd0004c08cc001301ef0004c3afc001101ef8102807be0fba01ef86ad807be0b9e01ef813e807be067a07f68004c23ac001309710004c1534001307530004c0e240013033f0004c1aac00130b750004c08140013039d0004c3b440013037b0004c414c00130ecf0004c2dbc001301ef0004c0dbc0013027d0004c2804001300090143c3ca4050f0ed30143c3a3c050f09d30143c2cac195d027d8355809f61ade027d8025809d20467039d0119c3b44046705d10119c08cc04fb0743013ec1fdc04fb0ef5013ec330c04fb0f3b013ec18c404fb079b0349409d6101e02758475809d606ae027584b8809d60a9a088480f7c081403df06ab00f7c3d1c03df07f900f7c0cf403df05d100f7c35bc03df080f00f7c23ac03df004b00f7c0d5c03df097100f7c1534110901d1882d8074603a201ef80ea807be12ca01ef8615807be0dfa01ef80f5807be1b1601ef83ee807be1d7e01ef88298319203cb008500f2c075c03cb06ab00f2c2dc403cb093b00f2c0e6c03cb039d00f2c418403cb039f00f2c01f403cb008100f2c0e5c03cb036900f2c309403cb01e500f7c07bc04eb0b75013ac417404eb0c51013ac416c04eb01d5013ac259404eb06fd013ac07ac04eb0d8b013ac1f7404eb0ebf013ac414c18c901ef80f2807be0b6601ef81a4807be028201ef8042807be03ae01ef8355807be16e201ef849d807be073601ef81ce807be20c201ef81cf807be00fa01ef8041807be010201ef81cb807be06d201ef8612807be069601ef80f7809d604d202758139809d60dfa027584b3809d612ca0275813a809f606de027d87fb809f61b62027d8755809f6066e0b28813ac24ec04eb01d7013ac021404eb06ab013ac2dc404eb0141013ac16cc04eb0081013ac01f404eb0c25013ac0da404eb034b013ac09cc04eb06fd013ac259404eb0279013ac0d1404eb0129013ac0d7404eb0093013ac025404eb0eed013ac087c04eb01e1013ac2e1c04eb0277013ac174404eb05d3013a409e60bea027981ce809e6067a02798001809e612e2027987c2809e61e760d70813bc18241db9027580a0809d603ae02758094809d601260275804a809d606d202758407809d611d602758417809d606ae027584b8809d60682027582a6809d6000602758673809d6009208848139c16cc04e701eb0139c08bc04e701e303bc409a60d6a026984b1809a612fe0269837e809a60c0202698675809a61d7e0269882983b6a03df034b00f7c079403df033f00f7c0d2403df014100f7c021403df01d700f7c1aac03df0b7100f7c04a403df106100f7c01f403df008300f7c020403df009300f7c025403df009700f7c024403df036900f7c309403df093b00f7c3bb403df020700f7c0a2c03df01ff00f7c314c03df01ef0134c003404d302350134c0cf404d300030134c001404d309d70134c25c404d30f290134c1af404d302690139c258c04e70c4d0139c1acc04e70111006b409a6073a026987c2809a60b66026986b8809a61e76026984b2809a60d660269837e809a60db6026986c5809a6181a026983278384a03cb034900f2c050403cb008500f2c075c03cb06ab00f2c2dc403cb012900f2c418403cb009300f2c025403cb093b00f2c0e7403cb0eed00f2c093403cb01e50134c081c04d3028b0134c07fc04d30c510134c314c04d302010134c003404d302350134c0cf404d300030134c25c404d30f850134c3bc404d30c2b0134c250404d307ad084c40796049a01e580428079603ae01e583558079616e201e580948079620c201e5803e80796010201e5804a80796012e01e580488079606d201e5849d80796073a01e581cd80796184a01e587768079603ca026985ba809a60bfa0269882d809a603a2026980ea809a612ca02698615809a60d660269837e809a6054a02698587809a601aa0269870a809a603da026983ee809a61d7e026984f0809a61fee0269808d8029a049b00850126c075c049b06ab0126c2dc4049b01290126c0d74049b007d0126c020c049b00810126c0da4049b0c250126c1ad4049b093b0126c0e74049b039b0126c258c049b097f0126c357c049b06fd0126c0774049b0c2b0126c4164049b02a5070a40796069601e581a280796069201e580a080796010a01e580eb807960d5601e585b880796025201e588308079600fa01e5804080796012601e5804a8079606d201e58612807960d6a01e5849d80796073a01e587768079603ca024d84b2809360dfa024d83008093601aa024d81a780936001a024d811a80936067a024d800180936000a024d84b8809360bf6024d87c2809361de2024d8615809361282024d82e0809360f5a024d812180936208e024d85b182d82046b0d6f011ac008c132d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf0700e8c3d0c03a30e1500e8c25c403a30f6b00e8c000c03a30b6f00e8c0034046901cd80eb807360d5601cd80428073616e201cd800480736039201cd85bd80736127601cd8624807360f5a01cd81ce80736073601cd815280736128201cd80fd8073603e601cd82e380736069201cd80a080736025201cd883080736073e01cd803e80736010201cd804980736012a01cd804b80736012201cd81b480736184a01cd87768073612ca01cd8359807360dfa01cd8587807360c0201cd87fe8073616de01cd80068073603a201cd80ed807360bfa01cd80e6807961fee01e5852980796023600a680e6c0da4039b106100e6c075c039b06ab00e6c0214039b0b7100e6c0024039b05c700e6c07cc039b) (ReplayFast.packedGroup 2 0xe6c0214039b01d700e6c1aac039b0b7100e6c0024039b01f300e6c0d24039b014100e6c04a4039b106100e6c024c039b009500e6c24ec039b039d00e6c0e6c039b0eed00e6c3124039b01c900e6c16e4039b05bf00e6c16f4039b02a500e6c2dec039b01cd00e8c17d403a301dd00e8c074c03a3))))
def a6 : List (Nat × Nat) := [(4,0x18209704701fc08203f), (230,0x1820af04b81fc08203f), (282,0x174013809802780e006002000b0044018008), (294,0x30415c09704501fc08203f), (313,0x6082f81760b0057828013e098047022c074016), (314,0x5f8094030417c0b705802bc15408e01c00c005a008), (315,0xd406082f814009f04e826811c08c), (316,0x2fc07141820b705802bc13e08e0420064022009)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b700dcc0a8c037302a100dcc186403730aed00dcc3e5c03730f9300dcc1ee40373076900dcc4284134901b781b4806de072e01b7849d806de073601b781ce806de20c201b781cf806de010a01b780eb806de0d5601b785b8806de028201b78004806de03a201b78040806de00fa01b780ed806de03c601b78615806de03ca01b781ad806de01aa01b78094806de012a01b78776806de03d601b78318806de044601b7861c806de05de01b7870d806de0c8a01b783ed806de067a01b780db806e612e201b980dc807be120e01ef85bd807be1b6a01ef81aa807be115e01ef80288371a036f033d00dbc0d6c036f093b00dbc075c036f06ab00dbc0214036f007d00dbc0354036f036900dbc0204036f0b7100dbc0504036f000900dbc0744036f01db00dbc04a4036f106100dbc0254036f0eed00dbc06dc03df020500f7c2dec03df0db500f7c2e9403df005106e3406de127601b781ce806de025201b781ae806de06b201b785d8806de0a9a01b7819e806de06b601b78615806de067601b78004806de010a01b780eb806de0d5601b785b8806de1b7a01b7803e806de01aa01b7835b806de0d7601b781b4806de010201b780a0806de03a201b780ed806de0c0201b78830806de012601b7804a806de012201b78776806de16b601b783ef806de18ea01b786e0806de069a01b78130806de1c2a01b781b9806de03de01b780db807ce18be01f385ba807ce117a01f38307807ce0a8a01f382f9807ce06da01f381c6807ce03e601f987d2807e61e5201f9878d807e613a601f9857a81b5a03e7003100f9c1c2403e70d6f00f9c32a411bd01ef849d807be1dda01ef85bd807be1b6a01ef86838371a03d701d100f5c0da403d7039700f5c24ec03d7039b00f5c0e7403d7106100f5c0e7c03d7008500f5c075c03d706ab00f5c2dc403d7014100f5c002403d7008100f5c01f403d701db00f5c078c03d70c2b00f5c079403d7023100f5c36f403d700d500f5c1adc03d706bb00f5c180403d7012900f5c0d7403d7009300f5c025403d7009100f5c3bb403d70e1300f5c1a4403d7063700f5c18f403d7063b00f5c2e7c03d70d8300f5c1efc03d7090700f5c1da403d70b5300f5c278403d706e900f5c25c403d707a300f5c269403d701ef00f5c2d6c03d707df00f5c31d403d701eb00f9c0d3403e7026100f9c385403e7096b00f9c311c03e7069700f9c361c03e70d6d00f9c042403e7069300f9c0d1c03e706d700f9c217c03e7038b00f9c06141fc501ef849d807be0d2201ef8347807be16e201ef8628807be040a01ef884c82dea03d705c500f5c153403d70c7500f5c1fdc03d70e1500f5c2dec03d70ad500f5c3fdc03d7000d010e40796127601e580eb807960d5601e580428079600fa01e5806a8079603a201e5800480796028201e5809480796073601e581ce8079620c201e581cf80796072e01e5804980796012a01e580488079606d201e5877680796101e01e581ab80796044601e5810c807960b9a01e582e28079612e201e580f38079620a601e480f3c153403cf0b7100f3c1f8403cf081100f3c314403cf020500f3c0d3403cf0b7b00f3c000c03cf0df700f3c0134110901e580a08079603a201e581b4807960ea601e5800480796010a01e580eb807960d5601e585b8807961b7a01e5849d8079600fa01e5806a80796010201e580ed807960c0201e5809480796073601e581ce8079620c201e581cf80796072e01e5804a80796012201e587768079603ca01e785ad8079e0fbe01e7863a8079e069a01e7870a8079e15aa01e783fe8079e16ea01e780f3807ae1b4601eb82f4807ae03d601ef86b5807be05f601ef871c807be05f201ef87a3807be0ffe01ef8348807be21320b7a80f5c151403d7039d00f5c3ae403d7069300f5c192403d7082300f5c0de403d7081900f5c217c03d70f5700f5c00bc03d70b7b00f5c36d403d7000306e34079e0e3a01e783278079e0662069280f2c180403cb093b00f2c0a5403cb01f100f2c2fc403cb071d00f2c193c03cb100507094078e1b7a01e383008078e127601e382da8078e03d601e381178078e1b1601e383ef8078e102201e383a98078e101e01e387aa8078e052a01e388298078e0e3a01e383278078e043601e388028384a03b705f500edc415c03b701f900edc08bc03c501d1800480746028201d180428074603ae01d183558074616e201d180948074606ba01d1849d80746073601d181ce8074620c201d181cf8074600fa01d1804180746010201d181cb80746012601d1804a80746012e01d180488074606d201d18612807460d6a01d187768074612c601d1882e8074612fe01d18359807460dfa01d182fa807460bc601d1812c80746028601d187548074601aa01d180e680746040a01d185bd807461fee01d180068074603a201db80ed80796137201e58017807961bee01e581a680796102201e5881c807960c460c6480edc258c03b706b300edc3ca403b70c4d00edc044401ad01d18612807460d6a01d1804080746010601d184bf80746001201d180428074603ae01d183558074616e201d181b48074600fa01d1849d80746073601d181ce8074620c201d181cf80746025201d181ae80746028201d180a1807461d5201d184b1807460dfa01d1835980746072e01d1804980746012e01d1804880746054a01d1814f80746054201d18576807461d8a01d183d28074620a60f9080e6c1f84039b105306214050e184a0143835a8050e12fe014382fa8050e12c60143837e8050e0bc60143812c8050e1b420143812e8050e0c020143849d8050e073a014381cd8050e0b92014380f38050e127a014384208050e18560143882c8050e187e014387c28050e040a014383a08050e0b82014381528050e0f5a0143870a8050e028601cd84198073614ee01cd818081f5a001300850004c075c001306ab0004c2dc40013007d0004c020c001300810004c0da400130c250004c1ad40013000900e6c073403a3096300e8c093403a306fd00e8c180403cd) (ReplayFast.packedGroup 4 0x83835b8020e0d760083849d8020e06d2008380408020e00fa008380428020e03ae008383558020e16e2008380a08020e0012008380e88020e03b6008380948020e06ba008381cd8020e073a008388308020e073e00838041806de072e01b78049806de012a01b78048806de1dda01b7806a806de1b7a01b780f1806de037201b78615806de036e01eb819d807ae0bf601eb82fe807ae051601eb84b8807ae16ea01eb83ef807ae0fc201eb863a807ae0a9a01eb81a6807ae20a601eb870a807ae06e601eb80f2807ae16f601eb80f5807be006201ef8026807be008e01ef819e807be0fee01ef86e583d1a008f0d6f0023c221c008f08850023c237c008f059f0023c011c11b501eb82fe807ae16ea01eb82a2807ae051601eb8146807ae0c0201eb8612807ae0d6a01eb849d807ae073601eb8776807ae1f4a01eb8498807ae14de01eb878d807ae188a01eb82c4807ae1bda01eb883e81b0a03cb0ff700f2c37dc03cb000300f2c00bc1b8d01b9849d806e6073a01b984a0806e60b7201b982df806e60f5a01b98472806e616ea01b9884c806e616f601b9810283b42036f036900dbc0e5c036f093b00dbc0e6c036f039d00dbc4184036f039f00dbc0214036f01d700dbc1aac036f0b7100dbc0504036f000900dbc0744036f008100dbc01f4036f01db00dbc078c036f012900dbc0d74036f008300dbc024c036f009500dbc025c036f009100dbc30ac036f01e500dbc08c4036f))
def a7 : List (Nat × Nat) := [(4,0xc104b81fc08203f), (35,0x2e804a023009c04c015807003601800b80520240100078010006), (65,0x32e83801820bb04701fc08203f), (161,0xce06082f81600ae056027c12c08f02080e806c02e), (220,0x17401c00c1058027c12c08e04281fc09e041), (230,0xfe07b838019c0be050027c12c08e), (232,0xc105701fc08203f), (237,0x7141820be05d82dc1600af04f8258074036), (241,0x1fc0e0067030417c0bb05b02c015e09f04b0238116041), (242,0x65d0e2838009e03c01800b405202000e8068032011), (243,0x17401bc0c105f025811c03c01c00c005a029013008003c01d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a70042c1704010b05b90042c2504010b00090042c0254010b00970042c3bb4010b00850076c32f401db0d130076c143c01db09350076c41bc01db06fb0076c17ec01db02450076c2d7416c1008581ca802161276008584d2802160ed200858587802160d6600858357802160a8a008584c3802160e5a008583d6802160736008581ce80216054e00858152802160b82008582dc802161282008583008021601260085804a80216012e008580488021606d200858776802161c76008583d5802160fce00858412802160df6008581468021605260085819580216072600858087802161d5e008585b0802161b1e008581b18021604c6008584b880216027600858745802160a9a0085869580216039e00858685802161406008583728021620ce008584cd80216208209608040c2dbc010305450040c0d2c010303510040c24ec010307ad0040c0e6c0103039d0040c0a9c010302a50040c1704010305b90040c2504010306010040c1e14010300090040c024c010300950040c025c010303690040c3bb4010306c50040c402c010310650040c38ec01030e570040c205c010307e70040c2094010306d70040c1eac0103028d0040c0a4c0103032b0040c16b401030d130040c3abc01030b610040c098c01030e8b0040c073c010301c90040c419c01030b7b0040c36cc010300810042c087c010b00030261401f61276007d81ce801f60b7a007d853a801f616de007d81a8801f60f5a007d81cd801f6054e007d8152801f60b7e007d82dc801f61282007d82d8801f60f0a007d8004801f606d2007d8612801f60d6a007d8776801f60e0e007d84b2801f60d66007d8587801f60ed2007d84d2801f60d8a007d8805801f620ca007d871d801f61c3e007d880e801f61cae007d84b9801f60dae007d803e802160106008585ba80216117e00858562802160a8a0085830f80216102e00858689802160f560085827e80216126a0a528041c387c010705fd0041c075401070f790041c38540107031d07614020616de008181a5802060a8a00818002802061476021e803ec24ec00fb0965003ec1acc00fb0b0f003ec1da400fb09a5003ec002400fb06c5003ec0e7400fb039b003ec0a9400fb02a7003ec387c00fb0e57003ec1b5c00fb07ad003ec16fc00fb05b9003ec250400fb0095003ec0da400fb0eed003ec40fc00fb08e5003ec1f8400fb034d003ec2dd400fb0343003ec073c00fb01c9003ec151400fb0be9003ec2dec00fb0d13003ec345400fb00ed027e4002601260009804a80026012e000980488002606d20009849d80026073a00098612800261dda000980428002601020009803e8002620c2000980948002603ae000983558002616e2000980a0800260012008380e88020e010601b78103806de1d7e01b783f0806de0cc601b781a1806de189201b780e4806de069a01b784a0806de0b7201b782df806de0f5a01b785bd806de11ca01b785ba806de036e01b984b2806e60dfa01b98300806e6200201b9868a806e601da01b98074813f2036f06ab00dbc0e74036f020700dbc3afc036f07e100dbc3124036f05b900dbc16fc036f08e500dbc2dd4036f01c900dbc2dec036f07ad00dbc2504036f034300dbc17d4036f105700dbc3d0c036f096700dbc25c4036f0b0f00dbc000c036f01b700dcc179c0373060900dcc097403730b6f00dcc0d5c1a4901b785b1806de209601b78859806de15920a088041c0744010700090041c0504010700850041c075c010706ab0041c2dc40107093b0041c0e6c0107039d0041c41840107039f0041c01f4010700810041c0e5c010703690041c30940107008300dbc1bf4036f096500dbc17d4036f01b700dcc06e403c301e500f0c081403c307df00f0c073403c30cd300f0c095c03c30a1300f0c30ac03c3021700f0c179c03c305d700f0c078403d7077d00f5c3734053901e5849d80796010a01e580eb807960d5601e580408079600fa01e5861280796010601e5837e8079612ca01e588308079603a201e580db8079603b601e582fa8079612ce01e580a080796025201e5804a80796012e01e580488079606d201e581ce80796073601e587768079616f601e587fb8079603d601e581b6807960d0201e58348807961cbe01e5879d8079612e201e580f2807be18a601ef808d807be1a9201ef8280807be014e09d280f5c24ec03d701d700f5c021403d706ab00f5c2dc403d7014100f5c020403d7007d00f5c309403d7008300f5c1bf403d7096500f5c2dec03d7106100f5c002403d701d100f5c06dc03d701b900f5c076c03d7027900f5c259c03d70ff700f5c04a403d7009300f5c025403d7036900f5c0e6c03d70eed00f5c426403d7036b00f5c1a3c03d70eab00f5c39cc03d70f3b00f5c25c403d7054d00f5c079403d70c5300f5c371c03d70e9700f5c429403d7005100f5c140c03d709d300f5c3bbc17b901e580eb807960d5601e585bd80796127601e5804280796010201e5803e80796184a01e58041807960dfa01e584b28079620c201e580e880796036e01e580ed8079612ce01e580048079616e201e580948079606ba01e5804a80796012201e581b4807961dda01e583ef80796049e01e581a68079603c201e580f282dba03b70b7100edc2dd403b70c51082d406de16e201b7849d806de073a01b78624806de039201b784a0806de0b7201b782df806de0f5a01b785bd806de21320f068041c0744010700090041c0504010700850041c075c010706ab0041c2dc40107007d0041c0204010703690041c24ec010701db0041c2594010706b30041c24ec010703690041c02040107007d0041c0214010701d70041c1aac01070b710041c0504010700090041c0744010701db0041c0e6c0107039d0041c41840107039f0041c0254010700970041c3094010706b50041c3bb40107008300dbc0d0c036f0c4900dbc0724036f094100dbc16e4036f05bf00dbc1eb4036f0ec700dbc2c3c036f0a5300dbc2dec036f08e500dbc090c036f00c700dbc044415c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcbd00a0c1eb40283039b00a0c0e74028302a700a0c1704028305b900a0c25040283009500a0c025c02830eed00a0c2d6c02830bab00a0c40840283109b00a0c2d840283010300a0c41bc02830a7300a0c143c028300310678404a6048a01298123804a60492012984b8804a620de012985bd804a614d2012985648143a01db05ff0076c395c01db0a6b0076c0cbc16a10085849d80216073a008582de8021614ea008581cd80216054a008584a080216012a0085877680216072a0085840b80216010a00ed82ff803b618ba00ed8124803b6066a0b5a8042c24ec010b09a50042c1da4010b0b0f0042c1acc010b06af0042c1514010b09870042c1cb4010b09c30042c1eb4010b039b0042c0e74010b) (ReplayFast.packedGroup 2 0x129849d804a6073a012982de804a614ea012985b7804a6130e01298396804a61386012983d6804a6128201298004804a6012a0129804b804a60122012981cd804a61dda0129865e804a60252014180a0806de0bf601b784b8806de20de01b78287806de214a01b785bd806de03920ed080a0c00240283093b00a0c261c0283072d00a0c270c0283))))
def a8 : List (Nat × Nat) := [(4,0x6081fc08203f), (62,0x17401820bb05b02bc14009f042810407e036), (64,0x76b2e803d81bc0da06c03041760af04f827010a04101f80b4032016), (65,0x1fe0f806a03201820be05d82d814009f04c825c128088), (66,0x76a07b03781b40d806082ec15e0a004f82140fa04101f80b403a019), (118,0x1cfc1f20f607203781b00d406082bc0fc07c), (148,0x2fc17401fc0f806082ec15e0a004f82140f804101f80b4032016), (237,0x174038a0c105b823803c018)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x139003ec24ec00fb039d003ec16fc00fb05b9003ec239400fb0b75003ec01f4025305bd0094c29d402530b6f0094c0d44025307ad0094c0e6c025302a70094c0a94025309870094c1704025309410094c1804025300090094c0254025303690094c050402530c8f0094c2d84025301b70094c04a40373106500dcc38ec03730e1f00dcc40fc03730eaf00dcc09940373026100dcc209403730bf300dcc191c10150129849d804a60736012981ce804a6054e012982e0804a60b72012983d6804a616c2012985ba804a60b7a0129853a804a616de012984c3804a60e5a012984e1804a612820129819c804a60c0201298004804a6012a0129804b804a6012201298776804a60d8a01298534804a6197a0129884d804a61ad6012984d2804a61356012981ca804a60ed201298587804a60d6601298357804a601da012984b8804a6025201b98837806e60a9a01b98099806e618c201b98287806e600160bca80dbc2d6c036f072d00dbc270c036f060100dbc36b4036f0ebf00dbc2eac036f06c500dbc29a4036f0cbd00dbc1f84036f09f700dbc3c6c036f01c900dbc2dec036f0aa500dbc2edc0a1d014180408050602720141849d80506073a014182df805060b7201418472805060b7a0141853a8050616de014184c3805060e5a014184e1805060f5a014181cd80506054a014184a0805060b6201418004805060126014180488050606d2014187768050605260141811f80506048a014181238050616f6014180a0806de1d7e01b78562806de0fc201b78331806de039e01b7811d806de069a01b783e4806de0fe601b7841e806de20d601b781bc806de102e01b783f3806de1ef601b78534806de0a1e01b78263806de1a1a04e280a0c091c02830b7b00a0c24ec0283039d00a0c16f402830a7500a0c2dbc028305bf00a0c16e4028308e500a0c2dd40283054500a0c1eb40283039b00a0c0a940283094100a0c00240283009300a0c025c0283009100a0c0504036f037b00dbc387c036f109b00dbc2c2c036f0b41028740506048e014185bd80506047e01418149805061276014181ce805060b7e014182dc8050611ca014185ba805060b7a0141853a8050616de014181a88050607360141815380506054a014183008050606d2014183f0805060cc6014181a1805060476014181a680506028201b78832806de0fca01b7813283aba0283054500a0c24ec0283098700a0c1cb4028309c300a0c1eb40283094100a0c00240283009300a0c025402830eed00a0c29a40283109b00a0c3e0402830ef900a0c3bdc02830d150270404e61276013981ce804e60b7e013982dc804e611ca013982de804e614ea013983d6804e6073601398152804e60b82013984a0804e60b6201398300804e6012a013981b4804e61dda013982ff804e6010a0139862e804e61b8201398743804e617ca0139832b804e616b601398562804e60cc601398132804e6048a0139870a804e6158e013983d9804e6059608188042c17fc010b02490042c0cd416b50081849d802060f5a008181cd80206073a0081815380206054a008182df802060b72008183c280206012a008181b4802061dda008180408021616ea008582fe8021603aa0085870a8021603da00858042804e60272014183ee805061d7e014187178050618ca014187bc80506162a014183d98050604620141862e805061c860141812480506066a0141871c831aa0273093b009cc0e74027305c1009cc16f402730009009cc1b14027309a5009cc1da402730b0f009cc1acc027300ed009cc17f4027308fd009cc0dd402730a75009cc2dbc027307ad009cc261c02730941009cc025402730097009cc02440273039b009cc3bb402730343009cc073c027301c9009cc2d5c02730b7b009cc04e4028302cf00a0c426c02830be300a0c046c1af50139849d804e6073a013982e0804e60b7a01398004804e60d8a013984d2804e60ed201398587804e60d6601398076804e615de013982fe804e6130e01398396804e61386013983d6804e6073601398152804e60b7e013982dc804e612820139804a804e6012e013987bc804e6197a01398823804e614d201398565804e601e60139876b804e602920cee8042c387c010b0e5700414020606920081849d80206073a008182de8020614ea008181a88020607360081815380206054a008182e0802060b62008180048020606960081845f802060c2a0081830f802060c4e0081831280206010200858076802160d6600858587802160ed2008584d2802160d8a00858832802161cae008581b48021600120085849d80216073a008582e0802160b7a00858076802160d6600858587802160ed2008584d2802160d8a008581cd80216054e0085871d802160fce008581468021616de008582a280216054a008584a0802160c020085840b80216010a0eae8076c0d7c01db06af0076c278c01db0c8f04b9402161276008583d6802160736008581ce80216054e008582e0802160b72008584a0802160f0a0085804980216012a008581b480216184a0085835a802160d6200858776802161c76008583d580216203a008583f380216104a008584b9802160526008581958021604c6008583578021616c200858745802160d66008584ad802160686008580e7802160392008585878021617d2008585bd8021613c2008587d180216000609f48040c24ec0103039d0040c16f401030a750040c2dbc010303510040c261c0103072d0040c270c010307ad0040c0e6c010302a70040c0a94010305c10040c16e4010309410040c0024010300950040c025c010303690040c3bb4010300810042c2694010b0d670042c1da4010b0b0f0042c2bbc010b06b30042c1bb4010b06af0042c021401db00ed009cc04a402731065009cc38ec02730817009cc1d64027307e7009cc2094027307ab009cc0a3402730293009cc40840273031b009cc1bec02730b61009cc363c027306df009cc040c02730971009cc41bc0273013900a0c29cc0283050d00a0c014c1a01) (ReplayFast.packedGroup 4 0x4e60492013987f4804e6001201398362804e6134a013983b4804e6161e01398359804e6073a013982e0804e60b7a01398076804e60d5e0139804a804e6012e01398048804e61dda013983d6804e60b72013984a0804e60736013981a8804e602720141862880506040a014182a28050616f601418851805060a1e0141851680506214a014180818050612e2014184dd8146202730249009cc3fa402730369009cc04a402730009009cc1b14027309a5009cc1da402730b0f009cc1acc0273039d009cc1704027305bd009cc03b402730987009cc1cb4027309c3009cc16fc027305b9009cc0d7c02730085009cc01f402730cbd009cc2e040021012983c2804a60f2e10568008c0024002306c50008c2694002307690008c2c3c002306b30008c1abc002300950008c025c002300910008c3bb4002307ad0008c2504002305fb0008c17f4002309710008c2dd400230d190008c15140023050f0008c28b4002300110094c36dc025300e70822401f60102007d809c801f61276007d81ce801f60b7a007d853a801f616de007d82df801f60b72007d8472801f616ea007d82a2801f6130e007d8396801f61386007d83d6801f60b82007d84a0801f60012007d81cd801f61dda007d803e804a6049201298823804a6191e012985ad804a6065601298810804a6197a0129884d804a6126a01298287804a61a2604e2803ec020400fb))
def a9 : List (Nat × Nat) := [(8,0xba01c507f030417208503c81840b004101f80b805a01d), (62,0x17401820bb05c02d815e0a004f821408203f), (64,0x17401820bb05b02bc14009f04b821408203f), (66,0x3e41e20c105d82bc14009f), (118,0x18d01820bb057829011802c), (148,0xe2830417c0bb05b82bc13e085), (156,0x2e803f81e20c105d82bc13e085030810407e01d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0334401fe1276007f81b4801fe001e007f8094801fe0f0a007f8612801fe0d6a007f8358801fe073a007f82e0801fe0b7e007f82dc801fe0736007f8153801fe054a007f83d6801fe0012007f804b801fe0122007f82d8801fe06be007f871d801fe1c3e007f880e801fe1cae007f80ea801fe051a007f8149801fe052a007f8195801fe065a007f803e801fe1ef2007f85b0801fe0d56007f8381801fe0e02007f8562801fe0d5e007f870a801fe0d66007f81b9801fe161e007f83b4801fe1706007f84f0801fe134a007f80f5801fe0dae007f809d801fe020e007f82d6801fe1a96073a8007c24ec001f07850007c0e74001f05c10007c16fc001f05b90007c0e6c001f02a70007c0a94001f07ad0007c2504001f00090007c024c001f00950007c025c001f00910007c3bb4001f03690007c003c00ff0b7f003fc1acc00ff0ec7003fc2c3c00ff0769003fc27fc00ff09a5003fc1b1400ff0e3b003fc407400ff01eb003fc0e5400ff007f0073c179401cf00e700f2c0a4c03cb029500f2c0c9c03cb032b00f2c2e0c03cb032d00f2c3de403cb06d700f2c2d8403cb09e100f2c16b403cb01f300f2c0e7c03cb0f6500f2c079403f306db00fcc25dc03f300b300fcc28ac03f30d9900fcc3ccc03f3013302344079613c201e583b480796134a01e5836b80796073a01e581cd807960cbe01e580568079614fe01e5885a8079602d601e5868c8079620fe046a8073c0e5401cf093b0073c0e7401cf07850073c38ec01cf101d0073c1da401cf09a50073c27fc01cf039b0073c3bb401cf01d50073c38fc01cf0e210073c278401cf0be90073c079401cf06d70073c07cc01cf0a090073c092401cd01f382d6807ce17d201f38696807ce0e6601f3884281b6a01cf0e3b0073c075401cf0e3f0073c278401cf037b0073c07bc01cf06990073c039c03e70851060c407be1c7601ef80ea807be1c4201ef8709807be046201ef818d807be207a0bf280f2c38ec03cb01d500f2c388403cb0e3f00f2c24ec03cb039d00f2c1e1403cb101d00f2c3bb403cb0c5d00f2c092403cb103b00f2c066403cb0e1300f2c08c417e5007f849d801fe073a007f81cd801fe054a007f8587801fe0ed2007f84d2801fe054e007f8362801fe1c76007f80f5801fe072a007f8300801fe0b82007f82df801fe1282007f8776801fe00fe01e580f2807be0bfe01ef8193807be18ba01ef812480a7203d7060100f5c1e1403d7101f080540796127601e581ce80796073601e58153807961c7601e58587807960c0201e58152807960f5a01e584a0807961dda01e5875780796051a01e580ea8079606f601e5871f807961c4201e584f08079617d201e580f0807960c4601e5807380796104201e5818d8384a03c30e1500f0c319403c3062d07ec4039e0ed200e784d28039e0dae00e783618039e0b5a00e781b98039e1b1200e780838039e072600e784a88039e183600e780c68039e0db600e787d38039e01ce097680eac1f9c03ab07e500eac0c6c03ab031d00eac384c03ab0305070a401fe0d8a007f871d801fe0c02007f814a801fe0522007f8145801fe0be6007f803f80756218a01d586dc822ea00ff093b003fc0e7400ff0785003fc1b1400ff0e3b003fc407400ff0eed003fc06dc00ff08bb003fc396c00ff0c5d003fc01fc03ab103b00eac384c03ab023105f9406de0d8a01b78300806de072a01b7880f8420200ff0eed003fc195c00ff0199062e4003e0c02000f849d8003e0f0a000f84c38003e0e5a000f84e18003e073a000f82e08003e0b7e000f82dc8003e0736000f81538003e054a000f83d68003e1282000f80048003e0b66000f82d88003e06d2000f83cb8003e0bea000f833f8003e0bc6000f803f8003e0282000f81138003e0462000f88548003e1c26000f86f78003e04b6000f80dc8003e18da000f870a8003e060e000f845d8003e062e000f83628003e1fa2000f84d28003e0c56000f83b48003e161e000f83598003e0d5e000f83558003e036e000f81098003a036f039500dbc3de4036f104b00dbc2eac036f07b903d8401fe0bc6007f849d801fe073a007f82e0801fe0b7e007f833f801fe0bea007f83cb801fe0c02007f83c2801fe0b7a007f81cd801fe054e007f8152801fe0f5a007f84a0801fe012a007f8776801fe0b66007f82d8801fe06d2007f803f806de0efe01b787b7806de1ed601b780dc806de215201b7882a806de0cae01b7862e806de20960814803fc178c00ff05f5003fc24ec00ff0797003fc1e1400ff039d003fc0e6c00ff02a7003fc0a9400ff07ad003fc250400ff0009003fc025400ff05b3003fc16c400ff0369003fc082c00ff0209003fc083c00ff01b9003fc42a400ff1055003fc3b3400ff06c5003fc003c00ff09a5003fc1aac00ff0769003fc1abc00ff0b0f03594003e16e2000f803f8003e0516000f81488003e052a000f849d8003e073a000f82de8003e0b82000f83d68003e130e000f84a08003e0012000f80498003e012a000f804b8003e0122000f87768003e0672000f82d88003e06d2000f83628003e2136000f88468003e134a000f878d8003e0ed2000f85878003e0d66000f83578003e01da000f85bf8003e1e86000f82f18003e12e2000f82a68003e036e000f85b78003e18aa000f83c68003e0416000f85bd8003e0f4e000f80018003e0372000f81ab8003e1482000f84428003e001e01d5802480756173a050e80dcc24dc03730def03aa406de127601b781ce806de0b8201b782de806de0d8a01b784d2806de0ed201b78587806de0d6601b78076806de0d5e01b78145806de052201b787a1806de12e201b782a6806de0bc601b781cd806de054e01b783d6806de128201b78776806de0b6601b782d8806de069e01b780a0806de06b601b78118806de215201b78709806de126e01b786f7806de04b601b783aa806de15b601b78108806de068601b785bd806de1eda01b78006806de1576050e80a0c18040283093b00a0c1e140283026f00a0c33941189) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8184e18020600fe0081865e802060022008185358020614d20081836280206134a008183b480206161e00818359802060d5e0081835580206073a008182e0802060b7a008180768020606d2008180078020602520081830080206073600818152802060f5a008184a080206012a0081804b802061dda00818103802061d7e008185d58020620060081803e80206010200e783f08039e0cc600e782fd8039e0bfa00e781a18039e039e00e780e48039e069a00e784b88039e16ea00e785ab8039e16f600e7868c8039e01e610b68008c24ec002309870008c1cb4002309c30008c01fc002300090008c29a4002306c50008c2694002307690008c2c3c002306b30008c1abc002306ab0008c0da40023000f0008c04a40023039d0008c16f40023039b0008c0a94002307ad0008c2504002303950008c004401cf06fb0073c081c01cf0ebf0073c01f401cf0a750073c020401cf07e10073c198c01cf028d0073c073c01cf01c90073c07b401cf07c90073c205c10790011849d8004600120011803f800460d8a001184d2800460ed200118587800460d6600118357800460d56001181ce800460b82001182de8004601da001181b480046001e00118094800460b7e001182dc800460f5a001184a080046012e00118048800461dda001181af8004601ce0011803e8004614ea001185c08004600220b6e8073c0d4401cf02050073c314401cf0c530073c3e0401cf0b7b0073c040c01cf05450073c043c01cf) (ReplayFast.packedGroup 0 0x818004802061276008184c3802060e5a))))
def a10 : List (Nat × Nat) := [(7,0x3041760af04f021408203f), (8,0xf006082ec15e08503e81e408203f), (63,0x3fc1820bb057821408203f), (64,0xf807803841820bb057821408203f), (160,0xc105f02ec1640aa04f0270114041), (219,0x1dac38a0fd07703801a80c105f02ec13c07e), (220,0xe2830417c0b805b82c815e0a604f026010c036), (234,0x8003fc1dc0e406f035017c0bb), (240,0xe2837c1ac0d405f02f01760b2), (245,0x76b0e283b81a80c105f02ec0fc07c), (247,0x10007f83c41cc0e406a030417c0bb05c02d81600af), (249,0x1d58e0665d0e283381980c803e81e40e206403080e0060020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf781b4803de0d6600f784b3803de00f200f784b2803de215600f782fa803de068600f780e7803de215e00f7807b804e6049201398195804e6206e07e4807bc0d4401ef06af007bc1aac01ef039d007bc16fc01ef05b9007bc259401ef0f07007bc0e6c01ef02a7007bc38ec01ef0941007bc0a9401ef07ad007bc419401ef10ad007bc2dbc01ef0545007bc16f401ef00e7007bc2dec01ef05c1007bc020401ef0971007bc000c01ef0c93007bc387c01ef0e57007bc0ce401ef035f007bc1f2401ef007f007bc361401ef0db3007bc012401ef0051007bc346c01ef09f5007bc303c01ef09c9007bc163c01ef0999007bc3f8401ef0539007bc322401ef09e3007bc25cc01ef0607007bc214c01ef07c3007bc08ac0f8d007f870f801fe065a007f8103801fe0fce007f883581fca0023000f0008c24ec002309870008c1cb4002309c30008c0e74002305bd0008c1704002305bf0008c16e40023039b0008c0a94002307ad0008c2504002300090008c024c002300950008c025c002300910008c309400230eed0008c0da40023035f0008c1b14002310950008c2694002309ab0008c1abc002307690008c1aac00230b0f0008c2bbc00230f1b0008c2dac00230f5f0008c259c002303510008c01e4002309650008c17d400230f070008c004400ff0a69003fc020400ff0971003fc039c00ff0b7b003fc01fc01ef0207007bc3afc01ef00f7009cc1d8402730609009cc20e402730e81009cc0de4027302d7009cc077402730a6b009cc317402730b91009cc32f402730b57009cc41bc027305ad009cc2b2c027300f3009cc2b440a1d00f78534803de0d5e00f78776803de06be00f7807b804e60a1e01398564804e6154a013984f1804e612e6013985d5804e60c0e0a10807bc000c01ef093b007bc3bb401ef035f007bc197c01ef0135007bc2a7c01ef00f7009cc147402730e97009cc317402730dc1009cc278c0273060b0508401fe0d5e007f8355801fe01ce007f85bd801fe12e2007f8534801fe1276007f8776801fe2136007f803f804e60a8a0139874e804e60a1e01398663804e6026a0139877b804e6006201398011804e6009601398682804e612120f1c8073c081401cf01c90073c091c0fed007f849d801fe2136007f81a8801fe0d5e007f8355801fe06be007f83b0801fe18a6007f8304801fe1072007f87b5801fe102a007f803f8039e039200e7812381fda010305f50040c09140103021703ec401fe14d2007f87c0801fe0d5e007f8355801fe16f6007f81bc801fe1dda007f84b8801fe00fe008184f1802061592008182878020619ba0081808080206023e088e803fc25c400ff0a69003fc1aac00ff0eed003fc31a400ff0dc1003fc0c8400ff0cbd003fc1f0c00ff106f003fc04cc00ff0973003fc34c40a1d001181a8800460d560011849d80046073a001182df800460b7200118783800460bea001184c3800460d8a001184d58004616d6001182de800460b82001181cd80046054e00118152800460f5a001184a0800460b6600118124800461c72001187a1800461ea2001184b88004616f600118008801fe2136007f803f802060ec2008186298020618d200818304802061072008187b58020606620814803fc092400ff093b003fc0e6c00ff0eed003fc151400ff007d003fc25cc00ff0607003fc2fbc00ff10a9003fc1a5c00ff0343003fc3be400ff0ef70287401f6214a007d88518143a002302490008c0d44002306ab0008c24ec0023039b0008c3bb4002302070008c412c002303370008c4134002306070008c31a400230b570008c25cc00230d490008c42940a1d000f849d8003e130e000f83968003e1386000f81ce8003e0b7a000f82e08003e0f5a000f84a08003e0736000f80048003e012a000f804b8003e1dda000f80078004600fe0011836280046134a001183b480046161e00118359800460d5e00118076800460d5600118008801f60102007d865e801f600fa00e782fd8039e0bfa00e781458039e12e200e785ba8039e14ea00e7868c8039e16de00e782878039e027200e788528039e0df600e787a982dea00fb0011003ec24ec00fb0009003ec01fc00fb06c5003ec269400fb0769003ec2c3c00fb06b3003ec1abc00fb06ab003ec0da400fb000f003ec04a400fb0351003ec1eb400fb0941003ec01f401cf10470073c314c01cf0139084d40206002200818124802061276008180048020600fe0081836280206134a008183b480206161e00818359802060d5e0081835580206001e008181a8802060f5a008184a08020606d2008182ff80206066a008188238020618d20081809c8426a0023093b0008c0e74002305c10008c16f4002300090008c01fc002306c50008c2694002307690008c2c3c002306b30008c03b40023035d0008c1abc002306ab0008c0da40023000f0008c04a4002303510008c1804002309870008c1cb4002309c30008c0e6c002302a70008c0a94002307ad0008c2504002300950008c3bb4002305b10008c29a4002300110040c17fc01030c5d0040c37040103007d0040c195c01030e870040c081c010301ff0040c0804010302050040c3e640103109b0040c3e0401030b7b0040c0de4010308190040c35fc010306150040c07b4010303430040c22fc10210011849d80046073a001182e0800460b7a001180048004600fe0011836280046134a001183b480046161e001183598004601da001181ae800460d5e001183558004606d200118007800460252001181a880046130e00118396800461386001182dc80046073600118153800460f5a001184a080046012a0011804b800461dda0011865e8004600220081853580206010200e780738079600fa01e5814880796040a01e586288079618a601e585b08079616f601e588378079612e201e588528143a01cf06010073c24ec01cf07850073c0e7401cf05bd0073c0e6c01cf02a70073c0a9401cf09410073c179401cf05ef0073c0a3401cf028b0073c305401cf0f990073c29d41031) (ReplayFast.packedGroup 3 0x6c300f2c1b5c03cb093b00f2c0e7403cb05c100f2c16fc03cb039b00f2c0a9c03cb02a500f2c1eb403cb094100f2c025403cb009700f2c024403cb0eed00f2c0ce403cb05b300f2c0da403cb06af00f2c1aac03cb0b7b00f2c3ca403cb09bd00f2c259403cb007900f2c072403cb05fb00f2c17f403cb10b300f2c1dc403cb00e900f2c272c03cb018106f4407261c8201c9845d80726065601c9870f8072606a201c98634807260be601c981a7807260c0e01c98140807261f4201c9830a807260c4e01c98465840fa0273032b009cc0924027305f5081b403de002200f7849d803de073a00f781cd803de054a00f78153803de1c3e00f7872b803de1c7600f78007803de012600f7804a803de1dda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x798153801e6054a00798612801e60d6a007983d6801e612820079804a801e6012e00798048801e61dda007982d9801e606d2007980f2801e60dfa0079803c803a60e0e00e983c7803a60d5600e98794803a6039200e982fd803a60bfa00e984b8803a616ea00e9868c803a609fa00e98074806061396018180c0837a203cb076900f2c269403cb) (ReplayFast.packedGroup 1 0x1e60ed2007984d2801e60d860079836b801e61276007981ce801e60b82007982df801e60736))))
def a11 : List (Nat × Nat) := [(7,0x1820bb057821408203f), (8,0x1fc0c1057821408203f), (60,0xd620ff07e03e01ee0f106082e816c0b004f824010a07a027810407e00e), (62,0x1fc0cc06401f80c204502080c005a0290100074032011), (63,0x3fc1f00ee07083501a00c806082f813e098), (64,0x1820b705782a4148088), (115,0x1820af04f8244118088), (123,0x19701820af04f821408203f), (156,0x7141fe0fb07c03c41c80d406082f816e0af), (228,0x2e803fc1f80f807b83c41c80d4066030417c0ba05c02d81600a404f8250114041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ad0048c1b54012305b90048c1704012305bd0048c073c012300950048c39440123023f0048c304401230e550048c194c0f690011871d80046001e001182d9800460b62001181b4800460022009180ea802461c420091836a802460d8e00918364802460f0e0091874a802460bea009183468024600f20091860c802461042009183128024606360091812f8024604420e12803cc38ec00f30307003cc095400f30e13003cc08c40ea10011871d80046072e00118007800460b66001181b4800460d9a001181ce800461282001183d6800460da20011836a800460b72001182e0800460b7a0011861a800461c42001187168004619ea00118700800460fce001181c980046071e0011804a8004606c200118043800461d8e00118587800460ed2001184d2800460302001186bb8004601220011803c80046012600108043c1acc010f09670043c1abc010f09650043c1aac010f008705b8402560d9a0095836a802560da20095871d802561e6e0095815c80256012a0097831a8025e0ca6009783258025e17e6009786428025e0bf60b60804ac38ec012b07e7004ac384c012b0647004ac18fc012b080b004ac1fbc012b0c07004ac1ed4012b07c7004ac17ac0f850093871d8024e035e009380d88024e1412009384f08024e0492009381628024e1ee6009383f78024e0c960093831f8384a01230e410048c1b340123039d0048c16f401230b190048c16c40123035f0048c0d9c0123057d0048c15d40123057f0048c301401230eaf0048c1bf401230c110048c1abc012309e30048c202c012306ab0048c194c01230b6f0048c235c012308c30048c18a40d3d007981b2801e60ad6007982b0801e6120a00798728801e6048a0079879a801e60572007985b0801e61c260079832583dca002306cd0008c0e740023039b0008c38ec00230011003cc282400f30249003cc3cdc00f302b9003cc3dcc00f307ef003cc0e1c00f30383059d400460b5a001184ff800460ed200118399800461f1a001180b680046031e001183c180046024e0b928007c0da4001f0eed0007c24ec001f0c250007c0244001f00970007c0254001f00930007c0024001f039b0007c0e74001f09410007c1eb4001f02a50007c0a9c001f05b90007c1704001f000f0008c004400f30e3b003cc01e401d30f5f0074c3b1c01d30b0f0074c1da401d309ff0074c269401d300e900f2c01ec03cb008100f2c3a9403cb0be900f2c03dc03cb0e3f00f2c278403cb01e500fcc243403f3082100fcc1b5c03f3038f00fcc0c1c03f30e1300fcc1f4403f3038500fcc07e403f706c300fdc182c03f70e7500fdc3a0c03f70a0900fdc3e8c03f7038d00fdc1ccc03f70f2b085e407e60ed201f984d2807e61c7601f98776807e6127601f980f2807e6121a01f9836b807e601ee01f9871f807e613c201f981bd807e61d4a01f984ff807e6073601f981ca807e603e601f98504807e6049201f98819807e60fde01f980b5807e606de01f987d481f3203cb0e3b00f2c03dc03cb0e3f00f2c278403cb0ea500f2c17d403cb079700f2c1da403cb09a500f2c27fc03cb103500f2c319403cb06c300f2c3f6c03cb061d00f2c17a403cb0b8b00f2c1b5c03cb013900f2c07cc141100f783f3803de0fca00f78184803de060e00f7870a803de06320e12803dc1ad400f70b7f003dc333c00f706fd003dc1c1c00f7007b007bc1aac16e100e9849d803a6161e00e983b4803a6134a00e984ff803a61d8e00e981ce803a6073600e98153803a61c7600e982df803a60b7200e98152803a60f5a00e984a0803a61dda00e982d9803a6050600e98146803a6052600e9814a803a6064e00e98192803a6065a00e985c1803a61f7200e9877d803a617da00e9836b803a613c200e987bc803a61c8200e98409803a6119200e980f9803a6073e00e98710803a61eca00e987c0803a601d200f786d7803de104a00f78129803de060e00f78405803de0caa0e128074c1e5c01d30b0f0074c3b1c01d3039d0074c0e6c01d302a70074c38ec01d302a50074c1eb401d309410074c16cc01d305b10074c0e4c01d303230074c03a401ef0615007bc0c6401ef0755007bc42a404ad00e982d6803a613fe00e983b4803a61c2a00e983b3803a606e600e98561803a6020e00e98093803a61a6a00e986cc803a612ee06da803cc24ec00f3039d003cc0e6c00f302a7003cc004400f30e3b003cc003c00f305bd003cc16e400f302a5003cc1eb400f30941003cc002400f30093003cc025400f30eed003cc0da400f300e7003cc387c00f30e57003cc03dc00f30ec7003cc2c3c00f30769003cc27fc00f309a5003cc1b5c00f300790074c282401d301810074c079401d302930074c0cb401d300e900fcc278403f310ab00fcc073c03e501e581ca807961c3e01e5872b807960ed201e584d2807960dae01e5871d80796127601e581ce80796073601e58776807960fce01e583f28079603ca01f981cf807e6039e01f986bc807e61ece01f98317807e60ca208c280f2c0e5403cb0a0900f2c27fc03cb076900f2c1f2403cb01f300f2c278403cb020700f2c20f403cb0dd500f2c18a4102d018187dc806061a2206c28074c24ec01d30b0f0074c3b1c01d3039d0074c0e6c01d302a50074c0a9c01d30e1f0074c395c01d305b90074c16f401d300e70074c1eb401d309410074c3bb401d30e410074c03a40303028300c0c0a34030303250757403a6141200e9870f803a61cae00e983b4803a6134a00e9836b803a613fe00e9871d803a61a2200e983f3803a60fca00e9879b803a60d8600e980e7803a603e600e983e4803a613c200e98103803a6107a00e986ea803a60c520816803cc24ec00f300f7003cc2c3c00f30011003cc0e7400f3039b003cc0a9400f302a7003cc387c00f30e57003cc16e400f305bd003cc039c00f30e3b003cc003c00f307ad003cc250400f30369003cc092400f3032b003cc344400f307e7003cc1f9400f30393003cc04e400f30f37003cc0d0c00f300790074c073c17d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe9871d803a60c4e00e98182803a61b7a00e98450803a6188600e98709803a6051e0ad6804bc3854012f01ed064d40256039e00958710802561c76009582d980256012a009784128025e012e00e98466803a60c6a00e98593803a60c8e00e983da83952012f0615004bc189c012f08a1004bc310c012f01ff046540256039e0095871d802560b66009582d880256012200958049802560c6a009583298025611f208ce8049c384c012708d70049c1e041935009180e7802460d2e0091872a80246047e0091832981ed200230e3b0008c003c002305b30008c16c4002303690008c004401230e1f0048c395c012301d50048c3444012307e70048c1f94012300f70048c1b340123039d0048c25040123) (ReplayFast.packedGroup 2 0x2461c760091811080246060e0091804882092012b01cf004ac3884012b032d004ac0c94012b0327004ac38ec012b05b3004ac16c4012b00950074c025c01d306150074c03a4024f08250093c0c6c024f0e130093c1c8c024f02a90160403a60c2a00e980e7803a6065a))))
def a12 : List (Nat × Nat) := [(7,0xc1057821408203f), (8,0x8003fc1c80d406082bc10a03f), (60,0xff07b839017c0bb05b82bc11c037), (61,0xcbc0ba05b027808203f), (67,0x65c05d02d813c03f), (72,0x7f839c1c80de067830417c0ba05b82bc13e08a), (73,0x1fe0fc07d83b81d40e406f033c17c0ba05b027c11c086), (74,0x10107f83901a80d006783301820be05b02bc13e085), (75,0x1fe0d606a033c17c0bb05b027c11c086), (123,0x8003fc1dc0e406f035017c0b7), (192,0xed60ff07703901bc0d406082f80fc07c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6af0015c1acc00570ec70015c2c3c00570a070015c1da400570a090015c04f4005707a30015c26940057005d0015c32cc005701810015c04ec1a6d0025870a8009606e6002581b4800961c4200258412800960726002582fa800960f2e002584c3800960e5a002584e180096073a002582df800960b72002583d6800961282002581cd80096006a0025803a80096130200258015800961f460025801b800960072002580ec800961dca0025810880096004a00cb80848032e04ae00cb83388032e06ae00cb848c8032e151e00cb806f8032e019600db852d8036e0a1a00db82658036e14fa03cc803bc181c00ef023f0429400de0736003781ce800de1282003783d6800de00ea003784c3800de0e5a003784e1800de1c12003787d1800de006e0038803ac162400eb00ad003ac163400eb058b003ac02cc00eb050d003ac27b409fd0039870a800e6130e003981cb800e60dce00398375800e6130a003984d2800e6161e003980c0800e61a7e0966801bc044c006f0025001bc0424006f0671001bc2464006f0a8f001bc032c006f06d9001bc1434006f04cb001bc2abc0841002b884e800ae0eea002b83ad800ae1f0e002b884f800ae17ee002b84d7800ae0056003785e7800de0216003786b4800de13020037809e800de105200378613800de01b6091c801ac0d4c006b0037001ac00e4006b0f79001ac1074006b065f020c4006616320019835a800660d620019835680066073a001982df800660b72001983d680066130e001984a080066072e001985308006616de0019875a800660d56001984c0800660d5e00198359800660dfa00198587800660ed2001985048006613c2001984c280066134a001987b18006603020019836b800660b5a001985598006606a6001987bc82f7a002f0609042c400161c26000581c280016073a000582dc800160b8200058040800160bea0005836a8001601220005858c800160d6a00058358800161c42000582de800160b7e00058368800160f5a000584c3800161282000581cd80016065a00058192800160656000581938001607320005871d800160b66000582d880016071e000581918001606120005870a80016103e000583528001606ee0005815980016012a000581a7800160c12000587b5800160f6e00058514800161d5e000581a980016051e000586d9800160f96000581b18001604a600058405800160582000581ad800160456000581a18001601d2000580028005e06f2001782c48005e1b5e001784c08005e069a0017800b800660e02001984b88006616ea00198357800660d660019876380066161e001985038006613c200198596800661342001985ca8006600320035805e8245a002f0987000bc1b44002f039b000bc1b54002f0e21000bc0014002f0589000bc2604002f0379000bc2504002f0db3000bc1eb4002f0165000bc005c006b0127001ac05ac1659001784a08005e0da2001786d98005e073a001782de8005e0f5a001781cd8005e0672001785878005e15de001783598005e12ce001786e28005e0d5e001783558005e1932001784b98005e16f6001782b88005e0a9a001780018005e1a4e001786c28005e1552001780118005e006a001780248005e00a20017803b8005e13820017843b8005e1392001784428005e174e0017803a8005e002e016d82cf83632000b09410002c36cc000b039b0002c001402db016d00f2c153c03cb01e500fcc049c03f30b0f00fcc1acc03f3096700fcc1abc03f3057104b9407960a9e01e5858c807960d6a01e583588079612b601e583808079603f201e582be807960ae201e585bd8079600be050480b6c001402db094100b6c36cc02db0b1900b6c1ad402db06b100b6c261c02db072d00b6c270c02db07ad00b6c079402db055300b6c059402db070100b6c25c402db0b7b00b6c2dd402db06af00b6c15b402db06b300b6c1b5c02db0cb500b6c1d6402db04c900b6c133c02db0ec700b6c273c02db0b3f0548405960ad2016582b581d72000b09410002c36cc000b0b190002c1ad4000b06b10002c1eb4000b09870002c0e6c000b01650002c05b4000b016b0002c001403f701ff00fdc07ec040b0b7b0102c1aac040b07030102c1abc040b06b30102c3b1c040b0b0f0102c2824040b09e10102c281c040b005d0102c2f74140901ff885a807fe0cbe01ff83428106203f7039b00fdc3e0c03f70b0507c34001602d6000580b28001612b6000583808001616f6000585ba800161506000587c180016000a04c480f2c2c6403cb06b500f2c1ac403cb039b00f2c079403f70c9900fdc1abc03f706b300fdc2c3c03f70a0900fdc049c03f70b3f00fdc1c0416f501e581cd8079603f201e580938079603ca01fb8587807ee12e601fb835981aba03f30b1900fcc1ad403f306b100fcc1eb403f3098700fcc250403f3039b00fcc1c0403f3097100fcc2dec03f30b7500fcc1abc03f306b300fcc2c3c03f309e100fcc3e6c03f3015107c1407960f5a01e584c380796128201e581cd80796024e01e585878079615de01e58359807960d5e01e583558079616ea01e585bd807960a9a01e5869c80796000601e586c280796009201e5802880796022e01e58442807960f3201e587c1807960b3e073c8093c0e5c024f07690093c2824024f09a50093c2f74024f01810093c1e0c0dad00e9858c803a60d6a00e98358803a60d5a00e983d6803a6128200e981cd803a616e200e98533803a60cfa00e98531803a60d5600e98380803a6000600e98357803a600b600e982b4803a61b0a00e98359803a6029200e980b2803a61f360b0e804ac2324012b08130413402461c42009181ce802460b7a009182dc802460f5a009184a080246065a009181928024606560091871d802460b66009182d880246039e00918073802460f960091804a8024602520091885680246012200e98709803a601d2012784128049e06120127870a8049e0d4a0127815980b0201d301cf0074c194c01d303190074c3a2c01d308cb0074c0a3c1c6d) (ReplayFast.packedGroup 4 0x96161e002584f0800960736002581ce800961282002583d680096003200258507800960ed2002584d2800960dae002582d68009601de002584ff800961d8e002583998009616320025835a800960d6200258356800960b7e002582dc800960732002587578009606ce002583048009604fe00258303800961ef2002585ef80096002e002580a88009602d6002587c6800961456002584bb80096004a002b836d800ae0ac20a7e8012c137c004b005d026040066015a001980598006612ee06da800bc2784002f0ae105964001606d20005800880016001e0005836a8001601220005871080016073a000582e0800160b7200058368800160f5a0005819680016065600058193800161c76000582d8800160f2e000582fa800160102000583ea80016000a001783c08005e0442001781838005e103e001784188005e04ae0017815e8005e0eaa0017834b8005e051e08fc8002c0e74000b05b90002c1704000b00810002c17d4000b03690002c0044000b000f0002c1b54000b00910002c2c64000b06b50002c1ac4000b0e210002c1b44000b09410002c0cb4000b03250002c0cac000b03270002c0e64000b0e3b0002c0e5c000b05b30002c384c000b03850002c0014002f0825000bc0e4c002f0d95000bc194c002f0319000bc1c84002f0e15000bc005c003300190012c01dc004b00250015c2dc40057067d0015c1aac005707010015c15ec0057))
def a13 : List (Nat × Nat) := [(2,0x38a0ff07203501820ba05b82bc10a03f), (11,0x6b10b003f01f00e00660320130080028013c08a020), (12,0xcba0cc06403140aa045), (18,0x65d0e284041f80f807003501820b805b02c815009e04281f40e204f), (26,0xe283e01c00d40660320170094044008403e01d), (59,0x18a0c105782b4154085), (72,0x7142020ff072035019e0c105f02bc13e085), (74,0x7e03e81c00de06d83501980ca05d027813808a), (178,0x7141f00cc0640260072029)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd0056c1b2c015b006f0056c01cc015b06c70056c1b24015b00650056c3a54015b0bad0056c3794015b03690056c0d7c015b00ad006dc156c01b70559006dc169c01b705af006dc032c01b7013b006dc338401b70057006dc062401b7092d006dc20a401b7033d006dc043c01b70af1006dc3bf401b7000301f74032e0d9a00cb83658032e00e600cb83638032e0d9200cb80308032e1fd200cb81b08032e1bca00cb80328032e148600cb86f98032e134a00cb83b48032e0d7a00cb835c8032e0d6a00cb80388032e13c600cb87898032e088a00cb81e28032e0d6600cb874c8032e021e00cb807c8032e0d6e00cb86d28032e19fa00cb83388032e0d7600cb80268032e029600cb80c28032e133600cb849c8032e15be00cb84c981cd2015b07690056c1af4015b06b90056c1ad4015b0fe90056c3794015b06c90056c0244015b09e30056c3c4c015b04450056c0f14015b03e70056c1acc015b0b6b0056c3a64015b010f0056c03e4015b06b70056c1aa4015b08970056c28fc015b06bb0056c30bc015b01850056c060c015b03750056c35541d3d0091867080246031208a4803ac3fa400eb023f003ac0d8400eb0e95003ac377400eb0399003ac01d4012304d90048c0ef4012304d30048c12ec012304410048c01040123000d0048c043c01230d09055e401d61e5a00758364801d60d8e007581cc801d606be00758048801d60b5a007585f0801d600ea00ad867f802b606ea00ad878b83a7a0123035f0048c3f24012306b30048c3fa40123023f0048c0d8401230e950048c377401230f2d0048c0e6401230fb90048c110c012303bf0048c12f4012309a50048c01040123000d0048c1da401230d090048c1af401230cff0048c24a4012306db0048c3bfc0809007586ee801d612f6007587f4801d6047e007581b0801d61d2a00758796801d60d9200758363801d606be007583c1801d60b5a007585f0801d602620075867f801d606ea0075874f801d61e42007584ae801d60d6a0075809d801d6114a007584bc801d603120075877f801d610060075852f801d6001a03a2802ec3fa400bb028f002ec0d8400bb0e95002ec377400bb0f2d002ec379400bb032d002ec0c9400bb032b002ec0c9c00bb0399002ec38ec00bb0397002ec278400bb06bd002ec1ae400bb06b5002ec1ac400bb0015002ec3cbc00bb005d003ac377c00eb043f003ac133c00eb03b9003ac19bc00eb04cd003ac003400eb013b003ac16b400eb0803003ac06241131005d87f480176047e005d81b0801761d2a005d8796801761bca005d8365801760732005d8015801761be6005d82738017608a6005d8293801760a42005d81e8801760a4a005d84d2801761c46005d82a6801760276005d8670801761a7a005d837d801761a56005d80a680176026a005d8396801760a36005d87f3801760a22005d8723825ba005703990015c3364005709590015c1b040057001f0015c04cc0057012f0015c147c00570a5b0015c38ac005704e50015c16b4005709830015c15340f3d001f83c18007e09d2001f822a8007e1a7a03d2800ac1274002b046f000ac1264002b049b000ac04cc0f050005800880016064e0005819280016117600058196800160656000581cc800161c76000581cb80016001e000581b4800160736000581ce800161282000584c3800160f5a00058368800160daa000582dc800160b7e000582e0800160b7a0005839680016012200058002800560c02001583c2800560cfe0015880e80056004a00158015800560d66001583578005601da001584b2800560d56001584b8800560a9a001585b8800560aba0015800f80056002a005d84f080176213a005d837d80176194e005d83ad801761f0e005d84d2801761c4a005d85e7801760afa005d802e801d60dae00758399801d6146a0075876b801d61a6e0075839c801d6029a007582d283382002b06ab000ac2dc4002b0971000ac16f4002b05b9000ac0e64002b0fa3000ac044c002b0039000ac01d4002b0289000ac02b4002b0b75000ac02cc002b0b6f000ac28a4002b0c99000ac2dec002b00150065c000c01970d850065c045c019708b507d3402ce0a8a00b38595802ce136600b38080802ce0206050a8056c1aac015b0b710056c044c015b0fa30056c25c4015b054d0056c0844015b101b0056c3264015b0b7b0056c15ec015b00150056c0034015b011b0056c34cc015b08690056c3e9c015b00490056c2a341ae9007582de801d60b7e007582dc801d6006e007585b7801d600ea00ad85ba802b60bfa00ad8772831da00eb0545003ac2cac00eb09b3003ac040400eb0b810285400e606a600398643800e603960039812381fda005706010015c2c64005706b50015c1ac4005706ad0015c0e74005705bd0015c16fc005707ad0015c25040057039b0015c3b1c00570b0f0015c0064005707690015c27fc00570a090015c2784005709a50015c1ccc005701eb0015c1b5c0057002b001cc0d4c00730037001cc2f7c007305fd001cc3b9418ed003787b5800de102a08388015c03bc005707690015c269400570a0f0015c0e640057002b001bc25dc006f06db001bc3e24006f0131001bc34bc006f00ff001bc2414006f016b07e2400ae141e002b8549800ae1a86002b80998256a004b05fb0012c091416c1000581b480016002200058007800160daa000580488001616320005835a800160d6200058356800161c42000581ce800160b82000582dc800160da2000583d6800161282000581cd80016065a0005819280016065600058193800161c76000581cb80016000a00258043800961c8200258587800960ed20025850480096134a002580c08009600560025875780096004a0037813d82d82005709e10015c006400570a0f0015c1da4005709a50015c1b5c005705ad0015c03bc005705bf0015c0e64005705eb0015c0d94005705fd0015c0a2400570bed0015c2f7c005700170015c05ac00570a7f0015c1b6c005709770015c28ac00570c0b0015c15d40895) (ReplayFast.packedGroup 3 0xdf80c38037e1d3e00df84f78037e0e0600df819e8037e19da00df85788299201b70fe9006dc08fc01b70361006dc1b3401b706cb006dc01c401b7006f006dc3a5401b70de5006dc02b401b704ed006dc14ac01b70459006dc0f5c01b7054d006dc003401b70ced006dc0154111100ad87f4802b6047e00ad81b0802b60d9a00ad8365802b600e200ad8037802b60d8e00ad8364802b600c200ad874a802b61c1600ad86f2802b6015a00db827a8036e08c200db81ef8036e0a9a00db80208036e001a00db85518036e1a1200db84448036e0a2e00db83878036e1dfe0bfa8056c37cc015b09a50056c1da4015b06bd0056c1ae4015b06b50056c1ac4015b06ad0056c3fa4015b023f0056c0d84015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x361006fc3a5401bf0ddd006fc3cb401bf0de5006fc1b2401bf06c7006fc0e6401bf035f006fc3c5401bf0f31006fc037c01d30fb90074c13bc01d303d90074c363c01d300410074c003401d30d3d0074c1aec01d30d090074c04dc01d309610074c33fc01d30eff02154037e0d5a00df82d68037e17c200df87888037e19fe00df81ba8037e030a) (ReplayFast.packedGroup 0 0x6fc3fa401bf028f006fc08fc01bf))))
def a14 : List (Nat × Nat) := [(2,0xe283fc1c80d406082bc10a03f), (10,0xbc03f01f00f007002a013c08003b018007001e), (15,0xbc03f01c00ac04e024010007903b01a00c003801800a8052026), (18,0xf807803901900c105782a4148088), (21,0xbc04041f80f007203801820ac04e02400fc07903b018007603801800a8052026), (27,0x1f80e006a03301820bc050027412808c), (28,0x5d0067830415e09e04602200c2021), (46,0x38810107f83901a80c105781e80ec06001c00a804c01e), (58,0xe204041f80f807803781820be057827c13807e03d01d80c203801500a003c01a), (72,0x7d03d01d00e206101e00b4054029), (86,0x3880fc07c03781820af050027c13808504001f80f007103080fc052022), (89,0xf8066032010006102f014007002d0100074032016), (101,0x1c407c030415809c04802000fc07d03c01c80e206102a00fc05c02c0148090044014), (109,0x3880fc07c03c01bc0c1057828013e09c04282000fc07803080fc052022), (111,0x38810107e03c01bc0c105f02bc13e08503f01e80f2076038018407002a014809803c01a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1378026804de0092013782ad804de10d6013785bc804de131209dc8098c3fa4026303610098c3cb402630e850098c3794026306cd0098c04dc02630131009ec0ecc027b0133009ec0424027b10bf009ec3da4027b038d009ec0ed4027b08f701d6404c621820130809bc2dc4026f06ab009bc1abc026f06b3009bc1adc026f06f7009bc125c026f0769009bc04cc026f0109009bc2694026f10bf009bc3da4026f038d009bc1b0c026f08f704ab404c601f2013182a6804c61fd2013181b0804c6072e01318093804c6185e01318354804c616ca01318356804c60d620131835a804c60d720131835e804c60ed2013184ff804c60f46013184d2804c60e66013186cd804c61bae0131809982f02024f054d0093c1b2c024f06c70093c3504154100e98240803a6196200e981d8803a6092a00e982a6803a601e200e986a082a8201b7005d006dc2ccc01b7037d006dc3fa401b70249006dc08fc01b706c9006dc17d401b70e95006dc377401b70f2d006dc3a1401b70de5006dc1e1c01b706cd006dc1b1c01b705e1006dc0d7c01b71083006dc0e2401b70239006dc08dc01b700db0074c385401d30bbb0074c0c2401d3025f0074c076401d30d930074c176c01d3067f0074c0e3401d300e90093c044c024f04a10093c128c024f03f90093c040c17c1011380848044e090601138048812a2021301330084c06d410fd00e9823a803a608e200e981fa803a6036a0cfe806dc0df401b70fe9006dc0d8401b706cd006dc180401b70f2d006dc3a1401b70de5006dc1e1c01b706c9006dc1b1c01b705e1006dc0ddc01b7031d006dc09c401b7062b006dc07a401b70dd3006dc3a8c01b705d9006dc19fc01b7038d006dc037c01b700db0074c11d401d304770074c3c9401d304670074c06d401d300f905534037e16e200df83558037e0d5e00df83598037e0d6e00df835d8037e177a00df82508037e094600df84ca82f8201b70075006dc06cc01b70091006dc042c0905007585b8801d60d5600758357801d60d660075835b801d60d7600758396801d6138600758704801d60db200758242801d6076a0075821d801d602660d3c802ec3fa400bb06cd002ec1b2400bb0e1f002ec420c00bb02f7002ec08ec00bb1079002ec42c400bb07e3002ec0c741c29001187f48004604920011811f8004606c200118366800460d96001180388004600de00118039800460d8e001183648004600ca001180308004600d20011874a800461bba00118796800461bf20011874280046175a00118002800460bc2001181cb8004606d2001181cc80046064a00118147800460022005d870f801761e5e005d803a8017601b6005d806f801760266005d80858017610fe005d840d80176071a005d8081801760cfe005d82ec80176081e005d81f8801761a7a03a48008c3fa40023028f0008c0c94002303990008c0d84002306c90008c17d400230f2d0008c3a1400230de50008c1b1c002303970008c2dc4002306ab0008c1abc002306b30008c1adc002306bb0008c004400bb005d0074c2ef401d304810074c128401d303b10074c128c01d30f310074c16b401d30a1f0074c043c1f85005d81cc801761e5a005d8742801761bca005d8366801760d92005d807f801760216005d8241801760122005d808080176071a005d8087801760cfe005d82ed810e2002304750008c11dc002304710008c1e0c002305ad0008c2f84002301310008c33fc002303750008c11a4002303f50008c06ec002305d903f54001606d200058008800160732000581938001606560005819280016000a005d8363801760d92005d8365801760d9a005d85d6801761fd2005d8796801761bba005d80348017600c2005d8032801760bea005d80398017600de005d81478017600ba00e980748042602120113823a8044e08ee011382388044e0f06011382d68044e17c2011380988044e19fe011381ba8044e08d2011381fa8044e0376011382ec81faa02130b710084c1aac021306af0084c1acc021306b70084c1aec0213005d0084c3fa40213028f0084c08fc021303610084c3a5402130f2d0084c3794021306c70084c0c940213032b0084c0c9c021303990084c0e5c021301090089c2ef4022704810089c1284022703b10089c128c02270f310089c16b402270a1f0089c043c1f850109802e804261fd20109814780426047e0109874a804261e5a010986f280426065a01098192804260656010981938042607320109807f804260212011380858044e09060113821c8044e021e01008085c04cc0f05010987f480426047e01098366804260c0201098364804260bea010986ee804261e5a010986f2804260d960109845d804261c76010982ed804260cfe010982db804260b76010987b58042610720109841b80426006e0109870a8042606f20109813380426061201098412804261cfe01098714804260c4201098110804260fa601098424804260202010982418042611e6047a8080c04ec02030ce10080c0624105100ff85b8803fe0d5600ff8357803fe0d6600ff835b803fe0d7600ff8396803fe138600ff8704803fe1fd200ff8147803fe06c200ff8796803fe1bca00ff8192803fe073200ff81cb803fe1f7600ff87dc803fe090a00ff81da803fe026600ff84d2803fe0a9a00ff87b4803fe1a7a00ff85e6803fe103600ff83b4803fe087600ff81fe803fe01fe0f0e8074c004401d300050074c2eb401d306c70074c1b2401d300690074c018401d300650074c1b3401d306cb0074c01cc01d3006f0074c017401d30fe90074c0a3c01d303610074c01c401d30e950074c3cb401d30df90074c0c9401d3032b0074c0c9c01d303990074c0e5c01d303690074c0d7c01d30e1f0074c3cbc01d300750074c036c01d300df0074c04cc01d3081b0074c1e0c01d303750074c040c01d300ff0074c3ee401d30e9f0074c269401d306ab0074c1da401d306af0074c1af401d306b30074c1ae401d306db0074c1ad401d30eff0074c3c4c01d303f10074c34f40749) (ReplayFast.packedGroup 3 0x650008c0184002300690008c3a5400230ddd0008c37e400230e850008c2eb4002300050008c0dfc002303390008c0da40023035f0008c004401b70b33006dc2d3c01b7005d006dc2dc401b700db0074c0dec01d30e210074c03a40263097b0098c11d402630cad0098c11c402630f250098c119c02630f210098c11b4026301b50098c26f4026300f90098c1ad402630c9d0098c1ae402630b790098c1af40263000d0098c31c4026301170434403a6166600e987f4803a606c200e98796803a61d0a00e986f2803a60d9600e98363803a6067200e98074804c60262013784be804de0906013785be804de07560137823e804de0266013780da804de1f8e01378084804de137a0137807c804de1a9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdb81af8036e169e00db802e8036e16e200db82378036e08ea00db852e8036e1e4200db85288036e1c2200db835a8036e0ec200db83af8036e0d7200db835e8036e20ea00db8703841ca00230fe90008c09240023023f0008c0d84002306cd0008c1804002306cb0008c01c40023006f0008c01cc002306c90008c17d4002306c70008c019c0023) (ReplayFast.packedGroup 1 0xdb83668036e0c0200db83648036e0bea00db86ee8036e1e5a00db87428036e175a00db86f28036e06d2))))
def a15 : List (Nat × Nat) := [(2,0x3fc1c80d406082bc10a03f), (8,0xe203fc1a80c105782140c203f), (46,0xe204001fe0d406082f815e09f), (58,0x1f80f8056027813809003e01c407003001500a404c01e), (109,0x38810007f83501820af038818007e028), (111,0x5e01f80f807802780ec070030816806e01e), (127,0xe204041fe0c1056027812007c03b01c40c203801500a404c01e), (128,0x8003e81e80e205c01e00b4054029), (132,0xbc01e40ec0740388184070029), (133,0xbc02000fa07903b01c4070029), (137,0x5e01f80f805602780f407603a01c40c203c01c00a805201e), (147,0x5540e202140a004f01680a4040011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe98005803a6002200e98364803a60d9a00e9833f803a60bc200e982db803a6003e00e982dd803a61fd200e9811f803a60d9600e98037803a600e600e98363803a600ca00e98030803a600d200e9874a803a61e5a00e98742803a6175a00e986f2803a60c2200e98074803fe064a00ff8147803fe01fe01318089804c60b5a01318098804de06f201378087804de1c9a04388074c003c01d300050074c177401d3000b0074c004401d306c90074c1b3401d3067f0074c178401d305b70074c007c01d3037d0074c38ec01d30fe90074c08fc01d303610074c180401d306cb0074c01bc01d300730074c17d401d306c70074c019401d300610074c01a401d30e950074c3cb401d30e850074c2eb401d30de50074c184c01d306110074c16cc01d303690074c2d3c01d30fe50074c0dec01d307250074c03a4026f0379009bc0484026f0113009bc04c4026f05ad009bc036c026f0075009bc040c026f098f01fe404c6090601318254804c6036601008090c3764024302d904694047e023e012180908322a01d30f2d0074c3a1401d30de50074c211c01d30f230074c0dd401d300db0074c120c01d303b30074c12a401d300f90074c06cc01d30ce10074c0484112900db80998036e036a081a800fc38ec003f0fe9000fc08fc003f06cd000fc1804003f06cb000fc01c4003f006f000fc01cc003f06c9000fc17d4003f06c7000fc0194003f0061000fc01a4003f0e95000fc3cb4003f0bad000fc0e5c003f0369000fc007c01b70127006dc2ccc01b70b4f006dc3f9401b7005d006dc0b8401b702df042340176072e005d879680176024e005d8599801761fd2005d81b0801761d0a005d823f801760936005d81d7801760266005d8098801761a7a066a800fc38ec003f0fe9000fc0924003f023f000fc0d84003f06cd000fc1804003f06c9000fc17d4003f0e95000fc3cb4003f0e85000fc3794003f0787000fc1b2c003f06c7000fc3c04003f0c91000fc324c003f0015000fc2ccc003f0fe5000fc07dc003f01f5000fc07c4003f0079000fc383c003f025f000fc08841c25001581cb80056073200158192800560056001580748005609ce00158229800560a4e001582128005619c20015801e8005600aa0df68008c002c002306cd0008c1b24002305dd0008c17040023061b033f4002e0736000b815280e72000b00050005c002c0023039b0008c0a9c0739000b80028002e06fe000b80078002e06d2000b83638002e0d92000b83658002e0d9a000b86f28002e1d0a000b87f48002e1e5a000b874a8002e00d2000b80308002e00ca000b80378002e06c2000b811f8002e0022000b800a8002e01b6000b80058007e1e02001f86488007e00ba001f81cc8007e064a001f80748007e003e01378273804de08a601378293804de0a9a0137869e804de19c20137809a804de00ae01378288804de110a0137877f804de00060424800fc04cc003d00e981e8803a6021603d28005c003c001700110005c00140017037f0005c0054001700db0005c3fa40017023f0005c0d84001706cd0005c1804001706cb0005c01bc001706c90005c17d4001706c70005c019c001700650005c0184001700690005c3a5400170ddd0005c3cb400170df90005c3a1400170bad0005c3794001703970005c0da400170b670005c049c00170b330005c2d3c001700e90005c0e84001703af0005c0ecc00170cd10005c0eac00170d590005c27ac00170a890005c2ba4001701330005c2234001706f50005c28e40017004b0005c15140017000b06a34049e07320127833b8049e021606788074c003c01d300110074c001401d3037f0074c005401d300db0074c3fa401d3023f0074c0d8401d306cd0074c180401d306cb0074c01c401d3006f0074c01cc01d306c90074c17d401d306c70074c019c01d300650074c018401d300690074c3a1401d30bad0074c379401d303390074c0da401d30b330074c2d3c01d300e90093c238c024f034b0093c04c4024f0e3f0093c2ba4024f10830093c10d4024f0b770093c0bdc024f0ac90093c421c024f00f30093404c60696013185b8804c60d5601318357804c60d660131835b804c60d7601318396804c61fd201318742804c61bca0131837d804c608fe0131824d804c61b26013184d2804c6159201318099804c609220131885f841ea01d300e90098c11fc0263049b0098c04cc1a7900e981a7803a6114600e9871f803a6210600e9817b803a601d2013184be804c616fa0131823e804c607ee013185fc804c6137a01318079804c6000609f48074c153401d30d3d0074c003401d301330074c222401d303fb0074c0154128d00db87f48036e049200db811f8036e06c200db83668036e0c0200db83658036e00e200db80378036e0d9200db82fa8036e0d8e00db80328036e00c200db874a8036e1bba00db86fc8036e175a00db86f28036e06d200db81af8036e1e2a00db83568036e01b600e985b8803a6093200e985b2803a614ce00e98240803a6196200e985fe803a6065a00e98451803a615d200e983b0803a6169e00e981fc803a6001a00e9868483a4201b70fe9006dc092401b7023f006dc0d8401b70e95006dc1b2c01b70397006dc3c0401b70c91006dc017401b70451006dc3ec401b704e5006dc0f3c01b70cbf006dc0e6401b70325006dc34f401b7054d006dc148c01b70dfb006dc16b40f3d001587f48005604920015874a800561bba001585d68005606be001587e4800560d660015835b800560d760015839680056002a00db85de8036e08e200db81dd8036e1e2e00db885d83c62002b035f000ac3f24002b06b3000ac1adc002b06bb000ac3fa4002b0249000ac08fc002b0361000ac1b1c002b06c9000ac0184002b0069000ac3a54002b0ddd000ac3cb4002b0e85000ac2eb4002b06cb000ac0e5c002b00db000ac0e64002b0325000ac0cb4002b028f000ac19bc002b00150074c133c01d303b90074c12dc01d305ad0074c3cbc01d307a10074c10fc01d30bf70074c003417a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb11007fc0dd401ff00ff0098c13d4026303df0098c118402630bfb0098c10bc026300410098c0034026309df0432403fe06fa00ff857b803fe06ea00ff86f9803fe134a00ff83b4803fe0d7a00ff835c803fe0d6a00ff8780803fe1fd200ff811f803fe0d9a00ff8365803fe00de00ff8039803fe1d2a00ff85d6803fe1bca00ff8364803fe06be00ff80d9803fe01fe01318080804c61e2601318279804c6088a013187d98032a01ff09a5007fc1da401ff06bd007fc1ae401ff06b5007fc1ac401ff06ad007fc3c0401ff0fe9007fc08fc01ff0e95007fc379401ff06c7007fc043c01ff0d7d007fc3bf401ff03ef007fc111401ff0043007fc28cc01ff00530670403a6001e00e98002803a60bba) (ReplayFast.packedGroup 2 0x4c610be01318026804c600aa01318384804c612660131849c804c6143a0a98807fc3c0401ff06c9007fc1b3401ff067f007fc0d5401ff0fe9007fc08fc01ff0361007fc1b1c01ff0067007fc018401ff0e95007fc37e401ff0e85007fc0dc401ff0397007fc211c01ff))))
def a16 : List (Nat × Nat) := [(2,0x1fe0d406082bc10a03f), (5,0x7141aa085), (8,0x6a8314182085), (10,0x5e02020ff07c03c01c80e006082b013809804801d80e206001e00ec07003001500a404c01a), (15,0x7101fe0f407203541880c10578250110071030010007e029), (46,0x3880ff070030415809e04801e80ec071030010007002a014809804001e), (109,0x5e00f207603881840b0029), (116,0xff07a030415e09e04281c407e029), (127,0xe203fc1e80dc06a83101820af04f8260128078038818407e029), (143,0x155038816101680a404c011), (144,0x7101fe0fd06f83741aa0c10578278114040), (147,0x5e02020c104f01f80ec07103000e005201e), (152,0x3e01e00e205c02a00f007603801b80c806002d01480980480220100074034014)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe986fe803a6079e00e98228803a6084600e9801e83a4201970fe90065c09240197023f0065c3a5401970ddd0065c3cb401970e850065c3794019706c90065c25ec019700cb0074c11c401d304d30074c12e401d304d50074c3c0401d30c910074c2e1401d300fb02664032e1fd200cb811f8032e06c200cb83648032e0bea00cb86ee8032e1e5a00cb87428032e1bca00cb83c38032e0d8e00cb81af8032e019600e980748048616e20121823a8048608e601218233804861e42012180d7804861c4a0121809d804860d6a01218455804860f42012184948048611320121835c8048612f2012180c4804860d7a01218401804860ed2012181a08048620ee0121856180486106a01218110804860376012185c48097a01d3035f0074c3f2401d306b30074c1adc01d306bb0074c1cb401d30fe90074c08fc01d303610074c3a5401d30ddd0074c3cb401d30e850074c379401d306cb0074c1b2401d30f010074c324401d30b850074c03a4024306fb0090c329c0243043f0090c133c024303b90090c12dc02430e250090c0034024301af0090c42fc02430bd103974032e1e5a00cb87428032e0d9200cb83638032e08ee00cb826c8032e192200cb85c28032e129a00cb82688032e02060404800fc0014003f000b000fc3fa4003f023f000fc0d84003f06cd000fc1b2c003f0071000fc01bc003f0073000fc1b1c003f06c9000fc0184003f0069000fc3a54003f0ddd000fc2eb4003f0de5000fc1774003f000f000fc16cc003f067f000fc0d54003f05e1000fc16dc003f0e3b000fc007c019700cb0090c04c402430121009bc3c04026f0c91009bc324c026f0137009ec1014027b0443009ec1344027b03bf009ec12f4027b003f009ec37dc027b000d009ec01541111012186ee804860d9a012181cb8048608ee012183398048611e201218189804860242084a8098c3fa40263023f0098c3a5402630ddd0098c3a1402630de50098c0d7c02630131009ec11d4027b0f25009ec119c027b05ad009ec06bc027b013b009ec2e9c027b0189044c404c61fd20131811f804c606c20131874a804c61bba01318796804c61d0a01318705804c61bca01318364804c61e0201318648804c6192601318074804c6087e01318267804c607720131825b804c6080601318006804c60b5a013182a28279201d301b30074c03a4026303bd0098c12ec026304410098c04ec0263010f0098c33b4026301850414403a6036600e984bd803a60b5a00e9867f803a614be00e98532803a6080200e985d78327a01970ddd0065c25ec01970fe90065c09240197023f0065c3a5401970f2d0065c3a1401970de50065c1b24019704710065c134c019704b90065c032c01d30f010074c324401d30c930074c03ec0999001f80028007e0bba001f80058007e0d92001f83668007e0cfe001f82f08007e1c76001f82db8007e06aa001f87f48007e0492001f811f8007e06c2001f83658007e00e2001f80378007e0d8e001f80308007e1d2a001f87428007e175a001f81cb8007e001e001f82d98007e06be001f800f803a61e2a00e98356803a6019600e98015803a6094200e98276803a607ae00e98780803a6192200e98649803a608b200e987d8803a6085200e98676803a6175e00e9802683f2a00570fe90015c09240057023f0015c0d84005706cd0015c1b2c0057006f0015c1b24005705f50015c1b1c005700650015c018400570e950015c3cb400570bad0015c37940057035f0015c16b4005700e90015c34a40057002b0098c0ec4026300ff0098c1264026301b10098c287c0263079f066d403fe196200ff8300803fe00e200ff81b4803fe065a00ff8451803fe15d200ff85a7803fe07f200ff8748810da0057035f0015c2eb400570e950015c1b1c005706c90015c018400570fe90015c08fc005702490015c16b4005700e90015c0e5400570f150015c1ab4005703610015c1b34005706010015c1b2c005700710015c01bc005700730015c17d4005700650015c01a400570f2d0015c3794005703970015c3c0400570c910015c324c005700fb0015c00ac01ff0451007fc37f401ff03cf007fc108c01ff0b4f0748403ee0b5a00fb80d8803ee19fe00fb81f6803ee14ca00fb8676803ee030a0f108074c282401d306bd0074c1ae401d306b50074c2ef401d30fe90074c1b2401d30f130074c120401d303c30074c3c2c01d30f1f0074c3c1c01d30c910074c3ebc01d3000307014032e0d9200cb83668032e0cfe00cb81aa8032e1fd200cb81248032e047e00cb80748032e026e00cb8065813ba01d30fe90074c092401d306cd0074c128c01d308f10074c0c9401d303130074c0484109500cb81af8032e1e2a00cb83568032e1fd200cb81248032e06c200cb874a8032e1c1600cb86f28032e0d9200cb87808032e192200cb86498032e026e00cb822d8032e0a4600cb81ec8032e085600cb85d78032e001a00cb82a28032e1a1209e4800fc0014003f05dd000fc002c003f06c9000fc1b34003f067f000fc1784003f0e3b000fc16dc003f0011000fc3fa4003f023f000fc1b1c003f0065000fc0184003f0069000fc3a54003f0f2d000fc1b2c003f0371000fc003c003f001f0065c03a401970f010065c324c019701370065c032c01f701b5007dc042401f705ad007dc036c01f70fc7007dc1b0c01f70103007dc03ec01ff004d007fc0e9401ff03f1007fc103c01ff075f007fc3a4c16e500cb87808032e0d9200cb83668032e0cfe00cb81aa8032e1fd200cb811f8032e06c200cb83658032e00e200cb80378032e00e600cb83638032e00ca00cb80308032e1d2a00cb86fc8032e1d0a00cb87058032e1bca00cb81b88032e072e00cb81af8032e01fe00cb81bc8032e026200cb80d98032e020200cb82798032e088a00cb82068032e0a8a00ca8098c13d4026303df0098c1184026300410098404de0d92013782fa804de0d9a013785a6804de11e2013780f88376202630d0d0098c04c4026f0545009bc2fec026f041f009bc0c9411ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6cd0015c1b2c005700710015c01cc005706c90015c17d4005706c70015c0194005700610015c01a400570e950015c377400570f2d0015c3a1400570bad0015c37940057035f0015c03a400570b710015c1204005704a10015c0ec400570f090015c03fc0057002b007dc126401f7033d007dc037c01f701b1007dc24b401f7018707e0403a606be00e9878a803a60d5a00e987f4803a6049200e9811f803a61d2a00e98796803a61d0a00e986f2803a60d9600e98364803a60d8e00e981cb803a61e0200e98648803a6170a00e98074803ee09da00fb865c803ee07ae00fb822c803ee1f6200fb8214803ee0a9a00fb85d783a4201d300e9007dc139401f7040b007dc040c17c100e982a6803a601f6) (ReplayFast.packedGroup 2 0x2b87f4800ae0492002b811f800ae0d8e002b8364800ae00c2002b874a800ae1d0a002b85d6800ae005600e98295803a6094600e98277803a607b200e98780803a6192200e985c2803a60a9a00e98786803a608b600e98291803a6085600e980018380a00570fe90015c092400570a090015c1af4005706b90015c1ad40057023f0015c0d840057))))
def a17 : List (Nat × Nat) := [(15,0x1fe0f406082bc10a03f), (21,0x1c407f83f01c80d806082bc128074038010007e029), (101,0x1c407f83f01c80d806b03101820be057829012808503d01d80e803801500a003c01a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d80a6801760752005d801f832320083054d0020c0f8c008304650020c10cc00830041002ec003400bb0003002ec277c10c5005387f48014e06c2005383668014e0c02005383648014e0bea005387968014e1bca005381be8014e1be2005385118014e0cda005387368014e0732005380298017600ba00758296801d607c600758232801d602660d3c802ec0e6400bb010b002ec338400bb03e1002ec118c00bb067b002ec015400bb003d06fb4014e09ee00538085813e200570f010015c1b14005709a50015c1da4005706bd0015c1ae4005706b50015c3fa40057023f0015c0d8400570e950015c3794005706cd0015c1b2c0057035f0015c00540057001f0015c00ac00a703c70029c278c00a70f0b0029c3c4c00a704470029c1acc00a70e490029c1adc00a704f90029c1aec00a7032f0029c2ccc00a708ed0029c314400a709f30029c3eb400a700030029c3a7400a708630029c1b9400a700310029c012c00a708fb0029c33e400a7085f0029c221400a703170029c254c00a703790029c0d5400a70e150029c25241399002b8780800ae0d8a002b84d2800ae1fd2002b81b0800ae1d2a002b8365800ae0a9a002b80158014e0752005381ee8014e16f6005387de8014e1c46005383558014e0d5e005383598014e0d6e0053835d8014e0e5a005380268014e111a005384958014e17fe005381e58014e143a0053877f8014e00a6005d86a980e9a009b0b7b0026c1aac009b06af0026c1acc009b06b70026c1aec009b06c50026c3ef4009b09a50026c3fa4009b03610026c3794009b06cd0026c012c009b00570026c354c009b0ce10026c0e9c009b03e30026c0cbc11d9002b82a6800ae1e02002b8362800ae134a002b83b4800ae0d7a002b835c800ae0d6a002b87f4800ae06c2002b86f2800ae0d9a002b807c800ae0056004d822f8013616de004d8711801360d56004d8357801360d66004d835b801360d76004d839680136007e004d84468013600ae004d87db8013619c2004d839b801361116004d8232801360dda004d81c380136065e004d832b801360dbe004d818a8213a007f0f01001fc2dbc007f06ab001fc1abc007f06b3001fc1adc007f06bb001fc1cb4007f06c5001fc117c007f0e23001fc2694007f0769001fc1af4007f06b9001fc1ad4007f0fe9001fc0d84007f06c7001fc04d4007f0bff001fc113c007f0fb7001fc3bfc007f092d001fc000c07e5002b82a6800ae1fd2002b81b0800ae1c16002b86f2800ae0d92002b8020800ae1a7a002b8006800ae1c92002b8684800ae0706002b8444800ae13ca002b802a800ae00a2002b81a3800ae0a8a002b8580800ae1b8e002b81bc800ae067a002b8649800ae0866002b865d800ae1786002b81818384a003f0f01000fc3fa4003f023f000fc0d84003f0e95000fc3794003f06c7000fc13ac003f03d5000fc115c003f054d000fc34f4003f000d000fc04d4003f0889000fc144c003f0057000fc3bfc003f092d000fc000c084d00158780800561fd20015811f8005606c20015874a80056002a001f82758007e07aa001f822b8007e0a52001f8099834f2002b0f01000ac3fa4002b023f000ac0d84002b0e95000ac3cb4002b0e0b000ac3794002b06cd000ac00fc002b08ed000ac0054003f002b000fc06d4003d003f8780800fe1fd2003f811f800fe06c2003f874a800fe1e5a003f8364800fe0732003f8147800fe0056003f877f800fe03a6003f82ec800fe16be003f81ba800fe01b6003f81f0800fe09ee003f8231800fe0a32003f82a6800fe0082003f8006828da005706c50015c2694005707690015c1af4005706b90015c1ad4005706b10015c1ab400570e0b0015c3794005700150015c007c005700db0015c3f1c005701030015c0134005700570015c0fcc005704110015c0e9c00570baf051e4007e0862001f81f08007e09ee001f82318007e007e001f800683422002b0109000ac10c4002b03e1000ac13dc002b0463000ac1514002b054d000ac003413c9000580078001606d2000581cb80016000a00158308800560bba00158005800560d8e00158364800560d9600158366800561bca001585d6800561d0a001586fc800561fd200158796800561d2a001580348005600c2001580328005600e6001580378005600e2001581b080056047e001581248005600220015800f800560be2001581c6800560cb60015830b800560cba001580658005600560015803a8005600ba00158780800561922001585c28005601d2001581cc80056051e0015800a802b6021600ad8056803ee012200fb81bd803ee12fa00fb81e2803ee088a00fb8206803ee01f200fb8087803ee175e00fb82a282d2a01d30e3b0074c1b3401d306010074c1b2401d305f50074c1e1c01d306c70074c2ccc01d30fe50074c07dc01d301f50074c07c401d300790074c097c01d30e0f0074c08841c25005d800780176000a005d82ee801760016005d800f80176071a005d832d801760c2e005d832e8017606d2005d830880176175a005d8363801760d92005d80348017600c2005d8366801760d96005d80398017600de005d8038801760022005d82f8801760196005d8015801761c76005d87f480176047e005d8300801760bea005d8032801761d2a005d8796801761d0a005d86f2801760f0e005d830980176072e005d82d9801760b62005d808980176024e005d85a7801761fca005d802e803a605ba00e98451803a615d200e98346803a60eaa00e98462803a600f200e9812f803a61c1e00e981108384a00eb0fe9003ac08fc00eb0361003ac1b2400eb05f5003ac3a5400eb0f2d003ac3a1400eb0de5003ac0e5c00eb00e9003ac01d401f70113007dc127401f701270574403a61fd200e9811f803a606c200e9874a803a61e5a00e98742803a61c1600e986f2803a60d9200e98780803a6192200e985c2803a601d200fb827a803ee07be00fb8230803ee17f600fb82a6803ee001a09e48074c04cc01d301090074c13a401d304550074c34f407a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1581b0800560d9a001580388005600de001583648005600ce001580328005600c200158034800561d2a001585d6800561bca001580078005606d2001581af800561e020015802980056002a001f800f800ae0056003f832c800fe0bc2003f833f800fe068e003f82ec800fe007e004181e38010613c600418785801061e260041822380106082200418359801061c9200418001801061d3a0041835b8010609f2004186b7801060dca00418197801060062004181768010610be004181bc82132007f000f001fc0014007f0bad001fc1b1c007f06c9001fc01a4007f0061001fc0194007f0067001fc1b2c007f0089001fc1b34007f006f001fc01c4007f0369001fc3a54007f0fe9001fc08fc007f0f01001fc014c007f002b001fc0054007f0659001fc1784007f067f001fc1764007f0347001fc007c007f06c5001fc0d84007f0601001fc17d4007f054d001fc0174007f0041001fc0cbc007f0b4f001fc00fc009703a90025c3ef4009703a70025c01340097092d0025c280400970a0d0025c01541415003f82a6800fe1fd2003f81b0800fe1c16003f86f2800fe007e004b80068012e1a1209e4801fc1534007f0f01001fc3fa4007f0361001fc00fc009703f30025c2234009700030025c012c10c5005d8780801760d8a005d84d2801760ed2005d835e801760d72005d835a801760d62005d8356801761fd2005d81b0801761d2a005d86f2801761c92005d80d9801760276005d867080176175e) (ReplayFast.packedGroup 1 0x158002800560d8e001583658005601120015836280056134a001583b4800560d7a0015835c800560d6a001587f480056047e))))
def a18 : List (Nat × Nat) := [(2,0xff06082bc10a03f), (10,0xe2030415e09f04281c407e029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b83588006e0736001b81538006e1c32001b82e08006e0f5a001b84a08006e0672001b80178006e007e001b80798006e00be001b80068006e0056001b84b88006e0e02001b83578006e0452001b85aa8006e16ea001b83598006e161e001b800c8006e1e52001b84de8006e1372001b855c8006e1a2a001b868d8006e00a2001b80138006e00da001b83a28006e1112001b84d08006e0036004182a88087a0057039d0015c16e4005705c10015c2c64005706b50015c1ac4005705bd0015c039c0057003f0015c00340057005f0015c03cc0057034f0015c0e2c0057039b0015c0a9c005707ad0015c2504005703390015c17ec005702450015c3d0c005708330015c009400570bc70015c2594005707070015c00ac00830e0d0020c0d5c008306b30020c1aac008303850020c3b1c00830b0f0020c006400830b550020c2dd400830a070020c3ca4008309bd0020c26e400830ab90020c345400830d1b0020c009c008307450020c26840083001b0020c02fc1229003f85bd800fe0f1e003f804081c02005f000f0017c0054005f06d10017c0014005f03690017c007c005f06c50017c04fc005f000b0017c1b54005f0e170017c073c005f039d0017c16e4005f05bd0017c039c005f038b0017c2c64005f06b50017c1ac4005f039b0017c0a9c005f0e190017c1704005f07ad0017c1e5c005f00890017c00ac005f0b7b0017c1aac005f07010017c1abc005f0031037e400ae0af6002b81a7800ae0716002b858c800ae0d6a002b8358800ae0736002b81ce800ae054e002b82e0800ae0b72002b83d6800ae1282002b819c800ae0b62002b8079800ae00be002b8006800ae0056002f8018800be12e2002f8380800be0d5e002f85aa800be16ea002f8359800be0a8a002f8587800be0032002f8794800be137a002f84dc800be1a2a002f8017800fe069a003f842e800fe1022003f82c8800fe130a08be8018c17ec006302450018c20cc006300250018c23e4006302310706400ae01e6002b81c5800ae0736002b81ce800ae054e002b82e0800ae0b72002b83d6800ae1632002b84a0800ae12ce002b83b8800ae0dfa002b8587800ae007a002b82a2800ae0d5e002b8355800ae12e2002b8794800ae0bf6002b8122800ae1066002b8012800ae11f2002b84dc800ae0706002b81c8800ae1c1a002b8326800ae005e002b80a4800ae10ba002b8543800ae06f20b30800fc1b54003f01cf000fc0e74003f05b9000fc16f4003f00e7000fc0e2c003f039b000fc0a9c003f0e19000fc1704003f06d1000fc1eb4003f0987000fc0ce4003f09a5000fc26ac003f0769000fc2c3c003f06b3000fc1abc003f06ab000fc25c4003f0b6b000fc2dec003f0f1b000fc17ec003f0245000fc3d0c003f0833000fc0094003f08f9000fc1aa4003f00f3000fc26f4003f0d3b000fc1e54003f0965000fc3834003f022b000fc1d7c003f0b55000fc2dbc003f0231000fc25cc003f055f000fc0034003f0967000fc017c003f09b9000fc346c003f0ab9000fc008c003f0c5906b740056000a001580078005606d2001581af800560d8e00158364800560d9600158366800560f0e001586f280056175a001587f4800561bba0015874a8005600c200158033800560bea001580448005600de001580388005606c20015811f8005604920015836280056134a001583b4800560d7a0015835c800560d6a0015800a8007e1f92001f823c8007e097e001f852c8007e0782001f826b8007e1e42001f83598007e1e02001f85b78007e0d6e001f80068007e0d76001f83968007e1386001f885d8007e1a12001f800f800ae080e002b82a2800ae1bee002b8748800ae0062002b802a800ae06aa002b84a5800ae10c6002b8456800ae1006002b8263800ae0276002b826d800ae1be2002b837d800ae01f2002b8558800ae0206002b855c800ae06ee002b865e800ae0dee002b85f2800ae14f2002b82ee83852003f035f000fc3f24003f06b3000fc1adc003f06bb000fc1cb4003f09c3000fc3774003f0fe9000fc0924003f04d7000fc3a54003f03c1000fc1b14003f09a5000fc1da4003f06bd000fc3cb4003f06cd000fc39b4003f0eff000fc0804003f08ed000fc1bec003f06db000fc3a6c003f0a7f000fc0cbc1979001587f48005604920015811f8005606c200158366800560d9600158037800560d8e00158044800560d92001580328005600c20015874a80056175a001586f280056000a0015800a8007e094a001f81ed8007e09e2001f87808007e0a9a001f822e8007e001a001f84448007e00ae001f84968007e1256001f80018007e0a2a001f877f810b2002b0005000ac1b1c002b06cb000ac0224002b06c5000ac2694002b0769000ac1af4002b06b9000ac1ad4002b06b1000ac1ab4002b0fe9000ac08fc002b0361000ac1b34002b0601000ac01c4002b006f000ac01cc002b06c9000ac0194002b0061000ac3a54002b0ddd000ac2eb4002b0de5000ac0d7c002b0015000fc2dc4003f03b7000fc121c003f06ab000fc3c24003f06af000fc1acc003f06b7000fc1aec003f001f0015c10f4005705db0015c00ac007f0a63001fc000c007f092d001fc015c007f0fb7001fc3384007f0737001fc222c007f0ea1001fc2224007f09b7001fc12b4007f0387001fc124c007f0341001fc0e04007f02db001fc3644007f028f041c400ae0bb6002b87f4800ae047e002b8243800ae0d9a002b8300800ae1bca002b8364800ae1cca002b8782800ae0412002b824f800ae095a002b86ff800ae0122002b81c6819fa003f0b71000fc1aac003f06af000fc1acc003f06b7000fc1aec003f072d000fc1b14003f04a7000fc388c003f09a5000fc1da4003f06bd000fc1ae4003f06b5000fc3fa4003f0361000fc3794003f06c7000fc34f4003f000d000fc0e0c003f0133000fc04d4003f0bff000fc2224003f04ab000fc123c003f0fb7000fc0154003f092d000fc000c003f03ff000fc295c003f02d1000fc127c003f08d5000fc33b40959) (ReplayFast.packedGroup 3 0xe190017c2c64005f06b50017c1704005f05b90017c1eb4005f03690017c17ec005f02450017c3d0c005f00310017c1e54005f0b6f0017c1aac005f06af0017c1c1c005f0089037e400ae002a002b8005800ae001e002b836a800ae1c2e002b80e7800ae073a002b82df800ae0b72002b83d6800ae1632002b84a0800ae06d2002b8100800ae0bfa002b8772800ae1926002b83ee800ae1c2a002b80f6800ae004e002b8122834ea004f09710013c2414004f06af0013c02240df9001b82bd8006e069e001b80078006e002a001b83688006e000a001b81b48006e003e001b83628006e027e001b80058006e0daa001b870b8006e039e001b81ce8006e0b72001b82de8006e01ce001b858c8006e0d6a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f8007800be0daa002f870b800be039e002f81a8800be1632002f835a800be0d62002f81cd800be073a002f8153800be0b7e002f83d6800be1282002f81b4800be005e004183808010616de00418629801060c120041871a801062056004183f08010603ba00268017c003c005f00150017c1b54005f01cf0017c0e6c005f039d0017c0a9c005f) (ReplayFast.packedGroup 0 0x2f800a800be0016))))
def a19 : List (Nat × Nat) := [(10,0x1c406082bc10a03f), (13,0x1820af04f826010a07101f80b405001d), (15,0xed41c506082f815e09f04281c4080028), (19,0x65e06603201740b605401fc07e028), (21,0x6082bc13e09904281fc07e028), (23,0xf006082bc13e08503f80fc05001c), (24,0x7803b81c80c806082f81760af054829011c088), (31,0x5fa06082bc14809004400d8050010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8153800fe0b82003f82df800fe0016003f8368800fe0f5a003f84c3800fe1282003f8002800fe06d2003f83cb800fe0bea003f8040800fe1926003f801f8010612e2004183808010616ea00418357801060d6600418587801060032004183b48010614120041837480106134a0041812480106209a004184b6801060d8a004183ca8010613b6004187fb801060086004180208012e16de004b82a28012e001a004b80258015602aa00558305801560d86005580d3822da009703990025c0cc400970b430361400ce002a0033858c800ce0d6a00338358800ce073a003382e0800ce0b7200338002800ce006a00338040800ce12e200338380800ce0d5e003385b8800ce0d660033837e800ce161e00338046800ce0ed2003383628269200370015000dc2c64003706b5000dc1ac40037039d000dc1704003705b9000dc00140037001b0019c00cc009700350025c0204009709710025c1c04009706af0025c2dc4009706b30025c1bf400970b0f0025c0234009707690025c1b141349003583d6800d61632003584a0800d600a600358043800d60d8a00358587800d6134a07688019c0154006705fd0019c006c0067038b0019c0054006709870019c1cb4006709c30019c14bc0067039b0019c0e74006702a70019c16f4006705c10019c16e40067000f0019c1b44006707ad0019c2504006700050019c0ce4006703690019c180400670033001ac1b14006b09a5001ac1da4006b0b0f001ac1acc006b06af001ac03b4006b06ab001ac25c4006b0b71001ac3c6c006b0245001ac3d0c006b0025001ac24bc006b08e7001ac23a4006b0f8b001ac3ab4006b029b001ac406c006b0db3001ac2dec006b0399001ac0cbc006b109b001ac0d4c006b005f001ac0034006b099d001ac043c14d50033802a800ce0bfa0033800d800ce002a003381ce800ce0066003584d2800d60ed200358587800d60d6600358357800d60d56003584b8800d616e200358122800d61e8600358047825920067000f0019c0054006706d10019c04fc0067039d0019c1e14006706d50019c0e6c006702a70019c38640067101d0019c1804006700550019c17f40067001b0019c0e2c00670b190019c1ad4006705c10019c16fc006705b90019c002c006707ad0019c261c006709410019c0014006705b10019c0da400670033001ac0914006b0f43001ac20cc006b0025001ac24bc006b0031001ac239c006b08e9001ac2f1c006b004b001ac007c006b0383001ac0e44006b0e0d001ac36cc006b02bb001ac08f4006b0399001ac1cfc006b032f001ac4234006b08c1001ac15f4006b013b001ac1eec006b0373001ac21c4006b082d001ac067c006b018f001ac0e4c006b08a9001ac20a4006b089b001ac37b4006b006b001ac406c006b07070355400ce002a003381ce800ce0f0a00338007800ce0daa003381cd800ce054e0033870c800ce203a00338300800ce00aa003382fe800ce0036003381c5800ce16320033835a800ce0d62003382de800ce0b82003382df800ce0b7200338005800ce0da2003383d6800ce128200338002800ce0672003382d9800ce06d2003384b8800ce0e0200338357800ce16e200338359800ce011e00338019800d6161e00358482800d61e52003582f1800d61d5a0035802b800d61c26003583dc800d6215200358636800d61b42003586f7800d61df60035836b800d606920035870a800d620120035818b800d60352003585b7800d62072003581a6800d60c56003583d8800d606660035801a8017613c2005d843b8017601de005d808e831c200af0601002bc17f400af1055002bc08c400af0be5002bc343c00af0a19002bc09bc00af0815002bc285411890055800d8015607160055800a8015616320055835a801560d6200558007801560daa005581cd80156073a00558153801561c32005582e0801560b7e005582dc80156001600558368801560f5a005584c380156128200558002801560b66005582d88015606d20055802a8015e12e2005783808015e0d5e005785b88015e0d66005787638015e161e005785658015e0ed2005784d28015e0d8a005780468015e011e0057837e8015e120a005783008015e0bc60057833f8015e203a005782fa8015e071a005784ad8015e0372005788548015e1bd60057882a8015e04da0057850c8015e04de005785f28015e0726005784628015e0d86005785148015e144a005780d28015e007e005786d982a9a00ab0015002ac0e6c00ab039d002ac0a9c00ab05c1002ac16fc00ab05b9002ac002c00ab000f002ac1b5400ab06d1002ac1eb400ab0b19002ac250400ab0005002ac16c400ab0369002ac17ec00ab0245002ac3d0c00ab0833002ac009400ab08d1002ac383400ab002f002ac012c00ab0601002ac021c00ab0b0f002ac1da400ab0053002ac1b1413490053802980156011e005580448015609120055832f8122a00a706b50029c259400a707070029c1bf400a706ab0029c023416e1004d847c801360576082c8025c0914009705fb0025c20cc009700250025c383400970e190025c30140097032f0025c0c340097030f0025c0c44009707bb0025c17cc00970e410025c00c4009702310025c0af4009702bb0025c0afc0097082d0025c20fc0097031f070a400be0c0e0da6800fc2c64003f06b5000fc25cc003f067d000fc023c0e0d001b81c58006e001e001b800a8006e0daa001b81cd8006e073a001b81538006e1c32001b858c8006e0d6a001b82e08006e0b72001b83d68006e000a001b81b48006e039e001b800f8006e0d8a001b80158006e005e001b800d8012e0082004b82fd8012e048a004b87a18012e1066004b80128012e11f2004b80188012e1c1a004b81158012e12e6004b83578012e0e0e004b804481bf2008300150020c2c64008306b50020c1ac40083000f0020c1b540083039b0020c0e74008302a70020c3864008307ad0020c2504008305b30020c0da40083095b0020c08fc008308550020c2b34008306970020c42a4004d) (ReplayFast.packedGroup 3 0x2b0013c009c0097005d0025c2c3c009707690025c012c1349005d83598017612ce005d804482592009702450025c17ec009708330025c0e0c009707950025c1b54009706d10025c28240097104d0025c26ec009709e10025c01540097004b002ec182c00bb0331014c4012e13c2004b836b8012e0356004b81ce8012e0736004b877d8012e0d86004b81b38012e0096005d800b801761516005d80788017601d603c8802ac2ebc00ab076f002ac010c0d39004b80d58012e02d6004b80c68012e14e2004b80b983ada0083038d0020c16b400830eb90361400fe001e003f800a800fe0daa003f80e7800fe073a003f82dc800fe0b7a003f8073800fe0036003f858c800fe0d6a003f8358800fe0736))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5b90013c16f4004f00e70013c006c004f0b190013c1ad4004f06b10013c1ab4004f039b0013c0a9c004f05c10013c002c004f07ad0013c2504004f000f0013c0da4004f) (ReplayFast.packedGroup 0 0x2b8305800ae066202988013c00cc004f003f0013c3904004f00150013c0e74004f))))
def a20 : List (Nat × Nat) := [(13,0x1820af04281c407e028), (15,0xe282d815809e04281fc07e02c), (19,0x3041740af04281fc07e028), (21,0x3f41e20c105f02e0160040), (23,0x3ac18a0c105802b4152085), (25,0x3041740af04f021407e028), (26,0x7141fc0ba05b027810a03f), (32,0x3b583e81e20e606283040f2075), (38,0x1f40ee07603ac19e0be05782a815204f), (41,0x65e0e283301900ba05b02780fe03f), (42,0x5d20e2833019009c04c02400c2021), (43,0x7f03ac1c80d406783301900c506082f81760b2057829013c09904a023011403a), (46,0x65c05d02d80fe03f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x338368800ce06d2003383c2800ce203a00338019801460d66005183578014601da0051801f801460d56005182a68014601ce005180e7801462056005185ba8014616f6005185b7801461932005183a98014616aa00518001801460af6005180068014606b6005184cb8014600a208888019c00540067039d0019c1e140067000f0019c1b540067039b0019c0a9c00670e190019c4074006705fd0019c17d4006705ff0019c0d94006705ef0019c006c006703590019c2c64006706b50019c1ac4006706ad0019c16f4006705b90019c002c006706d10019c1eb4006709410019c16c4006703690019c3b1c00670b0f0019c0064006700c70019c1da4006709ff0019c2824006706e90019c2694006706ef0019c3254006706d70019c00cc00b70337002dc413400b702c5002dc38c400b7001f002dc234400b707f1002dc1fbc00b7054d002dc0e1c00b70d1f002dc1f1400b70383002dc1f4400b706e1002dc253c00b70643002dc18fc00b70641002dc385400b7096b002dc1d1c00b7083f002dc05ec00b700cf002dc0d6c00b70375002dc249c00b70925002dc016c00bf0191002fc220c00bf0557002fc2e9c00bf0a67002fc023c0f1d005b840d8016e1102005b80358016e0aae005b85d381e3a006705ff0019c005400670b0f0019c1da4006709a50019c1b5c0067039d0019c16e40067000f0019c1b54006705bd0019c3254006706d10019c0e6c006707ad0019c2504006700190019c3e5400670ec70019c1e14006702a70019c38640067101d0019c17f4006705f50019c0d940067001b0019c2c64006706b50019c1ac4006706ad0019c16fc0067000b0019c0ce4006705b30019c16c4006703690019c2784006701ab0019c012c006700070019c1c1c006706ab0019c009c12e5000783b48001e134a0007836b8001e13c2000780d58001e0736000781ce8001e0032000787ca8001e018e000783568001e06d2000780478001e00d600078003800ce0e06003385ba800ce16f6003387fb800ca009705fd0025c17ac009703530025c0154009709430025c0cc4006d0007857b8001e13c2000783b48001e134a0007836b8001e13fa000785b48001e06b2000780038012e14ce004b85328012e039e004b870b8012e0d2e004b83a98012e1822004b87ad8012e0462004b86df8012e0692004b845f8012e193a004b830a8012e06de004b839180b02000f054d0003c2784000f07690003c2694000f06d70003c27ec000f005b0003c3fdc000f00330003c1bcc000f0c2f0003c2a84000f01170003c001c00970f71020b400ce000600338081800ce1fae0033845c800ce023207a88013c2784004f0b750013c3ca4004f0b7b0013c000c004f00430013c040c004f09bd0013c3fdc004f0a830013c045c1fad001b800a8006e1632001b835a8006e0d62001b80078006e0daa001b81cd8006e073a001b81538006e1c32001b82de8006e0b72001b80058006e0da2001b83d68006e1282001b80028006e0b62001b81b48006e003600278013800ce0c02003383c2800ce203a003380198012e0096005f84b88017e0e02005f84ad8017e0d5e005f83598017e161e005f800c8017e0ed2005f85048017e1f2a005f84d28017e0492005f864a8017e150a005f85bd8017e0dae005f802f8018606ca006182fa801860bfa006184828018616ea006180478018616e2006180e7801861c2e0061881580186209a0061834b8018601aa006185aa8018613c2006187fb8018615ee00618608801861eb6006180d5801860166006181a4836fa00bf0769002fc269400bf06d7002fc3e5400bf0601002fc0a6c00bf0661002fc00ac00bf0353002fc278400bf06c3002fc3bec00bf0bc5002fc178c00bf04c3002fc130400bf0a6d002fc05ac1569004b81b48012e001e004b80028012e002a004b800d8012e004e004b80198012e073a004b83c28012e0daa004b81cd8012e054e004b870c8012e203a004b82e08012e0b72004b80058012e0da2004b83d68012e130e004b84a08012e0bf6004b81228012e1e86004b84198012e11d2004b879a8012e1c26004b81c28012e0462004b847c8012e039e004b88468012e003e004b801f8012e0d66004b87638012e161e004b80638012e140e004b83b48012e134a004b85048012e0056004b83618012e0afa004b83b48012e134a004b84748012e13c2004b81188012e11ce004b81cc8012e0c02004b85428012e05fa004b80268012e0726004b818f8012e1c2a004b81b98012e0dae004b80a98012e1d6e004b80d08226a007f06af001fc2594007f06ab001fc023c16e100338300800ce130e00338396800ce13860033836a800ce0736003381ce800ce054e0033870c800ce0b7a003382e0800ce0b7200338005800ce0da2003383d6800ce128200338362800ce14d2003384d2800ce1ace00338124800ce192a00338542800ce0ed200338298800ce197a00338587800ce15de00338359800ce0dda00338357800ce0d56003384b8800ce16f6003382fd800ce1e8600338419800ce11ce00338474800ce1e6a00338015800ce0e56003384b2800ce0706003381cc800ce20420033884d800ce1c2600338378800ce06a6003382b0800ce0b5a00338078800ce0462003380ad800ce11f20033843f800ce039e003380b5800ce211a0033865083e9a004f001b0013c0054004f09870013c1cb4004f09c30013c0e6c004f039d0013c0a9c004f05bd0013c1704004f05b90013c003c004f06d50013c1b44004f07ad0013c2504004f00050013c0da4004f00330013c039c004f0027001fc1b14007f0a69001fc2694007f09ab001fc0924007f104d001fc1da4007f109b001fc2c3c007f06b3001fc259c007f06af001fc1aac007f0971001fc2dec007f0b6b001fc17ec007f0d3b001fc26ec007f0f35001fc03c4007f075f001fc1e54007f0c57001fc32f4007f0e13001fc040c007f0b6f001fc00bc007f0545001fc15cc007f0973001fc0034007f002b001fc29ac007f01b1001fc043c0cd1) (ReplayFast.packedGroup 3 0xe190019c16f4006705c10019c16fc006705b90019c002c006706d10019c1eb4006709410019c16cc006705b10019c0da4006700330028c014c00a3005d0028c039c00a301cf0028c3b1c00a30b0f0028c006400a306970028c1d4c00a300c70028c1da400a309ff0028c282400a308cf0028c0d6c00a309a50028c1bbc00a3104d0028c18d400a306d70028c1b8400a309e10028c1ed400a301ab0028c012c00a307c30028c0e1c00a302eb0028c1b0c00a30f890028c05bc00a306db0028c25dc00a3010d0028c033400a3091f0414400ce0bfa003382fa800ce0036003381ac800ce001e0033800a800ce0daa003381cd800ce073a00338153800ce1c32003382de800ce0b82003382dc800ce0016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d802e800f60d5e003d8076800f6007e003d8355800f6039e003d870b800f61fa6003d853a800f616ea003d85bd800f60fc2003d801e80146001a0051800180146069202348019c17d4006705ff0019c17ac0067001b0019c0d64006700150019c2c64006706b50019c1ac4006706ad0019c003c006706d50019c0e6c0067039d0019c0a9c0067) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x338005800ce001e0033836a800ce0da2003381b4800ce06ca003382fa800ce0bfa00338019800f606c2003d8123800f60492003d8142800f61412003d8587800f60d66) (ReplayFast.packedGroup 0 0xce00360033800a800ce073a003382de800ce0b82))))))
def a21 : List (Nat × Nat) := [(3,0x3589974bf41c507c03b81c00d406783301900bb05b02c015e0ac04c024011408603f819009e03f01c00dc052020), (13,0xc1057821407e028), (19,0xd6265d2e807141c009804802000f205e02780b4052004), (25,0x3041720af04281fc0e003f), (31,0x63405b02780fe03f), (37,0x5d20e283c41c00d406603201820be05c82c01280900460184080021)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xec7002dc2c3c00b70019002dc031c00b70769002dc27fc00b70a09002dc3e5400b709a5002dc092400b7104d002dc00ac00b70795002dc1a5c00b70753002dc278400b706c3002dc0d5c00b70221002dc42a400b70055002dc069c00b70ac3002dc193400b7005b002fc2a1400bf0ba3002fc1c9c00bf05e7002fc0e0c00bf036f002fc018400bf005f0031c2a2c00c706710031c34bc00c7010f022640186071e006180af8018604b2006180ee8257a00bf019d002fc246c00bf089b002fc02f402e5005b83b48016e134a005b83618016e034e005b87ca8016e06b2005b836b8016e02ca005b83e88016e1f12005b80a98016e025e005b84028016e0f06005b81b78016e02d60fa68003c0054000f039d0003c16f4000f05b90003c016c000f00e700034016e0066005b800d8016e001e005b800a8016e0daa005b81cd8016e073a005b81538016e1c32005b80058016e0da2005b83d68016e1282005b80028016e06d2005b801a8016e007e005b83008016e0f0a005b880e8016e0d66005b800f8016e161e005b800c8016e0ed2005b85048016e134a005b81248016e0056005b85428016e0e56005b83308016e0532005b83618016e0dae005b81a98016e13c2005b81cc8016e1a86005b87c48016e12ee06da8003c00cc000f001b0003c0d64000f000f0003c0054000f06d50003c0e6c000f039d0003c0a9c000f0e190003c002c000f07ad0003c2504000f05b30003c16c4000f03690003c073c000f00130003c2c3c000f0a090003c0924000f002b0003c1a5c000f07530003c233c000f06350003c001c00b70e41002dc1ed400b70607002dc2a141df5000781b48001e001e0007800a8001e0daa000780e78001e0736000781ce8001e054e0007870c8001e04920007834b8001e0036000781ac8001e0b62000784678001e0c86000780098001e161e000788268001e13c2000783b48001e134a000780158001e0d86000780d38001e1eb6000786088001e0f2a000783688001e0f5a000784a08001e0032000787ca8001e1d8e000780058001e1c2e0007858c8001e0d6a000783588001e0d5a000782d98001e0c02000783c28001e203a000780288001e150a0007834c8001e02ca0007857b8001e00aa0007836b8001e100a000786df8001e000e005b87c48016e06de005b81a48016e0826005b82248016e016604dc8009c003c002700150009c1b54002701cf0009c0d440027001b0009c0d640027039b0009c0e74002702a70009c3864002705bd0009c17040027000b0009c1b44002703390009c0da40027035f0009c1acc0027005d0009c1abc002700ed0009c2594002707850009c4074002706ab0009c32640027055d0009c410c00270b7b0009c40ac0027000d0009c014400270b750009c2d540027003d0009c000c00270013002dc265c00b70235002dc012400b709c9063040146040200518772801461c6e005180f683852007b000d001ec1574007b0b75001ec000c007b0d25001ec018c0469) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6584e28019616d60065835480196185e0065855080196022e0065855f80196116a05088024c1abc009306ab0024c2dec00930b750024c000c009305690024c1b5400930e190024c1cb4009306d10024c0d7c009305750024c018c009303610024c08fc009302490024c278c00930bbd0024c1534009309a70024c26a400930e250024c1b8c009309c50024c2dac009306a90024c30bc009309bd0024c012400cb08850032c221c00cb03570032c167c00cb0e550032c1dac00cb038503da4012613860049881180126177a004985ba801260006004980248019602ce00658591801960a120065868180196135a006585ce801960dae006585aa801960df6006583048288a00c706ab0031c2dec00c70b750031c000c00c705690031c1b5400c701cf0031c0d4400c703590031c1b4400c707950031c1a5c00c70b6f0031c2d5400c703570031c42a400c70acd0031c25cc00c70c990031c003400c701e70031c0d240469005f83558017e0daa005f80e78017e1c32005f83688017e0ed2005f85048017e134a005f81248017e209a005f80158017e0f2a005f834b8017e13c2005f83618017e16de005f88548017e0222005f80d38017e1686005f8566825ca00b7039d002dc16fc00b705b9002dc324c00b70129002dc1b5400b701cf002dc16f400b700e7002dc1e5c00b70b19002dc1ad400b706b1002dc1ab400b7039b002dc0a9c00b70e19002dc002c00b706d1002dc1eb400b70941002dc16cc00b7) (ReplayFast.packedGroup 3 0x2384b38008e00c6002381248008e177a002384d48008e0e5a002384d38008e1c4a002383718008e138a002385b58008e0d52002386178008e137a002381af8008e13c6002381b08008e16ea002380018008e0ad2002381a88008e1386002383d68008e1282002380218008e14b6002381cc8008e0c16002386f88008e169e0023834a8008e1f0e002386d98008e1542002386298008e1afe0023808a8008e0046006582a28219a00c706ab0031c1e5400c700630032c15cc16dd004383578010e0d56004385bd8010e0e5a004384e18010e0da2004381af8010e0492004384f18010e177a0043852d8010e134e004384d48010e1be2004387128010e1f0e004386d98010e0dc6004380888010e0086))))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3490006c2dbc001b0b550006c00340469002380078008e002a002383688008e073a002382dc8008e0b7a002380738008e06d20023800d8008e0066002380038008e00b6002383598008e0d5e002383558008e16f60023819c8008e130e002382d98008e0daa002381cd8008e054e0023870c8008e00160023870b8008e0b7e002386498008e0252) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5690001c000c001b005f0006c2bbc001b00630006c0d84001b02490006c278c001b0bbd0006c008c001b00490006c0e64001b01a70006c1bec001b0ea90006c2ba4001b) (ReplayFast.packedGroup 0 0x706af0001c1aac00070b7b0001c2dd40007))))))
def a22 : List (Nat × Nat) := [(1,0xdda6af31a07141dc0e406f03301900c105f02e81700b7057827c130090047022810a07f038013c08003f01d80b8052004), (3,0x30416c0af04281fc0e003f), (9,0xcb80c105c02d815e09f04802140fe03f), (30,0x5d004e026009e03f01b80c005a029010007402200e), (40,0x35019e0c506082f81760b804f826411c085), (45,0x65d0e2830417c0b805b82bc13e08503f81c0080029), (48,0x358835017c0b805b82c813e07f03b819c0a8036), (49,0x5f80e283b81bc0c105f02e016e0b0057827c1300900450100076029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2153 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2153 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2153 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2153 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2153 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2153 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2153 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2153 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2153 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2153 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2153 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2153 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2153 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2153 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2153 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2153 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2153 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2153 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2153 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2153 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2153 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2153 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2153 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2153 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2153 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2153 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2153 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2153 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2153 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2153 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2153 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2153 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2153 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2153 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2153 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2153 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2153 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2153 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2153 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2153 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2153 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2153 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2153 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2153 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2153 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2153 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2153 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2153 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2153 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2153 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2153 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2153 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2153 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2153 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2153 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2153 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2153 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2153 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2153 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2153 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2153 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2153 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2153 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2153 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2153 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2153 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2153 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2153 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2153 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2153 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2153 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2153 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2153 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2153 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2153 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2153 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2153 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2153 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2153 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2153 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2153 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2153 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2153 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2153 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2153 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2153 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2153 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2153 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2153 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2153 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2153 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2153 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2153 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2153 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2153 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2153 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2153 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2153 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2153 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2153 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2153 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2153 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2153 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2153 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2153 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2153 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2153 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2153 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2153 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2153 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2153 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2153 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2153 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2153 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2153 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2153 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2153 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2153 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2153 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2153 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2153 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2153 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2153 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2153 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2153 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2153 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2153 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2153 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2153 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2153 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2153 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2153 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2153 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2153 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2153 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2153 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2153 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2153 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2153 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2153 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2153 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2153 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2153 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2153 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2153 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2153 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2153 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2153 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2153 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2153 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2153 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2153 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2153 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2153 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2153 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2153 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2153 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2153 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2153 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2153 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2153 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2153 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2153 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 63, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2153 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10495) : outRef i%2≠0 → outRef i/2<2153 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he123_143 : i<9152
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
      · by_cases he143_153 : i<9792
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
        · by_cases he153_158 : i<10112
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
          · by_cases he158_161 : i<10304
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · by_cases he159_160 : i<10240
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10495 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10495 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10495 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10495 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10495 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10495 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10495 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10495 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10495 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10495 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10495 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10495 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10495 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10495 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10495 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10495 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10495 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10495 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10495 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10495 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10495 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10495 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10495 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10495 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10495 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10495 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10495 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10495 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10495 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10495 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10495 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10495 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10495 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 41, newAt (2112+i.val)<10495 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2153) : newAt i<10495 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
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
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
