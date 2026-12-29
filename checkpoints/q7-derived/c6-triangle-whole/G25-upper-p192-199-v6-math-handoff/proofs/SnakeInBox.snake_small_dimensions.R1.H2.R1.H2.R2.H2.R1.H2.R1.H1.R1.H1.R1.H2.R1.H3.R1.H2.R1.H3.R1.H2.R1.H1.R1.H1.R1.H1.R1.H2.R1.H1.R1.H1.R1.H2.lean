import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa62297653956615f194db536565c596d7663afceaf4f14eb84f3d5a5a7329a4316923631be9b4a68e97442d881d20f29c0a6ce9a2a5ce97249612544949251a682983a5c42fb434820fa60a970324c37a0de696e294020428f8200165058515ec57a10a033c0cec2f60ba42e50b8c12b else (if page < 2 then 0x7fe5fa7622d88da83e9eda6b6a0ea7b171b6d1ea0da7ae9da6cc95fc6c8dbf14fb5a954fb921fa8069e9a77e9c6a6e69a9a5e8ed13b48eea3b4da846a01a8267ecc326c6c8c222f29a8a5e457416ada8716a5a7369a8390648018964b418764a5927647e9dda75e9cda70e9b6a696998 else 0x7c7593a6519945651194393818f964058f663dd90564198f864024b492f268b93066939c1e4ba9a264b392ee68a9a4a77f5aa63fc9c8157b977a65296ce6889722641994e61a9852618985a5df95e5f1490fe335926e41e90760bc8ad60bb8fba3f38fbe3847e962e58bcdefa84f20bd)) else (if page < 5 then (if page < 4 then 0xa42279b9eaa909a5268fca3ca8f19ce68f3a4fe6dc9b7a8cf9a968c499e68aca4ca675a2aa94698168799802602a1de93b93524d3a2e648291c647a91fe89e8f3e3c1a1ce86da3ae89aa2c2867a2428b1849daa26a91ab66ac1ab38326838831e833a0ca880a1f687c7ed5fb4a0c6827 else 0x19a86571924637188462017d05bb16e986d5bde8236451cb47291c897215c677139c1e7041c086ff9bd96eb5b676d4db486cd9b056b59a0666b18085df966c54ad515504932e49a122743bd08e3bc4ca6298c9da16b84450c1c222063a811a05a921a05e922a54e923a5567eaa43a910) else (if page < 6 then 0x3fbcfe70d0433e07481cf04d011fa95aa53a9199e36765969558155055353924e453834d352c74af52aa4a6529149f527c462118745f1153454914e4528e583958e4c387ce0737e0df73530d4a34f4d13341ccfc33bccdf2bd0adc24b49201ae06b71ad46b41aa06a71a8469f19c066b else 0x9f164629dce4558ea25ea9d865e99c0a39f9c0629d8b025528ade7c7953a7639d7a6f195326ea951a2b6793e2af79dde5078c5e257899e177179c5243b10ea64cd020407cca46d00a6229809d564b992c64ad76c4c416cb597cc1647e559f273577c274d0875969527549952541e5000))) else (if page < 10 then (if page < 8 then 0xa912a43a906a40a8fea3ea8f6a3ca8eea3872716e58459ec19d08c5f98c6117a2a68769a9d5dda194f7b3dd62cda4d69599896623a216947960e93e960693c953e844a10e842a4c692d901e8849016904a2063018c028f08bfe8eca3aa2bda10283fa0fa8eda36e8d77832463996e44c else (if page < 9 then 0xa0f113a14a25fb5fcdbb4a925e143548b472a3e56484801dc00d4f2f6ed6a476a413f49b3dfe57f448f5004cfdf0044024007001900549af56513974b3918b5af9b9e6b85a633544b466fa1bc66cedaf367a5c0170000686639c76720a7ee694e7705b066ff566dcae727ea52a932a45 else 0x9e496909c9e6b7a067a69ea5f3f9e7e2aa8176487923250ba31427e853667e9efe14e7a71f5a959e53e7f9e15f9d72755a44e7c39f0230c8c2e0e8844e6d4a319f3e9b326d09b3a14a9f827e2964216898c2087737e90a9cf5e915728ba2660a537584c6668d0e8945cc649e99b4c61)) else (if page < 12 then (if page < 11 then 0x4635a655b015964e659906b89b6e1cb645a9e8dadb8179e934646612642666a0a1c1552d426b4a0ee5ee99ae75b07adf0fa2898d8483e7ba0c8c326599e7378ffe80c7ad66117f81eba9dae76a7ab27a1533a60ca25575368585270014f7840c904e0aa82a75ea84c9138c53809383a1 else 0x28510e643942cb1aedb9c69f00ca4c9d97665dc4611fb471b9086a4e09c423080665d51eb96fb90b02ce0285f610eedbb29b180c800e4934021c02d6b5c45f0eb502a25881f1a9446dc5e7244e7a0a5cc6b723c813f9a7908e04ff30c214f1c1de976f71ae56dad3456f1d9ea67ad2d0) else (if page < 13 then 0x3d457eb69ed0f16ee02571c9477b1eac8103cd05801c20a07202081140f06dd25cc4db7d964c434fd58878a26f9a2f66567db1c9b17dc60f1770aad32fca908d253934e50b2440b826c02485692f144d20a302605e50716135c19e066848447e15fa4fcdd2e092071a69eaa4a40ac963 else 0x9fb4cfd9cfa1599cc1c366774bb35f717d935386bc3974e4e2d20b416e419e63988d5323a0fe43f94dcd932a4e192515a86f4dc591595b1224bcecf9acc4b4233e8e5a0ae8589ad90b76c29bda233a9390645e955fa97e79ad652b69bdb087828b8b49a45166f54193a38ced002b0406)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x6c581688f72660a388cc34b2dd26a42dd279c5c90e74a5cba64297a65ad42410928531784a8d69e5d08f6daa7bd418d0647c255c740207b279e4effa0562d59ec26cd06281f99bd071c75c27bc9cce8be1fa44d55bcc7ec4af80dd9a6157613229379a8587e508866704493eb0d0c8e7 else (if page < 16 then 0x42c20935dd5be3a9222d476ba44f01ec5b13d144e7783c251038071803c95a93cd90bc3df8b89119c45a1ed1590115c3af1b5ddab8e767129f6a7d90a367d21e707ee0ec16f80dc835b99dda7807d248191d67381ff1c7f99e168c5dd1b82a4b247803d804d1f9d88f773e606475df5b else 0x2396352744dd1177e269577317b7a27607e90ca3ce744a9409ba5e0894126a99599e01a2ce571a301c50a4ae8b4a39a8f693428d0a4aaa5479ca734259078e1e2d666975d78013ee04d122d42d209e75da3d58fc19916652975b102ee67f55b7cc109eca7af6c19df51489a620032824)) else (if page < 19 then (if page < 18 then 0x25847a16e4601d91841906f6277c278a83d68758d0639a6fd639d8d16371fe263698db9af66b75f7905e95b177353fcf3069844f7a8d86c1a8d44d6740a29a504210890f408f0299bd414fa4cb9b996aa545c39902a06b974a9db75649dbfa56273b9b008df992a3b4781a64b9e2c8e6 else 0x66540be14280865f557792d11a4e35422e47495e69900dd99599285a72ad8032311e9481819309c666e85f09a920961fed9ec64606c2db0c64c4eec71606c22801b075dc00d18c396dd62c177f1435c96116ceed441411c500d1061718ece088de371eb0088050c5719071c5a40a46ba) else (if page < 20 then 0x569e38079c5d2f568dfba9c9145b231cf3b3bf1dbd7ccc2590a7c16172aa63a063c59879fd28522bc8971b7c7c41ef8f4d59a27c26b3286f57c4308a1ca42e8e5d90b112d6c6627686e92124859a661651209d95020057f125849712dd8ef94a12c81aa4d4b90c69366e69b9b77851f7 else 0x2f5d62506a810e91d8f3c5e25ca6777dd1a780cf7d3aa4e7b3428d0b510c0d303fa48974755c52fc8f583ff53ea0190ed877c270d715803b8f75df92e624e4042cc4456f27255fc67765a817ed76f9df70398ba03b324c513d8ed63ffc9fe9c2cfab9a3a32f62b9dee8c6633e8a5d8ac))) else (if page < 24 then (if page < 22 then 0x19896c42392a37a8e65da19cd4dd92558b4625088b5b518a439c5e5f5ce58a562cd6ec5e480b0154d8d98d8d3e0778c88d224d6c377780a08dcc8b3629cb455b096c55689877974c87039856d19a3cf2a2c4d8dd71f81940e5d8f27d1109b79cd23557edca9696da6e145de02630d454 else (if page < 23 then 0x4b340d012707ce82002d3030dd81126c7bb1f0142b3dc431e8a90866215c859211482e20c0db7634a78a38ad8ca1e2454d3f3e77b9dd4509151169c2384ef762d53ab3b0068962fc0958f996bb22c58c012a9d968da88dc51a5e154d3d96b027197465b08c553dc891223865b62e45df else 0x12c15391e796ed21a88712e996bd74e978301fceae01f966950e17e55f917ba44780cd1281870238e08d1e5d9401ee486b62718a319287aa1ddc848211d8a190a54565f8e47d026189b0b488775f4e4307694f5f1a1cf6a65c48a65fb94cd3d818f321348de0b602d47328c462f60458)) else (if page < 26 then (if page < 25 then 0x97e54ee7c217d292f97f2543977622d5771a2966d1224036442097d8a0065ff8f1067963d54579fe99cc53f4f4463c57ec90997db9e954ef8f2c67519d94fe53d94f351f6a1763a54f553e18ea950d90c9ca105700040d21ec487297587a01ebc8e276a56d62249e7e76a14d77676694 else 0x3aa94e67622330a2ca5f099b96f29a41dd999116fc2d26442218d6629b0e4bf598e3723b0a3bb929d4f922598759c4e7142291d1790917cc76ea3c67fbd4f197b665074567f79971dc093be4660d7a5e0a238c041e428683ad04a279b943d5cd959750784a13ab5427587142676866a8) else (if page < 27 then 0x1cd00c0776dd3b56080f077f58c192c57c36a807124199dec129589514544662e6c51c775e50d650a16614b578d77f9df33a0ddc5760848370cd9076e15def782ddc896188377815ddc330445c144493124c11be1e5142563c216791a5743977672a8d41cfb92e5aaa8c8ce5f8c9c20a else 0xa95d46b5ddceb639d06121a217355b3817203b450f045811401d04fa54e979a15091db21b8075560c5765bc111420051ab98a8113)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d702b69d7a75e9d7a75c49a60f1c288371dbb5b5e735a75e9d776265573a498ed833e9d7a75e9d701b5e4098d47b1a75e384a75e9d7a75e0e82e629d763040aea75e9d71fbc0af222a3eba75d84a000575f0328d2b8f6d88a6224e016215723 else (if page < 2 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d776169d7a75d765a75e9d7a75d4898f669d7837a9d7a75e9d7a75e9d7a75e9d7217a5641e229d73aaa9d7a75e9d7a75e9d7a75e9d7a75dcbca75e9d772be9d753be9d71e729d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0x74ae9d7a75e9d7a75dcbda75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7985e9d7a75e9d7a75e9d776229d7a75e9d7a75e9d7a75e9d7a75e9d70a6e3a8a75e9d7a75c80361069d7a75e2c2a75e9d7a75e9d7a75c8b7a75e9d7a75e9d783a69d7a75e9d7a75e9d7)) else (if page < 5 then (if page < 4 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75c48aa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7) else (if page < 6 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75dd24a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75dd84))) else (if page < 10 then (if page < 8 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75c0f2a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else (if page < 9 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7)) else (if page < 12 then (if page < 11 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7) else (if page < 13 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else (if page < 16 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7)) else (if page < 19 then (if page < 18 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7) else (if page < 20 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7))) else (if page < 24 then (if page < 22 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else (if page < 23 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7)) else (if page < 26 then (if page < 25 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7) else (if page < 27 then 0xa75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7 else 0x29d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7a75e9d7)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0xa0846682111c104081040638208102080e70410204101fe0810407e0318102080fc0638204101f80e60408203f01cc0810407e03dfe04101f807e080fc06e01f8203f01b80be080fc07601f8203f01d80be080fc0760379d84be7611f9d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9b84a66e11f9b84466c0b603b00f8070037019009a080c40520118203101680465e12d9784a65e11f9784465a111d603b01780af580ec05a02bd602f01680afb01780b40572908fca423329088e20290138027380bc052027bc052027003c7c2331f088db01d807c0376c03e01b005f601f00d802e32111ae03700f805eb807c02e007dc03e01900bfc032017003cf017807c01f3c05e011007cf00f804401f7807c02200f9a02d00880366804401a00bb402200d005c9014806401324052011004c900c804401348064022009c8044012005,0xaa40a8e0a780a490a1a09eb09bc098d095e092f090008d208a408760848081a07ec07d607c0075c06f80694067e0668065205ee05c00592057c05660550053a052404f604c8049a046d04570441042b03fe03d003a3038d03770349031b02ee02d802aa027c024f022301f501c70199016c013e011000e300b500870059002c0000) else (if page < 2 then (0x33413a08d045e482a41320898103c81840830207d0308106fe161bf8506fe11fbe8586fa141fe07d03d80eff81f40f605bbc8586f2141bc84de040f206902cff03c81dc06ffc0f207702bff03c81dc0cfbc0ce04f017ff037819c09fbc0d604f017f9034819c053610a7d842836109dd8425b61094d8423f61088df02b813c03f7c0b604f00fff030817c03f840be04f00fff030817c09f840be057027e102f816c09ff40c205d026f90308164033e40c205902be1028813c0234409e04d008d3c23f4f088d3819c06e02f014009e04a0076781bc09e00fcf037817c09f9e051027803f3c0de051027e7817c0a204f9e04d025802f48164092045c5032811400b8a06502a81171409a045002e2819409a045c502a813408b8a05502481168213ba084de8212fa084b682129a0847e8211d,0x9860957092808f908ca08b4089e08880872085c082e080007ea07d407be078f07610733070506d706a9067b064d06370621060b05f505df05c905b305850557052904fb04cd049f04710443041503e703b9038b0375035f02fb02cc029d026e023f021001e201b401850156012700f800c9009a0084006e00580042002c00160000) else (0x39c19e0c7043f2831410a045e506a831408baa0cd0628117541920c5022e6832418a04580030417c0bc05c02c01410106082840830106082c4083820b10508107041720a1020c041820bd020c041820bf020e082fc142041c105f82c4083fe0bf057827ffc17e0b704fff82fc16e0afff05f82ec13ffe0bf05d82bffc17e0bb05bdf82ec16e09fbf05d82dc15f820bf057827f0417e0b704fe082fc16e0afc105f82ec15ffe0fb05f82efe81780bb05902a813403afb05d82ac137fe0f705f82dfd817c0b805b82c812c036f106082c4153e20c105882b7c41620ad054f883041620aff105882bc153e20b105782b7c41da0b1056df82ec15e0abb105782b4157d60bb05682afac15e0ad055f883a41620a9bf05b82bc14f6e0af053821f841820a104ef0828413a099e1060828413fc20a104f82770414209f04eee828413a08ddd050827412bba09d04d82368413e09d04ded82ec13a09bbb04f8274137c20d9050826764132097044d0827c132097d705b827c12fae09f04b821f3c15e09f047e682b413a08d,0xc3a0c0b0bdc0bad0b7e0b4f0b200ac90a990a690a3a0a0b09db09ab097c094d091e08ef08c0089108620833080407d507a607770748071906ea06940665063605e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 5 then (if page < 4 then (0xff07d83ac1b7fa0fb06d82effc1fa0fb05dff83f41f60dbff07e83ec1d7f20f70748367fc1ee0e706bfc83dc1ce0d7ff07c83dc16ffe0f907b835ffc1f20f7073f883b41a20b1f107683a41630107883bc1a3e20ef06782bffc1e20ef067fe83c41da0adfd07883b419bfa0f10768397c41da0eb056f883b41d60cdfd07883b41d7f20f107482a7e41e20e9064f883a41ca0a9f1074839c153e20e90738327e41e20e9073ff837c19e09fe106f833c13ffe0e106f833ff41c20dd04ef0837419a09de106e835413bfa0dd06d8277841ba0db066fc83841b2099e106c8324133f20e106c8327e41b20d7064fc83841b20d7f1070834419be20e1068833fc41a20cf064f8834419e0cdf1077834419fdc0de068033c1940c604767831c11e04fd1067823c09fbe0d1067813f4419e0c7027e8833c19604fed066831411bda0dd06683174419a0c5046f683341960c5dd066832c18bd60db067832fac19e0cd065ed833c19a0cbe90648314113b20c90628227a41b20c9062ec832418e0c5,0xbe80bb90b8a0b5b0b2c0afd0ace0a9f0a700a410a1209e309b409850955092608f708c80899086a083b080c07dd07ae077f0750072106f206c3069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a40375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1980ba0480130074010fe05702400fc02e0087f02b012007e0160043f815009003f00a0021fc09003f008c021f809003e008c021fc09c04801f8038010fe04801f8026010fc04801f0026010cf062830409e045020e7831417604f02280ef8a0c4e2811202081fd03efd81efe40f3ee077f1038f781bfb40dbd606be9034f28197840c3be05fdd02eed816f640b3aa055d1028e68137240937e03fbd01edc80e6cc06762031af017d680b6ac05752029a7013d280967c03f3601b9700bca80563c01f1a00d89004c3801e1400b0107883841830107c83c41830107c83c41c30107e83c41830107e83c41c30107e83e41e30107f83c41c30107f83e41e3fe0fb07b82fff41f60ed06efe83ec1ea0dd,0x871082807df0796074d071106d5068c0650061405cb0582056c05560540052b0516050104ec04d704c204ad04980483046e04590444042f041a040503f003db03c603b1039c03870372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01dd01ad017d014d011d00ed00bd008d005e002f0000)) else (if page < 6 then (0x15808e7011d600d005ec01a00b9c012007b802400f14012005e005ed4757e8072dd846affe07c03300fc0780267f038019807e0300133f81980c803f0130091fc0f805b01f80f0036f806602d80f004c01b7f032016c07e02400dbf81f80ae03f01f005dfc0f805701f80f002efe07002b80fc0600177e02e815c07c01d00bbf81f00ac03f01e0059fc0e005601f80c002cfe06402b00fc0480167f02e815807e01d00b3f016c0ac03e00d8059fc0ae05601f805c02cfc05702b00f802e0167f03f015007e03e00a3f81f00a803f01e0051fc0e005401f80c0028fe05d02a00fc03a0147e02e815007c01d00a3201740a802400e8051fc0b605401f806c028fe07c02780fc07800f7f02780fc07300f7f038013c07e030007bf817409e03f00e803dfc0ae04f01f805c01efe05602780fc02c00f7e02b013c07c016007bf81f809c03f01f0039fc0f804e01f80f001cfe07002700fc06000e7f02e813807e01d0073f816c09c03f00d8039fc0ae04e01f805c01cfe05602700fc02c00e7f02a013807e0140073f816c09803f00d8031fc0ac04c01f8058018f804f01e003c013ac04e00b0038013fe07e02400fc07c0087f03e012007e03c0043f812007e0398043f012007c0398043f81c009003f0180021f80e004801f00c0010fe06702400fc04e0087c03381200780270043f817409003f00e8021c00ba0480180074010,0xff90fe60fd30fb30f940f740f550f340f240f0c0ef40edc0e930e4a0e010db80d6f0d260cdd0c940c4b0c020bb90b700b270ade0a950a4c0a0309ba0971092808df0896084d080407bb077f073606ed06a4065b061205c90580053704ee04a5045c041303ca0381033802fc02c00277022e01f201b6016d012400db009200490000) else (0xfd06082f70417a09dfd05e82eef417609df905c8267e41720a9f906082e7041720a9f905c82dee416e099c105c82dfd01780b80590290129ea095f5052d28257d417b7a0a5f505cde82e7d4167660a5bb05b82cf941520a5d504e82567412a0859d04c82571414a085c504a82171411a085c504482162c10b0e085fa07903af7039f7033809f4819c04fb40ca045d6023ce023f605b00dfb02e816fb815c02f640ae017aa04500af502a8116e815408b640aa045fa04101ec101e80b6080f4077e40820398203900cc101c80a6080e406f28057a80f7d00afa025f4073e80cf9019f6037019da029012e6023,0x760073e071c06fa06d806b6069406720650062e060c05ea05a1058c05770562054d05380523050e04f904e404c204a0047e045c043a041803f603d403b2039d0388036703530332031102f002dc02c802a70286026502440223020201e101c0019f017e015d013c011b00fa00d900c600b2009f008c007900660053003300130000)))) else (if page < 10 then (if page < 8 then (0x1ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698affda41fc0fc03f01f2fc08003f81f40dc05e01f00efb81760b0057829811dcc0d6064031c10d0007c83d81ca0c505c4e80f403e01e00ec05401afc076839c1980acee05f02c015e0a60477141ca0cde283941930007883b01d00d0057e082dc082037e283341936004001840bc05c0280082c006102f01700b00500106f02f814009f04d025bf41ea0e5fd07c83d7ec1d60abed07582afb41d60cbfb07683afdc1ce0a7f7077839fa41ce0a7f7074839f9418a0a5f50728317b41ca0c5e90728317ac1cbce0e5fb06d826fec1b60cbdd06d826fec1ba0dbdd06d832fdc1ae097df06b825fdc1be0d7d906b825fdc1b20d7df06c835f5418a095f506a8317741aa0c5d906a83176c1afb60d5d706af203501980c80628213f417a09dfd05e82b6f415a09d,0xa0909f109d909c109a909910979096109490931091908da0876082d07f107a70750071406cb06a80685063b060c05e90592053b04f204d004ae048c046a04480426040403e203c0039e037c035a03380316030102ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00d900c400af0066004400220000) else (if page < 9 then (0x10007083781aa0d0062f141980c805702a005c0289700f806e03001780a805200e8003c41dc0ec06802a78804101ff4037681a80cc064e046b1f107203501a20cf0628212d30270039698130018b5009c04c0070031dc0e8073835c19e0b70537702f81600af055023a5c03e01b80c005e02a007001eaa002800c0048003c81d80e806102f01700b003801075638181a80cc064dd86afeac70307201fc0de064027f4038b81bc09e02ff907883b81d80d00587503681980cb0456d02e813c09b0457203501980c805a02b0150044012e406a033019004401200500180096903901a80cc0640117202d01580a8022009002800c004b7808802400a003001256022009002800c0048d808802400a003001212022009002800c004a081d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf82700396a0afe09800c72c38b83980cdcb0e060e403270236c83680b5b60d5e0d402a6b03438330099d58e5a0ea03574038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28338181c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce7c717e046dbd60689,0xe910e470df00d8c0d420d1f0ce00cc80c720c4d0c280be90b930b4a0ae60ab40a3709f809e00987094808ff08c30887081807a9075f06f006a6065c061205c80571053f050d04db04a90477044503f903c703950363033102ff02cd029b02690237020501c6019401550130010d00ea00d400be00a80092006d0048003000180000) else (0x11802c00e004001900a00223005801c008003201600a46007002000c8058028008dc06282f013a09a042e282f01600ad0550216000fd07a03c41d60bb8003f41f40f407602ef8417009904b02501110007e83d01d80dc05dfa03701b00d506202537017809d04d0250119800bf05d02d815c09efe06002fc1740b604f4001c20de06e03401410007083781b80d80684600b002000c8058011c00c00508270130090fe07783a81cc0ce0574001fa0f40760370179c00c00508278130090ae04f024011e08a0437402e01520a60520223d81dc0e8073831814de80ec07403941880a4ca055026811c08c045e002c415c0ac0540242000f907b03d01d00b88003e41ec0e806c02e2000ff07d03d81dc0de8003f41f40f407602f2000fd07d03d01b80bcf806c83581a80c804c7003641ac0d406402637817c09f04d025811ddc0b005782a814c08e8003c41dc0ec07402c2000f107703b01d00d0d805c026412c0940444001e20ec07403401610007883b81d80d00584001e20ee0740340161800a104f02701300908003fc1ec0ee06f02fa000ff07d03b81bc0bef807483981c80c805470034419c0cc0640243f01da0ea0720330159d80bc05682a814808ccc056024011a08a0424001fa0fa0760372000f9074035418a0b8e2832410b7e04001fc0f406102b80f806ffc0f206102800dc03e019b401e00e00690330190091e20eb05d82c015a0a4e282dc06f6c09001b0042000c105f02c013a099fd07c83c41dc0e806783378a0bb01df8833c17c0af055029813f0007e83d01e20dc056ce817407a01f00ec05401a,0x124511ee1197114010f710ae1064101a0fd10f870f3e0ef50eac0e630e190dcf0d850d3c0cf30ca90c600c170bce0b850b3c0af30aaa0a600a1609cc0982093808ef08a6085d081407ca0780073706ed06a30659061005c6057c053304ea04a10458040f03d203880365030102ac0255020c01e901ba0170011a00f700a100570000))) else (if page < 12 then (if page < 11 then (0x2fc02a0051ab819c04ecb80ba01d63405b00db1a02b805da18190048d620d606a01580a9c581c80e003201838812808c016008202900c8046000fd07a036c17609dff07e83e41b80bbe046af02d01580a9c20bc04e826812808ce2833410b2c02680f005e02d01500a72c15c0ac055f10182041ff07e83c41dc0e806802b63005801b808003e0190044b007803001680a80220058f013c08203700f806803300078839419e0c50587f83c41c20d50678317e41e20ee07603041530007883b81d00d0056fe83e41ec0f107402e23005800f8064022007e805c02c01520a4043fe83c41dc0e80708337f81f80f807002040837803e81e40c2049014ff83f41e80e106d82f23405a01d007003600a9501a807402c015802b5416c0a802080e7fc1fa0f907402dff01f60ea05d026ff41f20e806c0306d815c0a8053821ba81740ae05602afa81740ae055822b9816c0ae053821bf81f60ea06d02ebf01f60ea06d02eb5816c09804b821a000ff07e83d01b80bb8003c41dc0e8068030015c0a804800c3fc1d80eb06783281760aa8003f41e20ee074033c19b7c03e81e80e806c02e00f2dc07e03801bc0d40660274b80dc03e01800bc04c00e84012005001800480180096004001840bc05802800825006801c00c00520260124b00d803c01800b40540249401a007003001480900112801c00c00520260120022fc08003f81d80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d2e03700f806002f015003a20050018008002200e0044400a0030010004401c00c,0x11d211ad11881163113e111910f410b5107610120fc80f8c0f4d0f040ee10e8a0e5b0e380de20d8b0d340cdd0c930c4a0c010bb70b6e0b240adb0a920a4909ff09b6096c092208e608aa086e083207f607ba077e0742070606ca068e064405c60570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x71026c12e03380e006002f015005b1a02b8150037013e362e882b8150037013d540138034014009afc0900086b107001835783800fe05f02a013eaa0538220084037017809e04d02280c004001100274037681f40da066016eb032e8714098048d5c1c50260122aa04400a004d01800800320110074b00d804d01e00c005a024008d54088013c09a0300100064023c20cf05d82bc13e09de7c6ed8c00e004001900980236014007802d014804401c00c0045d82b414009d04a022fe41e20e106782bc15355022005002680bc052020008df00fe07d036018409a03b8003841b00d0067827c13b5500920110050026aa013c02200f0027c83c415e0a90520222aa04400a004f02280c004001100676a35781a80cc064f907883b81d00e106782c2aa044009e04d02280c00520200088012aa044009e04d02280c004001100300126c0b601f00e006e026009f56381955025c06e03200f806002f01680380096804401e00e006c0140060026af07001800b405602a44009e04901800800320110075802780c005202000c805002200ced46af011f02357804e2005002780c0052020008801fb51c0e3c05e02780f804001f00b0046fc08003f81cc09e03eec070834019a0ca0568277b018a0bc05682a810bf20f1077034016e0af054eb102d01580a90007c83841bc0dc06802663c05b02780f807602000f803b811abc0c205f02a013e2004f018008002200c0044780c205b01f00ec04001f00770235781e40b405900cc001c20de06c034018009e04c02438811e02d80bc03e019008eae0e282175707140cbac41ae05a02a74007001a80cc06403063605b02b806c02ee280e403268906601335703300997e015802c,0x137f130e12cf12831244121f11fa11ae110710bb107c104a0fd70f730f0d0ec40eac0e620df30daa0d610cfb0ca40c4d0c0e0bcf0b860b130ad40a7e09fe097e0927088d082b07df077b070c06e706c2065e064605e20598054204f904a30471041a03b6036a031302af026301f2019b01760151011f00d30094006f004a00250000)) else (if page < 13 then (0x2c008003081780aa04501063405b02b808203fdd806102f815009f8d016c0ae054009fab1c0c1cc0e40330192f016007c02000f806402c00e00460010407c03c0148098048019008c4009e04901800a404001f008d54088014009e02d01480800232e037013c07c03701780a4023fc0fa06102f01540a003b010554088013c08a030010004401f10027812406001f00c80466c0b602080ec06e02600b4b00d804d01e00b40520119401a009203701780a40232803400dc06002f01480923c06102780f803e016008c600b0037010007c0320148f017808203700f806401df20f105802a4148088ff06e036c1940bb04fda82aa838013806000e7c835c1760b704f80daec14009f04e823010bee0f107483581920b6ff07883b01d00e1067ff83ac19e0cd05d82b7e41ca0a905302239f83f81f807e03e5d204e0240038010ba409e048007802174813009000c0042e9027813001e00c5d204f027003c01cba409c04c0070031c20db05d82741335541f80ae03e00baaa83f815c07e0175d00660260098018e06023aa8110042014009e0450180080022008aa812e037019c07c03b01800bc01c004b0833810007f03381780a004f01f003bf81f40f407903081780b803c0100066d80bc05801f00dc04c02000f806401d2808c02dc0d003701800a40400190045e02c013c07c01f00c8058022008bf02000fe07d035817809e03e8c01600ae03701480800320118f015c09e03e010007c03200ee405a02b0088032015005001b901a80cc029012804801400688013c092030014808002200ebc02000fa07903380dc0537804001fc0f207403400df9f1c540de04f017ee03301780ac05002741280900426e02800f806002f013008002200e00444009e04901800bc040019008eb1030817c0a804feae6b1d62023d62013,0x14ba1463142413e513a6135a12eb127b121711b1114d10eb1085102e0fd70f800f290ed20e7b0e240dcd0d840d3b0cef0ca60c5d0c140bcb0b820b460b070ac80a890a4a0a0b09cc098d0951091208d30894087c07fc077c06fe068206050587051804b4045003ec038a032802c4026d021601d7016700eb00870048003000180000) else (0xe203fc17f8d01bc0cf05f027c12c02e00e4001f20e506b8314171c506a83041580a004e8242000ff07c83d01b00b7d6210106081f80e1a242000e406782c00f80700265d004801b80a004f01f00dc05e02901000671a02d813c04101fe34057027808203faaa0fe04e01f8039740120010aaa0fe04f01f803d5541c009e030007ae802600315541fc09803f0062aa83f81c007e03055507f03300fc04cba009e00f5d004e0073f81f80f90600046e8169c045748b52022ba45a704f008803dc20d5060827fe41c20c105f02f01600a08003041760b8058028013f9741980c803f81f40f205e02080ec06fc507e033019007c032eb1039e5c09702e815c0ac03700f806000edd81c502d015a3c05e01f008003e013e046af02f815009e01f8003c41dc0ec06483141611e01f008003e0130076ae0e2814409e011d5c1c506ac001f20f607a03a01c00d6064031758197438a0cc0644001e20e506803141613605b01d807c03b01c00dc04dab838a055d6065d0e2819758197438a05102780475707141cbac0cba1c5002eb032e871410b8d8bf20b6057010407f740b6057010407fe20ee072834018a0b0d106483141700b0054829358197438a061028813f58197438a0558003f41d80e4066032018a0bc0424600f205501b808003e019cb80ba05702b0057a007c03701800bc054029012003b58071410a065d5c1c5002eb032e87141abac40be054027807eaa013c05e00f0024b00d803c01800b405200c,0x10f810d5106f10250fce0f840f450edf0e520e130dd40d950d700d310cf20ccd0c8e0c4f0c100beb0bc60b8a0b650b400b010ad20a7c0a2509a5095b094308d0089e0854080807b107670728070306920653060905a50580054e050204dd04ab0479042d03f103a80352030602d40263020c01cd015e012c010700d5009600570000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x36d07141ac0d4032815b8a0e504e007000bc5075836c1780bb05902a8135fa0f907883b81a00c9056f6a2aa87141ab7402000c105f02e016001e00e55507f02b00fc02caf04f823c109fe0fd07703b41ce0e106f03773c13e08f0424001fe0e406a033c17c0b7afc5550096782bc11e0848a04302132f8304083ac438a17e08083040f0064030815007dfa0db05f02ec16409f01d5802800e006002000c805002200e0044400a002f014808002200e0044b80ce04f01f00c005e0290077c83c41d20d40660314109b0838a0d4ff07c83d81dc0e106782eefd17441580a8012eaf07001a80cc0640304001fa0f907583701798d8ba212805b02a00d003001780931a04a015006802080dc05e024de05f028013e09a043df810007f03d01e409e03e01bce817407a01f00f0076023d6065d2aa071422004f01800a4040011c505c02c01520a6042fd03c81840bc04f02680b4041fa0f907b03a0183c507b02e016e0b2053025a000fd072837018a0bcfd07883b81d00d005871409a005e204b808202f016804400f0007f03e41e80e807302e016dab8aa81c5088013c06002000c8047901a80c5060827413409904b0212000fd07a03ac1b80bc8003fc1f40ee06f02dffc1f40f907b03b81c20cf9601b007802d01500900231e02f00dc05e02000f806401dfc0fa07603a01780b804101dcb00d604d01e00c005a024008f002fc1620ac03000b35795501c006002a00dc03e01b00b8013880bf057fb02f816e0a604b00db5784781c00d402a013c07c02000f805801dac0cba1c5072fe83c41d80e8070832415f800bf030815408340060018408203e01d80e0061dacc6c0ff078833c16c04101c8043b51abcaa812e039019009e03e01d80c005e004ed46af037819009e02f9d02e807c03c01d80c801a00bfe07c83d4180011,0x14ca147e144113dd1387135512ef12b01281121e11ef119811731144112210fd107d10270fab0f470ee30e8d0e680e120dd30d870d3d0cca0c640c1b0bb70b600ae00a970a3509f909a20958090f08ec0895083107be074e070406ba0664060d05a9054704e3049a041a03f703ae032102ef0299025d01f9018600ec00a0003c0000) else (if page < 16 then (0x25c0cf028813c07c030017809bb01600ad05502332f02e815804101ef3e0e281a80cdda8e826afe2839c1ae0b805b82c814c096d406782ec16e0a004f8213f41a00cd06502b413b55023c05e01d80dc04001f0070012d4155412001200870235785801a808003e81840a804f02481140418d01740ac03700f807603201800bc03400efd07c83c41dc0e806a034019e0c80628213000c205002080f8076038018004401c008aa8111037017807c030017808003e01900255408802100a004f02280c005a02000c8047811abcaa811e030815006e02f010007c009ac0cba1c503f81f40f205e02080ec06ff40f407903081780a004d02280f00417809b02d810007903a015c07c03701370232e87142c008003e81840bc0500104d82300b603b016007c037010007c03380058028012408203e018006402200ef205002480c005202000c804401d550220084028012405e02d0100046000f9074039c1c80be05b82a406da00a00300148090040019008803b000a004101f00f005201900880325011801800a404c02000c8058023dc0de05f02c015e0a004f8213fc1fa0f9072036c1800b604ceb108003fc1dc0e406f02ec16f0007f83f41dc0e406f035017d0007f83e41dc0e406f035017d41034016006002901000640110007f83f41c80d406782fadc0bc04101b80bc03e0119601f409a03001680900231002801040520190088032f808003f81f40ca04501df1023c02f010007c03200be2047803e019008802e000ff07e83d01d60add5e0fe030817c0a804f9401a005e029008801e000ff07e83d01b609d8003f41e80f10668277fc1fa0fb07c83c416fc40a080bc05a029008f3f07f03e00fc078ff07e83e41d60adcc06402e80ca03afc05d02b008203dd5e0e00398183ec1ee0ef0724001c20de06c034013bd58e065540bf04781c808404001fc0c805702780f804001f0024b80e406402780f806e03001780a802400e00500125007902480c0052024008f6907e03e0102061020f8833c17c0b00578298109fa0f907b03c41537809402000f206701b80c0053e20b80548298148088,0x180a17a6176a172b16f916d41670161a15d1155e151f148513f8136e12e4125711ca113d10bd10410fc30f430ec50e480dd90d660cf50c860c160ba50b420adf0a790a1509b1094d08f608a0084907f2079b074406fa06b00664061a05d00586053d04f304b40478043c040003ce039f0355028701e2018b013f00e900ad00490000) else (0x3880f90708300023c40708274133dc0e406082f815e0ad0470213b81c80c105f02bc15208e04272033c17c0bb05802bc1090007f83e41a80cf05d82bf9019e0be05782a814c084eae6870bf033810007f01f7083741ac0cddf06e03581780a004e8233880e104f8277e41b40d904cf8839017c0af0548238109f20f107503a6e816c0b38003c41d00d40678314160084e283c41c20dc06c03501a00a0f1077839015fd58e5a0f607703a81d00e4063029b901bc0d0067832818c0af04270837c1a80cfea07202dc1520a7f1077839019fd5c0e5fe0f10778393fc1be0d4067fe83841ba0d6f907083681b3be0d4067827f681ac0d4ea0730393b41cfeec1600af056827410bfa0f907883b41d00e405beec009cb807c030017808c03e0118f016c09e03e01d808003e011c6c5d1057829c082039e203c415e0a9e200f75884780a804f01d80dc04001f0076002f013c09d04d026012809004644009e04d01800b40400110076340a082d815c0a804201b809e03e01c00c25c06e02780f806002f0150046000ff07e83b01760b98003e41ec0e806c6082b4152041cbc0ba05b0240066010f805b0260082039ba009e04c00dc02fc08cba1c502d015be81e40c205e028012405202000ce370e28302fc08003f81f40ec04f01f00eef008003f81e40aa03700cc001fa0fa07283141790007e83e81aa0c505e65d0e283940abc80cf05f02dc1600af0425b01d80dc03e01c00dc064030017809801d97438a0e5067013a740ba02d01580a803e01e00ec03401200500180090007c83d01ce0e0067832018e0c5,0x122211e511b5115210ef109910420fec0f930f640f0e0ede0eaf0e590e2a0e080da40d400d110c9e0c3b0c0c0bd00ba10b890b5a0b2b0afc0acd0a9e0a7c0a5a0a4209f909a3098b093408d008840854083e07cb075b06f7066a060605bc057f0550050404c80489044a03db03b6035202fb02b10267023501df0155011600710000))) else (if page < 19 then (if page < 18 then (0x76a2d3804f1a071025c0ae05601b806001f008f4107f03800fc060dc06682f017609d04a022e000fd07d035417809dd601c5066032000b97438a0cc0640196000ff07e83b81bc0be05dc600aa04501c00800320168003c41dc0e506803178a0810276ed0e283fc1f80f807603a019e0cc0640204083cfc1fc0fc07c0204083f00f7074836416ddac1f80f804081077687141f80f80700330190081020eed07f03f01c0081020c001fa0f406d03301960bc0456ed07f03e01c0081020eb107c03801020418003f41e20e406783341610007f83c41d80d006282c32e02e813c04101fcb00de06b01e00c005a024c705b02a014f970bf00af055810407bc502700c744197438a10007e83c41dc0cd05e02c01000790308178070020cba1c506a833809dc409704780f6030017808003e00ed625d02aac7807c02f010007c026011ed46af2e81556000fe07903a015c09e03e010007c03200ede06a02f814009f04e8238109be0db05e028013a094cba1c507f03380de02fde06e83641a80be050027c11d0007883841bc0cd0500277a01bb4aa812e037019007c03b01800bc01c004b5009002780bc02400f00265d0e282140cb6c06e033815c07c03801b80c806002f00770837c18209ff407203501980c806282f01700b2cbc63507d02f01640aa04d00eb5884d816c05a02c811407c03801b80ca2002f01480800320110070032aa013c03e00f0026b12e91554120010e006e03301800bc05d82b013a09b04c0250120084ee06a034019e0be050027c1090007c83c41d40e405f02dc15e036e406782ec1600af04f8213880ff07e83c6000fd07c837c1a80bc05c7f83e41e20e40680334161fa0f907883901a80cf0628300160084008c001e20ec072034015e0adf9070834019a0c104cfe83e41e20d4068033c18a0b00427101e20af056ff83f41f20f70788314177c407c83c4180011,0x1587156214ef14b0145a141013d11392133b12e4129a127711dd11911155111610a310570ff30fa70f680f110eba0e7b0e240df50da90d860cb80c790c080be30b8c0b5a0ad00a6d0a2409d80975091e0884082b07f9076f074006d0066a05ea058605470508046404010390033a030a02b3025d01d3017c013300c30093003d0000) else (0x1c50270126aa04400a004901800a404001f0088013761740aa811e072035018205e02080f803e00eed46af2aa04b80dc06401f00c005e02d00700131b02d815c09e02080fee883b818a0c1057810407bda8d5e5d22aa8260031c504f813b589748aaa09c00e6382d8130097c104e826411e084c5060828013a09a042f5033019609bd4067831c13e09d04d8212fd02a013004101ceae0e2833019155438a0fe06603200fd820af04280fff81980c803f014409e011e2835410bf80e006a03301820bc050027412808ccba0cc06403140aa0458003fc1dc0e406f035017c0b7e2837c1ac0d405f02f01760b2c103f810407fac40fe06f032013ef01600ae03e010007c03200e0046783281760af04d02301170007e83d01cc0dc06282f3f41c20d4068030417809de041c504281a80cc06402d015b58197438a07203501980b4056d6207d03081740ac045cba1c507f033819005f00ff5635781cf8802d00980478814103380f8060029012005b5807141ca055bf40ac04e010407b7e8ba25540880304108050024810405e0110027c03dc1b20d40640262fc08003f81ac0bc04f01f00ef7683f81c00cd04e82040839c03dd6065d2e807142200ad04e823409e030010003b9f84041e20c103f01f358197438a11002780c005202000c804401dac0cba1c507f03380be01fbf45d10608104058028f007003481980a804c0240114009ac438a0f9037819005f7e018204101600a2e9030414209000e0060021abc1fc05f02a013c03f740aaa007ce04f024011e085d5c5540e2844009e02d014808002355025c06e03380f806002f01680380091002280c00400110070017b51abc29c0ce03701900bc054028013c09200ed6065d0e2833c17c0a004f82777601ceaa008fb51554120010,0x144d142a13aa13101276122a11d111851162112310f410b8106f10400fea0fab0f790f2d0efe0ea80e850e080dbc0d580cf40cc50c860c170bc10b6a0b140aae0a4809fc09a3097e094e08ea08b8087907df0796073206d906c4062a05de055104f804ac043d03f103b20359030d02e802ac023901b9016200c80062004a00320000)) else (if page < 20 then (0x1ac0cba1c506781fc0fa0790278104076037d6065d0e284001c20de0678280133b80c505e028013a085e284001fa0f4078835414009d04a02401090007f03e81e40b004f01f00ec06fc20d5068033819a0c4046022a000f9072835c18a0b7cb812e05d02d815c0ac054013c07c030d600cc064014409e011d621c508083f81e20e5060024008203e0106b106002e810007f03e81b80c805e02a010407602a0107703901820af056827c109800b805702b01520a60520240111b80d003e01800bc05202600700231a02d815c0a8037013c07c038018009003e0088c011406e02000f806400bdac1fa0f607703841bc0bb03f7141fe0ee05d82c015e0adcba1c5066032000bc5066032012004f00f803fa018a0b805802a410b8d03880f101700b3880ad0408104023c402080c4023ac0cba5540e2844009e030010006c02e011ed45d12aa03040e404f02080f807602f0100047581744aa8110060813c0820300178080023abc2c00fe04001840b805002781140418d816c0a802080e6000fd07b83d01de0eb07202f3e41980900308146000ff07c83a01ae0c9ed617807f03e010007402c00defc02a0130090004f083681b20c9f9078838419e09f04ec001f20f406482a4133c508003fc1fa0fa07c03c41c80d40668106800c0052026010006402a0110075d02aa84e817407a01f00f00770207f020c001f20e706b8326000fd07a03ac1c209d8003f41e80ec0708276000f1076034018a0c1057c001e20ee07603401800ae05602434013c09203801800a4048020008803a000f907a03c41d00e40660314132084ed46af32e15501800ae05601b80c804101f00e004000e0027022aa071418206002780e0060020008803eaa047c19c06e02f014009e045018008002200eaa812f06701b80bc0500278114060020008803ac015c09e03e01c008003e01900a003b8a10007e03e41e20e407083501980c10420107c41d40e405b82c01520a4bf455507c02b00f002cba455507002400c0010ba455507c02700f001c8003f41c20de068027c13bda8d605550e28397579740aaa0e003076a2e815541c0060ff07883b81c20d406803141600a90425e010007f03c819406e029,0x18fd187017fd17b4172916b91656160c158c154014b313ff13a9133912ca123011d91173111c10dd1086103d0ffe0fc10f910f040e6a0ddd0d5d0d1e0cba0c7e0c340bce0b8f0b600b170acd0a4209d3096d094b090e08c4087a082307b2073606b805f7056a04d0043603ba032202cc0280023401e801910152011300d400570000) else (0x1c08dda65d0e285801c00800278080033dacd5e65d0e285f81fc0fc070032418008003201780a804101f00e3b51abcaa812c09404781c0066027811407c03c01c00c005a029010007c03200e0037402aa04b81c80e0032018009e03e01800bc05a004fd07c83c419a09dd5e14107883901c00d4067833411808003f81f40c805e02a013c09204501f00835785f81c80e004001fc0fa064030015009e03ecba1c507c83c41a80d0067833019008403f4001e20d4068033c18a0b00548213b81c80c105d82c015e08e0427f03e01e20ee07403801a80d006783141800b00426b10b003e010007d03081780a0020d5e17e07f038018208003c81b80c806002f015009e041018807f5899742c00cc06402000f206102f015009e02000ff6a35787141fc0cc06002b815809e04e01f808203e01c00731b05001800ae056027008203e01c0073b59ac0cba5fa2e887142820fc07c02b015008001e00c3a01c5cc6c5a809702b81580a804e013c07c01c0090013b51abccba6362e8071423c0fe057027813005402780f80400048003d81dc0de06002fc16c0ae04f7883901820b70578238109abc2fc0e004001fc0f2064030017809e03e01be5d0e285e01fc0c005402000f204c02080f006e030014806758197438a16004001e40c205e02781300412e02780f806002f011eaf07f01bc0c804f017d5408f017809e03e01b808003e00a00265d0e283f80be04f00fff83c41c80e106783141600ad0427141fe0f1070833c1760b7ba0555039e362aa04b815c09e037013c07c03b01800bc00c004e282f81780bb05b82a8135fe0e406782ec1600af042554094047823004f022810407603701800a404801f00cc001fc0e106a83141820a0e7c5540e284b80dc04f01f00c005e0290024780bc04f01f00bc04001f00d76b07f03e018006e02f01040780378003fc1f20e506282df2e02e816c04101fc001fe0e406a033c17c0bbbe05d82c815e09d04580eb2e02e815c04101ff2033c16e0b0057827c109fe0e406782dc1600af042702357955023c06102a013c08203e00f806400955028208402f013c08a04101b807c033abc1c005f02a013c03f0007f83901a80cf05d827f1a02d813005e01f00e006402f014808003e00ecba1c5070017c09e01fbf45d10e284b02500ac05400f0070030011cd816c03e01c00dc0460168003fc1c80d406782ec16f04043fe0f907883901a80cf05b82bf58197438a0e106782dc15e0a004e8267b583e01c20de068028013a081020c001fe0f1072035019e0c505782b4109e20c905b02bc1520a004f0274133c20cd0568274133b80cd056828013a094e7e0fe07c03841bc0d004f8274102041,0x1e691de91d0e1bff1b581b1c1a1a198018f31882181f177b1708163a159314d21452139e12ea121c11ab115510bb0ffa0f6d0f230ed70e570e0b0d9b0d440d1f0c780c210bcb0b170ac00a3309cf095c091208d3087c082607e70791073b06a1062105d5057e04e40498040b03b4035d034902e6026601f30175010500c900800000)))) else (if page < 24 then (if page < 22 then (0x38a0b7057827c0820310086b10a083c41c20de06783141600a9042020009e04501f00f0077f20f1070833c15e0ad008f3e2aaf3e2d3c001f20f106783141600a9d601c507f03801820810380104076010c6c5d10e283901c00d406002b81080810308104063ac0cba1c507883b819e0be050027f58197438a0ff070033c15e09f04081075783f81c00ce062830415e08103801079f997438a0fe06002040e004101880478198d8bf217e072038017e0af04f82000e406402a013c07c03bdda0fe07883901c00d4062830415e0840408107589974aa81c5072035410808003f81780a804f01f00dc04001fe283e01c00b8050026410b7e8ba214007883901a80d006783141800af042020408203e01e6b032e87141e20e006782bc13e099040810758197438a0f8070033c15e09f04081071b17e41c80cf05802bc10804101f80ef8185f81c808003f81f40de06402f013c07d74825c0e00570240108064030013c07c03b01800bc020004e7c1c5097013c07c03b01800bc01dbb41f80f807002040830007883041780af04f82678a83f81f80e004081bc0c804f02080be000fe07e83e41e20e406a03141820b805b02a4109c5078830013208102080c4023ac0cba1c508003fc1e20cf0578104062011cb857e2aa871427413608003fc1dc0de05b010407c03c01dc001e20d4068033c18a0af0548213f813c07e027804401e004f907883841bc0d004f82679f83f81f80c00408104023ac41fa0f1076033c18a0bc04f8264102041d625d22aa8260031ac41fc0fc07c030010004f022810407c03c01deb10a083f81f8080027811407c03c01dce826c0ff077033c1740b605802bc13e04101f00f0076037d5e0fe06002fc0c205f0278106000f1072033c19a0af054f563819744aa81c509704a02200fd078830016c0ae042010407c03b0180047b51abcba455504f007b57997438a17e072038010007f03c81900c005402780f80770007f83901bc0d405b82bf58197438a10007e83c41dc0bc05802000f206102f0130070020aaa1c407e826010207002080637687101c0081020dd02aa83f81f007e03c5d02aa8016e8155401722041da06a032416e09904a0222500f107703b01c20bc05802b415403801800a404dfa0db06282ec13a085d605d109603301580a801e00c0055dac2f00fe07c02000e806801be5d0e284001f20f406a82dc0fd97438a0ce064013b2e8330190061028813f4019c09e03e01c00c005e029012003b8a0fd07883901c20d4068033c1760b00426ed07f03e41e20ee07203801a00bb05b820408397438a0f107003541800a903c010407c030,0x1dca1d731ca51c4f1c371c1f1bc81b481aa11a2e19ae192e18ae17e0174616781621155314c6144613c613391278120511b9116210e2103d0fd90f4c0e8b0e1a0dc40d6e0d150c880c490baf0b2f0a700a0a09b308be087207b1075a068c062605e7059b05760551053c04e6044103f80385031f02b9027a022e01b20127008d0000) else (if page < 23 then (0x6b00e284001fa0f106a82740597e8ba255408803040a004d02080c005e0110026b02fd1744aa81c508803f41e20cf04e813c060020008803b5817e8ba25540e284401e209d0278130060020008c001fa0f1066828013a08caa811e02f011407c02000f803801a009ba0141067814409e04101f00c005e01f0088013f41a80cf064827c13a0990426b00e284401fa0d504f827409e030010004401dac0cba5d00e285041fa0e004e81e409e03e01c00c005e020008eb032e974038a11007e827c13a08c027813006002f01000478a140040013c08203e01c00c3811ac0cba1c50b002000f20610278082fd1744aa81c409404601e204101800bc03e0190057101e80e505e02a41297e8ba21c40a0839414a02f008f6a2e9071025c12c09402700e004101800bc023ab8ba057e0e205041e20ce057010406002f008f6a31b071023c11c08c04401c20ae02080c005c011ed45d00e204b8258110066014008203001780b402374038812e09601b008203001780b40230403bac41fe0fc07603a019e081020c001fe0fd07283141775541f80e004f020408201eed60ff072035019e0be04081063c05702780f806e02000f80472e98d8ba25540e284b81e20ee06a034019e0ae04202040a203e01b80c005e00eba0555060027809e04101f00f00700300114001fe0f907703901bc0be05dff83f41e20e4067831417c0bbdd86c32e8155023c0e406a030409e04101f007c01d744aa81c509b04b82500c1037010407c03801b80c005e00efd07c839019e0bb05b82bc10803afe07c83001760b70520250023ac0cba1c50bc01f40f206102f013c05a02901073f358197438a0fe078838419c0c104f8204083744aa81c507f03c41ca0c002080c005fac0bf21c508003f41c80e1068033c15e09902080fc03fac038a16007f03f01c008003f013c082010cba1c507f03c41c80e006782ec15e081020f6a2fd1744aa812e08003c41dc0d40680314108072037019009e03e01800bc01c004e284001fa0e106d82f81780bb04d7883b817c0bb05782b4075fc0fc0700300102041008e5d0e283f81e20d006082bc102041ed465d2fc871425c0fe06082ec15c04f02080f80600110074001fa0f907883a01c80cf0628264109ac0cba1c507883b81c20cf05f027c133cfc1fc0f107703901a00c005d82dc0fc078008eb10e285042000f1072034019e0c10548200082030f107203841a80d106282132f17e41c80cf058027c10803a01765d0e28214098048ba409e017808802401100780135807141aa04c0246b00e28214098048d601c5042814409e011c6c5d107883b41d20e405701040638d81e20ed074839015c04101880478a0fe07e03c41a008102080c4023da838a12e048013c07c03b01800bc021ac0ba05550e283f81e20e1060827c102041ba455506002e810004f02080f807803b01c007c034010,0x208b20251f8b1eca1e231dcc1d4c1cb21c4f1bb51ae71a2619c21942189b185117eb175116b71610156914e914d5146f142513cc1366130212001173110f10ac10050f440ed40e710dd70d3d0cbd0c090b7c0aef09e0096f091908c30850078f0711069105f7055004fa0487044803e203a30364031802a5023201c1014100b40000) else (0xbf0110072038418a0bb054027410805002080c002200ee283901bc0d4068033c17c0bb05b82bc13a08401d00daaa050419e0ba05b013c08a04101f00ec06e03000f8046e803841a80cf042010407e03baa814105d02d80a004f022810407c03b01b80c00237e4aa81c50a082d80a004f02080ec060011d6065d0e285800fa061027810403e019cbc63507703141820af05680eb58197438a0fe07c83c41c80e0067030416c0b005782b01520900426b108083e01e20e506002000c205e028010407dabcaa8141072038010808003f81900c005e02a013c08203e00f8038009da8cba1c50bf02000fe06402f013c08203e01b807f2f17e4aa811e07f82fc15e05e010007c01c004c680f107282bc082039ed6636078839018a0c10578104072030bf21c508003c41c80e006082bc13e04101fdf90e283b81c80d406082c015e09f02080ff2e03c419e0c505782a408a04101fdfa07882c415e02c01465c2aa04b02500ee07203041600af04f821007003001680a4022004bf01c5088038018205002080c005201100765d0a083c41c00c10400138098041f9078833c18a0b00548047f41e20b00568290119b0cc685540e285041e20e006782bc15204f02080ec06002d00f8047c419e0c505d82bc15209f022eae2aa071422004f01800b4040011ed46af2e805041c00ba05b013c08a04101d80dc060011e0465d0b003c41c008003c8107880f10400107b5071025812808f04601c20ac05401c00820300170042aa04b025011007882f815e03c01d80e006e03001680a4040011ed46362e8871025c12c09404601e209e04c00e006002000f004758174438812c09404781e20e106a83381920ac054027808202e008e342e8071025812808c03c415009802080b8023e20ae0400107c41c20d5067831413e09dd621c507883841a80cf060827410004101f00c3fc1e20e1067831415c09f02080fffc1fa0f9070836413bac4cbc5f92aa04b82000ff07703901bc06e03200f806002f00700135885042000e1068033c13e09d03e81e4083da8d5e5d008f015009e04501f008003e00e0068027b51ac0cba5d00e284401e20d4068033c13e08c044013c09a04101800475807141e20e106782b813e09d02080fff41e20e106f034013e09dff07883901c20d4067831414009d0426b10b003e010007f03081780a004d0106b10e285801f20c104001840bc050027810402197438a16007002000c205502780832e83c41a20cf0260123e41e20d5062830015c09d02080fc023c507f83f41e20ee06f02b808203f8003c41dc0d006483141800ae04c8240112030ed616007c831418208003081780a004d0107141e20d506002f81760b7055827c13a041d606340e285041e20e406a033018009f04c821009804101f00c005e011f907883b81a80d0066031415a084008e5d0e284b823c0e004f027009e04101f00c005e01100680272e974038a11e070027809e03e011008001c00d004f003781a80cd06402a413e09d04c8238110084cba1c508f038009e03e017808003e01ae0465d0e285801c008002780800331002680c005e029010006402200e,0x237822c42212215e20f820511fc41f441ede1e031d691c811bda1b401af41a7419e7195a18e7189b17c0173316c0166a1621154614e3147013bc13561326127211a410d60ffb0f610f320edc0e420dd20d890cae0c210b7a0a920a1209bc093f08bf082507b2076606e9067805e0055304c803e0036302a201fb016400e400710000))) else (if page < 26 then (if page < 25 then (0x3f41e20ee0708334153ac01e20c104f8104063f20f10678324132087c6c0ae04f027008203fff07e83c419e0b704fe3507f039417404101ff1419c0a804f8240063f80cc06402b008203dd5e5d00e203c4082011cc06402e813804101ef141fa0f9078838419bfa0f907883b81a00b0c6c0ae05401040620119600ec05a029008802e800c002080f8060025c6c0ba057027808203ffd07c83bc1c80c9060c001f20f407883601530007c83d01e20c904cff02b813c04101f8043f419a0c1056827408340060020008203e0187e83e41aa0c5060e5d0e2833809c04ced45d10e201040638d03881400208083b587101e2090020df905d02b808203ff9070830013e09dba05b027808203ffd07c83c41d20bbbf40ac05401040630007c83d81aa099ba056010407a010fc05d010407a010c681c402080c70415c041018df80540104063c40a00104061c58d6065d0e2eb10e202040837e0158041018e34057010406397c38a081020e282b01500a5cbe1c5020c001fe0fa077035019e0b7e066af0bf04b01c80e004001fc0c8054027810407c03801b80c005a024f10400104023ac4bf4110066032015809c027810406001100265d2aa071422008502780c0052020008dd12aa071428210007f83c41c80d406782d815e0a80278104076030008fe83c41c80e106802bc1537e4aa81c50a0833c1740b6027810407c03000f8047b51ac0bf45d10e284782200e104f027409e03e01800a4040011d6065d0e283c41c80e106002e815e0a904e80478a0e406f03501a00cf05d82dc15e09d04276a35785f810007f032015009e03e01ddfa07c83c41c20cf0578104062011c505b82c015e0a9042eb032e87141e20e4070833c1760b005782a413a084d6065d2fc87141fc0fc07c03901c20c005f82bc15a09f04e821008203b018eb032e87141e20e4070833c1740b005782a413e09d0427f83c41c80e106783141760af,0x15de15951549150014b4146b141f13d5138c134012f712ad1264121811ce1184113810ef10a5105b10120fc90f7f0f430f040ec50e860e470e080dcc0d900d540d150cd80c9c0c600c2e0bff0bcd0b9d0b6b0b390b070ad50aa30a740a4f09f8091008e1084707c706df068905e20514047a03ef036f02fc02b3020c011700630000) else (0x38a13a03f816c07803b01b807ff41f20f10720340102041018f2037c1a80c50608274132084e283501820bb05b828013a099ff07e83e41dc0eb06b835019ffe0fd07c83b81bc0d706282a7b583fc1fa0fa07c83b81bc0adfe07d03c81d80bc05802080effc1e20e4070835016e0aff1072030416e0af05482135819741e20cf05f02bc15b7c04001f40f206b02680eee803c41c20c104f8274031c407f83c41c20cf0520276e807102820e102080bc023820bb057827813004101cfc83c41dc0e407083341610007f83b81c80d405b827efc830415e09f04c0104073ac0cba100070833c13e099bf20af055829c08203f00fff83f41f20f106d0314133ac0cba0f106082bc15209ffd07c83c41aa0b802080c7f41e20e10678104062011d6065d0e283c415e04e020c001fe0f107203781760b7e284001fe0ee06f02ec16ff00b704e01e008203e008ff839016e0b00578238109c506f03041780bb04f82771a87141fc0ba042810407fdc0e406082bc15209f0424001fa0e106f033c19a099fd078833c19a09d046022ff41f20f105c82a0082031f907883b81c80cd06082a7f41f20f107483501600adee05d82dc1600af0470213f41f20ef072033418a0c1fd07883b81920c506082b7b81c80bb05802bc13e084fd07883841bc0c90628283c41c20de06a032418209d88014005e02d01000440170007f03e41aa0c505b02a78a10007e83c41c20ce066d0010004101f00f00600199701b808202f013007c0230007f83f41f20e10678326fc07f03c81b80c203700fc400a004902080a402200ec505e02e814009e04e821680079030810407c03c018500180079030810407c03c8003e41d00d705f02dc06d40060010407c03c01b80c22004f024810405201100750018008002080f006e01fa0030008203e01e00e006140060020008203e01e00e28008002080f807803801870830415e09f04e8213880ff07883841a80af,0x160615a2153f14dc1478141513b2134c12ea1294123e11e5118e113510de1085102f0fd90f820f290ed00e770e210dc80d720d1c0cc30c6c0c150bbf0b690b120ab90a630a0c09b60960090a08b4085e080807b2075c070606b00659060205ab055404fd04a6044f03f803a2034b02f4029d024601ef0198014100ea0093004a0000)) else (if page < 27 then (0x357155038a0c0027810407c03c018006402355022206e02f010407c02f010007c0220048003f41e20e406a033018a0c105782a4109fc0fd07c83c41dc0e8070835019e0900424001f20f606f03681a80b705702a0132036aa8141037017807c030017808003e004fd07c83c41c80d406783141760af04273f32e87141fc0f1068033c160081020c001fe0e407083501a00cf05d02bc13fbb4d600ff07002e815e09f040810407f0007203841a80cf0628274132084027d54088014008a04101780a4040019008e5c05d02b815807a03601040780320124001e20e4070835018a0c105782b4109970bf012e05d02b00dc03e017804401dcfc1fc0ee072034019a0b004081c00838d00dc04d01d80c005e02d013009001d80058027812408203e018006402200eb6040010407803701900c004c01f00ce0010407c03c01c00c005e02a013003a000f1072035019e0c505682a4109ac0cba1c507c83c41c20de06a0283fc1fa0f907883b81bc0c505f0117f41f20f1070033818a0c105782425c12c03580f807802f01680a401dac42fc08003f81f40c805402780fbf41f20f1072035018a0c10578213f41e20ee072035018a0c105682132e871426c05a01f00e006e02300fff83b81bc0d0065031817e09f0426b032e87141c20cf04f8274132084d805002680f005a029010004401dc506782f81600af05302100fc070d5c10007c83c41c20d40660304083fc0fd07c83c41c20c904801e00c10007f83c41a80cf06282c015a084fd07c83c41c80d40688314182084f907883901c20de06a0314140084cb81c408003c41a00c005702b0151d00dda5540e204b825802f0168046000fd078835019e0c906282c0109e20e4070835018a0c105782a41097481c20c105f02e01600a100f0073401600a0030014808003201100760010407c03c01c00c005e02300760020009e04101f00f007001f009e0013c08203e01e00e006001f009c001840bc04d022810407c02d014db817808203c01b80bc05401f008ff03d01b80bc04101f00f0070030f107203401820af0508238083c507883b81ca0e006702c0121ac0cba1c507883841bc0c104eeb10a083f01c007f03c81040790007e83c41dc0e406802c0153fa0f907883b81d00e406802de000f9070835019e0c504e82677815a09f04e826813208e0424001fe0f907703901a80af04fc001e20e1067831413a099027ed033c18a0bc05d827c13a099ba01c506f03041780bb04e807b5819741fa0d4066027c13a0999b02d807c03701900a4032007,0x1cde1c511bc41b391aaf1a2419a4192718a7182917a9172b16ab162b15ad152d14ad142d13b0133312b6124511d2116210f21081100e0f9e0f2e0ebb0e4b0dd80d690cf80c850c150ba40b340ac40a5109de096d08fd088a081b07ab073b06cb065b05eb057c051904b5044f03e90385032202be025b01f70193013000ca00640000) else (0x1ac0c6c5fa2e907141e20e406002c413e090040010407c030f1070030010004101865e2fd17441dc0c505f02c015e04101eeb12aa05041fc0f1072038019e0b0042020009e04101f00f007601fd626362fc95502fc11e077039019e0c505d82c015e084040015009e04501f008003fda8d601c50a0838010004f02080f803e010d625d20e2858013e08504001840a804f02080435898d82820f1072033c16009f04202000a804f02080f8079da8d605d20bf05801fc0f1070037819e08e040013c08203e01de5d0e2850407803801800b4052024002d5409604a023c05e027811407c03c01c00c005a029012008003e004d5e10107f03e01e20ce066032018207803201840bc054027811407c02000776a35797e0aa812e07883b01820a4032013c07c0300178013ab1c0cbf45d12aa04b81e20b1032013c08203e01800bc009c0cc6c5d109702b8158072032013c07c037018004801c004c6c5f908f03901820bc05d82a40bc03e01b008003e00efd07703901bc0d4068033c1760b704f8210074036cba1c50bf03f01f00d4066032010007f037013c07d8d8bf212e06a03041760b703700f806c030017803b1a04d825c12805b02b815006e02280f8070030014dd02aa071023c11c08c04401c209d01f00e0060011e046af2aa04780a804f01f008003e0190070013ec1f20f607883841bc0d406802dc15c09901b740357155038a14e07003380dc06002f014001dd58e066af0bf03800fe07d032015009e04101ddf8078839018a0bc05782b415208501600a3b51abcba014101e00ec06e03001680a4023da8d5e12c09401bc0c803c01c00c005a0298003fc1f20f107683a01c80de06602dc159d58e06554097019009e03e01d80c005e004,0x13d5131412cb124b117010610fd40f3a0e790dab0d2b0c500b5b0a9a09d90918086407c00719067205cb0524048a03f3035902bf023201a50118008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1758 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10839 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000040000000000000040000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000002001000000001000200008001000100000000000000024001000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10840 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10840 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10840 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10840 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10840 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10840 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10840 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10840 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10840 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10840 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10840 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10840 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10840 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10840 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10840 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10840 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10840 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10840 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10840 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10840 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10840 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10840 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10840 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10840 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10840 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10840 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10840 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 30, refAt (1728+i.val)<10840 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1758) : refAt i<10840 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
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
    · by_cases he7_10 : i<640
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
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_24 : i<1536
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
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10840, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1758) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10840, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1758
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x323830280c8e15320323860f80c8e0dd2032381f780c8e07e6032381fb80c8e178a0323813480c8e04ce0323850880c8e048a032380bc80c8e02ee032382a980c8e13b60323847980c8e13b20323820480c8e0b3e032383c78168a04230c1f0108c2a64042303f50108c0fc404230b550108c190c042301530108c190404230bb90108c1d9c042300f50108c039c042300830108c11cc042305af0108c2274042306e90108c0fbc042303f30108c0fdc042301e30108c2f14042302690108c099c04230a110108c28f404230db30108c32cc04230a490108c0914042303230108c0c9c0423043f0108c2884042309bf0108c18fc0423021106874054e03560153854c8054e183e015383748054e07de015381f98054e178a015386128054e04d2015381338054e1772015380e28054e0bc6015385d28054e187601528196c021c065b00850196c020c065b03f10196c307c065b0a990196c2274065b0b550196c190c065b06e90196c0fbc065b03f30196c0fdc065b0bc50196c3094065b02690196c099c065b0bb90196c2844065b01370196c04d4065b04390196c10ec065b07510196c0c5c065b031f0196c36a4065b01530196c1904065b0da70196c1a14065b0a490196c0914065b03290196c0c9c065b0c010196c33bc065b081f02204054e0356015380e28054e0bc60153808e8054e176e015385d28054e086e015385d182ad201b30bc5006cc105401b30db9006cc06ac01b30a99006cc2d5401b30c1f006cc205401b303f5006cc0fc401b30643006cc1ba401b303ef006cc0fcc01b303f7006cc309401b30bb9006cc1a8401b30687006cc215c01b300d900a9c08f402a7013100a9c190402a7006500a9c01a402a7043700a9c2ff409190131808e8241a01b30a99006cc307c01b306e9006cc0fbc01b303f3006cc0fdc01b30bc5006cc1a1c01b30695006cc1aa401b306a1006cc36e401b303fb006cc0ffc01b305f7006cc0fb401b30af7006cc210401b30815006cc0fd401b303f1006cc2ee401b30415006cc078c01b30c25006cc104c01b30269006cc315401b300f5006cc36ec01b30475006cc190401b30301006cc0364026303210098c36dc02630c3b0098c101c026301530098c28f40263043f0098c245402630be901f540366178a00d9813480366082a00d986dc80366153200d9860f803660dd200d981f78036607e600d981fb803660d4200d98343803661b7600d9818080366102a00d981fa8036607e200d9823a803660c8200d9862a8036601ea00d9804680366010e00d9804280366010600d9803f80366177200d983b3803660d4600d9834a803660d5200d980d58036616aa00d983218036603c600d9861280366082600d9813380366026200d9821b80366014e00d984c180366198a00d9852380366041200d9821c80366087e00d984e3803660ea200d9850b803661ad600d98691803660da600d9831f803660fda0a3a8053c2a64014f06e90053c0fbc014f03f30053c0fdc014f03fb0053c0ffc014f0a110053c2454014f06bf0053c0074014f04090053c101c014f05ab0053c24b4014f03e90053c204c014f00ed0053c029c01b300d90196c1d0c065b05090196c167c065b032d022840c06041a0301846b80c061a5e03868090c04841419001d854c800760dd2001d81f78007607e6001d81fb8007607f6001d81ff800761422001d82d7800761202001d844f800760a0e001d8284800760b3e001d8011800760ad2001d800e8118a026300830098c2a6402630c1f0098c1ba4026303ef0098c0fcc026303f70098c2f14026306870098c215c02630bb90098c1a84026307670098c1a8c026306950098c06ac026303fb0098c0ffc02630b550098c0fd4026303f10098c190c026301e30098c099c02630a110098c21dc02630a3d0098c301c026303e70098c32cc026301310180c24540603022b0180c20d4060308cf0180c10fc060306bf0180c068c060300250180c0f0c0603063f0180c288406030d5b0180c1fb406030301036940f0e087203c381f780f0e07e603c381fb80f0e0d0e03c380d580f0e0d4203c3854280f0e06f203c3804280f0e04d203c381a680f0e1ad603c3809080f0e0c6e03c3810880f0e14be03c3850280f0e152a03c382ed80f0e078604548012c2a64004b06e90012c0fbc004b03f30012c0fdc004b03fb0012c0ffc004b0a110012c16bc004b09010012c227c004b0a4b0012c141c004b05090012c00940f07001f02b4411d61b76047586dc811d6178a0475820a811d615320475860f811d60dd2047581f7811d607e6047581fb811d60d0e0475842b811d60d42047580d5811d616aa0475840a811d607ea047581f8811d60c8604758612811d6082604758134811d6177204758119811d6188e047582f1811d6144e0475858b811d6023a047586a1811d6174a04758601811d6087e047585d1811d60c7e0475823a81e0e082e0783820381e0e13fe0408823ac2a6408eb06e9023ac205408eb03f5023ac10e408eb031d023ac315408eb00f5023ac03bc08eb00e7023ac021408eb03ef023ac0fcc08eb03f7023ac1a5408eb06a9023ac0fec08eb03ff023ac117408eb05f7023ac0fb408eb0af7023ac210408eb0413023ac1fdc08eb0c0d023ac0a4408eb03eb023ac294c08eb0783023ac33a408e90dbb862a836ee010e0dbb8042836ee01060dbb803f836ee178a0dbb854c836ee183e0dbb8374836ee07de0dbb81f9836ee07ee0dbb8351836ee0d0e0dbb834a836ee0d420dbb86dc836ee07f60dbb81ff836ee16aa0dbb840a836ee07ea0dbb81f8836ee0c860dbb820a836ee184a0dbb8209836ee04d20dbb8133836ee0bee0dbb85dc836ee14220dbb809b836ee026a0dbb821c836ee08760dbb83a8836ee062e0dbb818f836ee142e0dbb8369836ee1b760dbd8320836f61a460dbd83f6836f61b4e0dbd848a836f604120dbd8600836f619de0dbd86b5836f6086e0dbd821f836f61476042c86ddc2f141b77081506ddc0fd41b7703f106ddc2a641b75) (ReplayFast.packedGroup 3 0x32385aa80c8e183e0323840a80c8e07ea032381f880c8e0c860323837480c8e07de032381f980c8e184a0323820980c8e04ce032385dc80c8e188e032382f180c8e174a0323820b80c8e086e0323820380c8e1876032385d680c8e04120ab480a9c03d402a7008500a9c020c02a7007f00a9c0fd402a703f100a9c307c02a70a9900a9c227402a70b5500a9c190c02a706e900a9c0fbc02a703f300a9c2f1402a70c2500a9c09a402a7026700a9c2ee402a7076700a9c0cb402a701530191c1904064702110191c10dc0647031d0191c0c8c0787085701e1c0c0407870afd01e1c2ad40787043901e1c331407870a4701e1c08240787043f01e1c1d4407870d6b01e1c28ec0c7d0323823980c8e0b5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1530196c085c065b03470196c0d14065b034f0196c1594065b04990196c2564065b09550196c215c065b03230196c1904065b089f0196c1a14065b05070196c1424065b02250196c088c065b05670196c0d6c065b03790196c13c4065b04370196c18fc065b059f0196c186c0b450323823980c8e0b5e032385e280c8e082a032380d580c8e1532) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x89d00a9c36e402a70b5500a9c190c02a706e900a9c0fbc02a703f300a9c0fdc02a7041500a9c309402a7041300a9c09a402a7026700a9c284402a70c5500a9c020c02a7) (ReplayFast.packedGroup 0 0xa9c2f1402a7081500a9c0fd402a703f100a9c307c02a70a9900a9c036402a7))))))
def a0 : List (Nat × Nat) := [(14,0x1da823c05e02a013c08203e01d807c020004), (18,0x1da823c05e02a013c08203e01b807c020004), (83,0x2fc13a08f03f81f80cf05d02000c8054027810407c03c01d807c020004), (108,0x1ac01e20e40600200082030), (144,0x6b032e87141c20cf05b82bc13a099), (152,0x358197438a0e106782f813e09d), (169,0x3c41c80c0040010407c030), (264,0xd626360a083c41c80e106782ec160084040013c08203e), (384,0xfd07883901c20d40678314160084), (401,0xd6214107883841bc0c004f820008203e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd90104c08d4041303f70104c2054041304150104c104c04130bb90104c284404130aff0104c10fc041303150104c321c041300d10104c2e741b5900e585e280396082a00e585dc803960ece00e58239803960b5e00e5840a8039607ea00e581f880396183e00e5854c80396113a00e5806c80396046a00e583748039607de00e581f98039607ee00e581fd8039607fe00e580f180396082600e581348039604ce00e585088039610ee00e5851e80396112a00e581f380396196600e5838680396156200e58204803960c8200e5811580396106a00e5821f8039615c600e5823880396041200e5864380396061200e5818880396064200e58203803961ae600e5839a80396082e00e581298039601c200e585478039601ca004e8104c020c041300f506d94037601b200dd811a80376153200dd860f803760dd200dd81f78037607e600dd81fb80376178a00dd840a8037607ea00dd81f880376082a00dd861280376082600dd85dc80376142200dd8350803760d4600dd8104803760c8200dd850c80376078600dd821b80376063a00dd806e81106144a0441821f81106062a04418645811061a4a04418041811060116044181f4811060fda04418580811060da6044180138351a07d3089f03f740376178a00dd861280376153200dd860f803760dd200dd81f78037607e600dd81e180376086e00dd818e80376102a00dd81fa8037607e200dd8104803760c8200dd85dc80376082a00dd81fb8037601b200dd83508037602a600dd8134803760d0e00dd8238803760d4600dd834a803760d5200dd811a8037603c600dd82098037609ce00dd81f48037601ba044186438110606360441818b81106082e044182d2810e201bb0409006ec2f1401bb0c25006ec2a6401bb0c1f006ec1ba401bb03ef006ec0fcc01bb0437006ec0c7401bb03f7006ec286401bb0269006ec11c401bb0083006ec023401bb00d1006ec03d401bb05ab006ec029c01bb092d006ec214401bb0887006ec105c01bb0bc7006ec116c01bb045f006ec03740a1503e9818e80fa6178a03e9854c80fa6183e03e9837480fa607de03e981f980fa607ee03e9820980fa6143203e9835180fa60d2a03e9835480fa607f603e981ff80fa608ba03e9840a80fa607ea03e985dc80fa6082a03e980f180fa60b5e03e986d880fa6003a03e9821a80fa6190e03e9864980fa601e603e9818b80fa6181a03e9821c80fa60b4a029081e1c307c07870a9901e1c2f140787081501e1c0fd4078703f101e1c08240787064101e1c1ba4078703ef01e1c0fcc078703f701e1c1a840787041501e1c09a40787068701e1c11c407870bb901e1c1d9c078700d901e1c08d4078701e301e1c104c07870a3d01e1c0f9c07870cb301e1c08ac0787083501e1c10fc078703c301f4c321c07d3030901f4c0c4407d3032101f4c0fa4088304090220c101c08830d730220c1cd4088304170220c094c088300e10220c1844088300e5002740fa6178a03e9854c80fa6183e03e9837480fa607de03e981f980fa607ee03e9850c80fa60d4603e9834380fa60d2a03e9835480fa60d4203e981fd80fa607fe03e9822e80fa604d203e985dc80fa6142203e982d780fa6004a03e9821a80fa6019203e9807980fa616ce03e985f480fa6166203e986b980a4207870a9901e1c307c078706e901e1c0fbc07870bc501e1c205407870bb901e1c1054078703f301e1c0fdc078706a101e1c1d9c078701e301e1c03640787023501e1c32cc0787043f01e1c28f40787041301e1c0fd4078703f101e1c08240787064101e1c28640787026901e1c1a1c0787047101e1c1aa4078700d101e1c039c078700f501e1c36c40787040901e1c16ac0787085101e1c0fa407870a6b01e1c105c078703c30220c094c08830311030840fa6177203e985e280fa6153203e9860f80fa60dd203e981f780fa607e603e981fb80fa60d4203e9806c80fa6046a03e9820a80fa6147a03e9820980fa6102a03e981fa80fa607e203e9810480fa60c8203e986d880fa6081203e9807a80fa603c603e983b380fa607ce03e9841a80fa6143203e9813480fa60d0e03e9823880fa60d2a03e9835480fa6080203e981fd80fa607fe03e9813380fa6142203e9822b80fa618d203e9853e80fa6080e03e9835880fa6083603e980cb829d20787040901e1c2a6407870c1f01e1c1ba4078703ef01e1c0fcc078703f701e1c2f140787041301e1c28cc0787041701e1c116c178d020985dc80826178a0209820a80826102a020981fa8082615320209860f808260dd2020981f78082607e6020981fb8082601b2020983508082602a602098134808260d0e02098238808260ece0209834a808260d520209811a8082607f6020981ff8082608ba020981f88082603c602098612808260826020981198082614220209865680826108e0209857f80826162e0209821f80826063a0209818a80826190e0209804580826011a020980688082601ea02098559808261b5602098204808260b56020982f98082615ce0209821a8082616ce0209834b80826082e020983eb8082618d2040680a9c1d9c02a70ceb00a9c219c188100d9854c8036616aa00d9860f80366178a00d9840a8036607ea00d981f8803660c8600d983748036607de00d981f98036607ee00d985dc80366082a00d980f18036604d200d98508803661b7200d980d58036601b2015381d98054e0762015383888054e11da015383258054e08e6015384f68054e18ea015382d78054e0bc6015382048054e00d60640806cc2f1401b30415006cc36e401b301ab006cc2a6401b30b55006cc307c01b30815006cc0fd401b303f1006cc190c01b306e9006cc0fbc01b303f3006cc2ee401b301e3006cc17dc01b303ed006cc309401b30269006cc036402a7047300a9c180c02a705af00a9c054c0413023d0104c0d6c041306d10104c178c04130bb70104c0cb404130cc10104c08241add035b803280d6e00d6035b821b80d6e180204088196c06ac065b011d0196c2edc1131) (ReplayFast.packedGroup 3 0x3dd0051c12ec0147015d0051c2bd4014705a50051c1c340147022f0051c10240147020b0051c06a4014701a70051c101c014708f30051c253413d5005785e28015e15320057860f8015e0dd2005781f78015e07e6005781fb8015e1432005786128015e086e0057818e8015e08e6005782d78015e07ea005781f88015e113a005782fa8015e04ce005785dc8015e1422005780418015e0116005780468015e01a2005786da8015e173a005785128015e0e120057821f8015e103e005784178015e01460057828a8015e07a2005784518015e004e005781978015a04130bc50104c309404130a990104c307c041306e90104c0fbc041303f30104c0374041305f50104c0394041304370104c0c740413))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc1f002bc1ba400af03ef002bc0fcc00af03f7002bc2f1400af0815002bc0fd400af03f1002bc2ee400af0415002bc078c00af0c25002bc104c00af0269002bc284400af0767002bc039400af0437002bc0c7400af0209002bc190400af0a19002bc015c01470c870051c322c01470c930051c0c5c014708350051c1234014704170051c10e40147) (ReplayFast.packedGroup 0 0x2bc037400af0473002bc16bc00af05f5002bc036400af0235002bc2a6400af))))
def a1 : List (Nat × Nat) := [(43,0x7883901c00c0042020008203e), (108,0xf10600200082030), (110,0x35803c41c80e0060020008203e), (169,0x1ac0cba5fa078839019e0be0578210082031), (406,0xf1077038419e0c505f027c13a084), (429,0x3b59978c6a0f1072038419e0c5057810407e01f), (500,0x55408f017809e03b01b808003e004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69b0093c1ba4024f03ef0093c0fcc024f03f70093c0fec024f03ff0093c2d54024f06430093c3094024f04130093c099c024f0a110093c1d9c024f01530093c10dc024f02090093c1904024f020b0093c0914024f01bd0093c0e4c024f01790093c05dc024f05530093c2454024f08f30093c1024024f045b0093c2b8c024f048d0093c2024024f01270106c12ec041b022f0106c27ac041b04070106c083404230c170108c120c1881020b85e28082e184a020b854c8082e183e020b83748082e07de020b81f98082e02a6020b821b8082e1772020b820a8082e03c6020b840a8082e07ea020b806c8082e046a020b802b8082e0356020b80518082e08e6020b82d78082e014e020b81348082e0d36020b82098082e04ce020b81808082e01d6020b810382ada04130bc50104c309404130a990104c307c041306e90104c0fbc041303f30104c054c041304370104c2ee4041304150104c078c041308150104c0fd4041300d90104c08d4041300570104c06ac041300a30104c11cc041305af0104c029c04130b550104c0fc4041306430104c104c041302690104c099c041301c50104c311c04130ba50104c0cb404130161055b4054e178a0153820a8054e1772015383b38054e15320153860f8054e0dd2015380f18054e102a015381fa8054e01b20153811a8054e00ae015380d58054e0146015382398054e0b5e015380538054e04d20153834d8054e16aa015381f88054e0c86015381f78054e0826015382f18054e1966015381088054e0c8201538645810fa014f03210053c0c7c014f04070053c10ec014f020d0053c077c096100a385e28028e04d200a3806c8028e046a00a385dc8028e082a00a380f18028e00ae00a380d58028e0d3600a3854c8028e16aa00a3860f8028e102a00a381fa8028e07e200a383218028e0dd200a381f78028e07e600a381fb8028e184a00a382098028e0d4200a383548028e0d2a00a383438028e0d4600a3806e8028e060200a380518029e086e00a7861d8029e02a600a783208029e040e00a782738029e024200a7831f8029e063200a786438029e010600a780468029e01ea00a68103c08d4040f01ab0103c1a6c040f09830103c291c1881015385e28054e184a0153854c8054e183e015383748054e07de015381f98054e086e015381348054e082a015385dc8054e03c60153806c8054e046a0153802b8054e07ee015383508054e0d0e015380758054e03560153834d8054e06020153840a8054e07ea0153806e8054e16aa015381f88054e0c86015380b08054e1806015386028310201470bc50051c09a4014704150051c2ee4014701e30051c0364014702350051c015c01470a990051c307c014706e90051c0fbc014703f30051c0fdc014706a10051c1a1c014700eb0051c06ac0147069b0051c0c04014707670051c1a8c014706950051c1aa4014703fb0051c0ffc01470b550051c2054014703f50051c0fc4014706430051c17dc014703ed0051c2bdc014708410051c104c014705e30051c28f401470c070051c32cc014703e70051c1904014704390051c10fc014709c70051c08ac014709150051c028c02a70c8700a9c0c8402a7040700a9c0fac02a7002500a9c03cc17d100a3854c8028e0dd200a381f78028e07e600a381fb8028e0d2a00a381fd8028e07fe00a3848a8028e0d4600a380418028e011600a380738028e01ea00a380128028e080e00a382048028e082e00a3830f8028a01d701ab0075c1a6c01d705c70075c337c0ead00a382d58028e0e8a00a3819f8028e0c2600a380758028e0fb20940802bc036400af0235002bc2a6400af0c1f002bc1ba400af03ef002bc0fcc00af03f7002bc2f1400af0815002bc0fd400af03f1002bc2ee400af0415002bc078c00af05f7002bc0fb400af0c25002bc09a400af0267002bc015c0147017d0051c1c44014707670051c180c014700a300a9c08f402a7078700a9c119c02a70cd700a9c1b4402a70aff00a9c10fc02a7006100a9c10dc02a70b2900a9c2f34188100a385e28028e04d200a3806c8028e046a00a385dc8028e082a00a380f18028e00ae00a3834d8028e048600a3854c8028e183e00a383748028e07de00a381f98028e07ee00a383888028e0bea00a382098028e101600a383038028e0aaa00a385088028e13da00a3810382fb200af00d9002bc08d400af0a99002bc307c00af06e9002bc0fbc00af03f3002bc0fdc00af0bc5002bc205400af03f5002bc0fc400af05f7002bc0fb400af0415002bc309400af0bb9002bc015c0147023d0051c0374014706030051c17d4014700e50051c028c02a7043700a9c018402a7006500a9c123402a70aff036840396047a00e581f98039615b200e5843b810da01bb06a100a94015e01b20057811a8015e15320057860f8015e0dd2005781f78015e07e6005781fb8015e178a0057840a8015e07ea005781f88015e184a005782098015e04d2005781338015e1772005785088015e01ba005782fa8015e113a0057802b80396042e00e582b280396093200e584aa80396151200e5830380396014600e5821b80396063a00e58072808260c820209844f808260412020b86438082e0472020b818b8082e106a020b839f810e2041300830104c0344041305090104c1664041305150104c0cac0b4500e5813480396153200e583748039607de00e581f98039607ee00e582b28039604ce00e5824c8039612aa00e5840a8039607ea00e581f880396082600e5857f803961b5e00e5821f8039601a200e5818a8321a01470bc50051c104c014702690051c2a6401470c1f0051c1ba4014703ef0051c0fcc014703f70051c1594014702670051c1264014709550051c181c0147034b0051c0d14014704730051c16bc014700d90051c08d401470b550051c2054014703f50051c0fc4014706430051c105401470bb90051c28440147083f0051c10ec01470c410051c0c7c01470bcd0051c3024014706570051c19040147043f0051c105c01470a650051c03441915) (ReplayFast.packedGroup 3 0xc010104c20fc041304090104c31040413045b0104c3024041305d90104c28cc087d0153802b8054e178a0153820a8054e024e015384ac8054e10ae0153854c8054e183e015383748054e1772015380f18054e102a015381fa8054e01b20153811a8054e0356015380518054e08e6015382d78054e014e015385aa8054e07e2015383218054e07de015381f98054e184a015382098054e04ce015386238054e0bc6015385d28054e15fe015381918054e086e0153855b8054e0e120c868093c028c024f04730093c16bc024f0bc50093c2054024f03f50093c0fc4024f0c1f0093c2a64024f089d0093c1814024f02690093c0364024f02350093c2ee4024f04150093c078c024f00570093c06ac024f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa990104c307c041306e90104c0fbc041303f30104c0fdc041301270104c1594041302670104c1264041309550104c2054041303f50104c0fc4041301530104c1904041306850104c22b404130bb90104c1054041301e30104c0364041302350104c015c041301ab0104c11cc041305af0104c029c041306050104c1a6c04130b550104c190c0413) (ReplayFast.packedGroup 0 0x41300a30104c2f14041304130104c09a40413))))
def a2 : List (Nat × Nat) := [(43,0xf10700300100041), (81,0xd600f1060020008203e), (83,0xed65fa2e883c41dc0e106802c008203d), (110,0x1ac0cba5fa0e283c41c80cf05f02bc082031), (114,0xcbc6362fc839019e0b0057821008203f), (117,0xf907883b81c20d40678314160084), (147,0x1e20c0042020008203e), (169,0x1e20c004f820008203e), (259,0x17e81fe0f107703841a80cf0628210082031), (260,0x1e20c005d820008203e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31b00f3c0c6403cf031700f3c025403cf03f700f3c1a1c03cf015b00f3c11c403cf09c700f3c0a6c03cf02e300f3c04a403cf070100f3c26dc0fcd0095800980256046a0095842980256135e00958132802561422009581f9802560aee009581f7802560afe0095837180256027600958094802560b020095828f802561642009583ce8025605d20095854f80256012a01e780498079e105601e782c38079e0c1e0d7c8062c26bc018b04090062c16bc018b00bf0062c004c018b02690062c099c018b08530062c1004018b03fd0062c0fe4018b03f50062c2d54018b0a110062c01f4018b00830062c16b4018b05070062c030c018b03f70062c0fec018b06870062c273c018b03ff0062c11c4018b06eb0062c1174018b08bf0062c236c018b092b0062c2e34018b04230062c20ac087500c385088030e002600c380418030e0d7200c3803e8030e121600c380448030e07e600c382bb8030e07de00c3841c8030e16e600c3836a8030e0a0200c382818030e07da00c383b482dd2017f00bf0061c0314018700c300f3c10d40d81015b81348056e10a6015b81fd8056e0d0e015b81ff8056e08e2015b822e80556150608da8053c08d4014f08530053c0184014f04130053c09a4014f04010053c0ff4014f03f90053c0fd4014f03f10053c015c014f02650053c2d54014f0a110053c029c02ab012700aac1b6c02ab063b00aac0fbc02ab03f300aac10f402ab03f700aac005402ab03fb00aac1a1c02ab03ff00aac11c402ab0a1300aac28b402ab084d00aac117402ab043f00aac296402ab031500aac323c02ab0d2700aac01f402ab06d100aac0fb402ab015300aac2b4402ab0b4f00aac2de402ab024100aac20ac02ab0b8d021d4054e0802015381fe8054e07f2015381fa8054e07e2015385aa8054e0c760153836d8054e04d2015385088054e1106015385bd8054e0dca015383b48054e01f602968093c09a4024f02670093c0994024f01c70093c2874024f015b0093c05e4024f06b50093c05dc024f0b450093c23c4024f08e1022e4029e046a00a784298029e00c200a782098029e04d200a782008029e07fa00a781fc8029e07ea00a781f88029e00ae00a784d78029e04ca00a785aa8029e142200a785938029e014e012781588049e0db60127831d8049e056a012783738049e002a012785bd8049e01f60127803e8049e0572012786448049e1886012785908049e0632063c8053c015c014f0b270053c08d4014f08530053c0184014f0b550053c029c024f00d90093c0fdc024f03f30093c0fbc024f06d90093c043c024f012700a9c323c0af1012785aa8049e07e6012781f78049e0db2012784298049e00c2012782098049e0aee0127800a8049e0eda0127802b8049e164e0127811a8049e1532012785088049e00fa012780448049e16de012784238049e01ba0127833c8049e099a012782bf8049e0ffe012786868049e137a075a806ec284401bb0235006ec015c01bb0b27006ec104c01bb0015006ec01f401bb0b55006ec0fcc01bb03ef006ec1b6401bb0b6f006ec099c01bb0853006ec26bc01bb0265006ec04ec01bb0129006ec160401bb051f006ec20ac01bb06dd006ec0b9c01bb0b8f006ec02c401bb07e10371403660eda00d9802b80366164e00d981bd8036604ce00d9813480366082600d981358036610a600d9813280366153200d981fd803660d0e00d981ff8036608e200d984238036608ba00d9846d80366188600d9838080366091200d98291803660a9e00d983f38036609ea00d983c28036618ba00d981ba80366030a00d980c080366108600d981df80366073200d984f380366034600d984228036606ae00d982b08036612ce00d980fe8051a014f037b0053c099c014f02690053c104c014f026b0053c015c014f02650053c2a64014f048f0053c0554014f00a30053c0e44014f03930053c1ad4014f09470053c120c014f04ef0053c1174014f04cd0053c079c014f07cd046d4028e10a600a382388028e108e0d9a8030c015c00c302650030c2a6400c3040b0030c20c400c30aa10030c274400c30c4b0030c274c00c30c8f0030c117400c3007d0030c021c00c300890030c0ffc00c303fb0030c0fdc00c303f30030c15dc00c303ef0030c160400c3079f0030c2d5c00c3057f0030c095c00c304790030c090c00c301a705ac4015e16aa0057854c8015e17720057860f8015e178a005783748015e04d2005786128015e082a0057840a8015e07de005780f18015e07ea005781f98015e07e2005781fb8015e0c860057806c8015e046a0057802b8018603560061834d8018601460061811e8018601ba00618239801860b5e006181ad801860c82006182f18018615fe0061821b8018600c2043e8051c2f14014702690051c0364014702350051c2ee4014704150051c078c014700570051c06ac0147069b0051c2a6401470c1f0051c1ba4014703ef0051c0fcc014703f70051c2054014703f50051c0fc401470c250051c104c014702670051c2844014700a30053c11cc014f089d0053c16bc014f00a70093c049c02a7021700a9c159402a7049900a9c256402a7095500a9c054c041306410104c1a14041302090105c10dc0417020b0106c33bc041b043f0106c322c041b008301f44082e178a020b86128082e1532020b860f8082e0dd2020b81f78082e07e6020b81048082e086e020b85dc8082e082a020b80f18082e102a020b81fa8082e01b2020b811a8082e00ae020b80d58082e0146020b82398082e0b5e020b80538082e04d2020b834d8082e0826020b81338082e0416020d860b808360bb20ab68105c2f1404170c250105c2a6404170c1f0105c1ba4041703ef0105c0fcc041702090105c10dc041702690105c049c0417034b0105c0d1c04170bb90105c1054041701e30105c2054041703f50105c0364041702350105c015c041701ab0105c028c041704730105c16bc041700a70105c104c041702670105c10e404170c410105c0c5c04170bd10105c2ad4190d) (ReplayFast.packedGroup 4 0x104c015c041302650104c214c041300610104c104c041301fd0104c2844041300130104c020c041306b90104c099c0413007d0104c242c041300890104c089c041302690104c09ac04130b550104c0fec041306a90104c1a1c041306950104c1a9c04130a190104c0ffc04130a2d0104c2134041307130104c1404041305030104c141c0413045d0104c052404130a590104c0be4041302f50104c082404170ad10105c07b4041701eb0105c2114041708430105c0924041702550105c14fc041704450105c0ccc041705b50105c1d3c041700f90203408261422020981fd8082607fe020983438082600260209834a808260e2602098353808260a060209817a80826143202098283808260a020209817c8082604ce020985ba80826121602098134808260802020981fe8082607f202098132808261106020984da808260d620209821180826047e02098415808260412020b81f78082e117e020b84c38082e01f604168104c004c041306b90104c10f40413043f0104c20e4041307210104c111c041304430104c145c0413066d0104c11ec041300d7029e407f604ce01fd8665807f6142601fd8126807f60d0e01fd81fb8030a03cf00a700f3c08d403cf085300f3c018403cf041300f3c09a403cf026700f3c100403cf03fd00f3c0fe403cf005700f3c26bc03cf026500f3c102403cf0b2700f3c16bc03cf00bf00f3c031403cf0c8900f3c323c03cf))
def a3 : List (Nat × Nat) := [(43,0x788300100041), (48,0x3880f1077038019e0c0057010407c011), (74,0x63407f03f41e20e406783141620ae04202040f005e027811408203e014007c030011), (81,0x7e83c41c80d406783141760b704f8210074036), (83,0x1ac01e20e4070033c1800bb05882b810804101f00f003c011), (95,0xe041c5070017c09e01f), (97,0x31a050419e0ae02f013c08a04101f00c003e011), (98,0x6b00e285041fc0f1072038019e0ae042020409e04101f00c003e011), (108,0x358197438a0fe07883901c00cf06002ec15c09f0420104060011), (110,0xd606340e285041fc0f1072038019e0c005882a413e08402080f805e011), (147,0x38a0ff07703901c00cf05d827c102041), (169,0x1ac0afc1c508803fc1fa0f7078838019e0bb04f020409e041018007802200e), (170,0x1bb41fc0f107703901c00d005d82dc102041), (173,0x6b032e87141fc0f1072038019e0bb05b8210102041), (243,0x1ac01fc0f1072038019e0c005d82c415c08402080f8078011), (254,0x6b00e285042000ff078839019e0bb05b82b809e04101f00c003e011), (260,0x35819742820ff07883901c00cf06002ec15c04101f00c003e011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2690056c1004015b02650056c2d54015b0a990056c0fec015b0c310056c1a1c015b06a70056c0ffc015b04710056c1174015b08db0056c1c04015b002f0056c148c015b054f0056c3444015b051f0056c2684015b07e70056c1e14015b03750056c3174015b072f0056c06c4015b01850056c0604015b03bf0056c2114015b04d50056c0d7c015b03630056c2244015b00550056c068c015b076d0056c1364015b00a70056c0a8c015b031505314029e0376060c802ac0e8c00ab03a90261400be135e002f8204800be07f6002f81ff800be0fee002f8176800be046a002f8132800be16aa002f8508800be0252002f83ab800be0392002f80e8800be0f46002f8215800be0836002f8150800be053a002f806d800be000e002f800a800be005e060a8006c08d4001b08530006c0184001b04130006c09a4001b00570006c0994001b00a70006c0c24001b030b0006c0c34001b03210006c0c7c001b000d002ac049c00ab0157002ac02b400ab03f7002ac0fcc00ab0577002ac15e400ab03ef002ac160400ab0015002ac1b6c00ab013b002ac15fc00ab0679002ac051c00ab0471002ac28b400ab084d002ac153c00ab0a59002ac094c00ab025d002ac1d2400ab005500274051e16aa014781f98051e07de0147836c8051e0af2014781348051e04ce014781328051e1422014781228051e02f20147835a8051e02ee014785bf8051e08ba0147850f8051e11c2014783638051e080e0147850d8051e187e014783828051e04ba08068056c015c015b08530056c0184015b000d0056c055c015b01270056c029c015b031f0056c0c84015b030d0056c0c2c015b03090056c08ec015b02670056c09a4015b04130056c09ac015b02350056c0994015b03fb0056c1aa4015b0c310056c1a1c015b06950056c0ffc015b04710056c28b4015b084d0056c1174015b0a590056c02b4028f0ad100a3c101c028f01ed00a3c07ac028f05af00a3c1fdc028f084300a3c100c028f02ed00a3c10cc028f042b00a3c0454028f02ad00a3c0b24028f02cd00a3c004c028f07050455404560c920b8c8056c0974015b01490056c0fec015b03ff0056c1a9c015b06950056c1a8c015b06870056c1aa4015b02350056c09a4015b02670056c1004015b03fd0056c0fe4015b02650056c2d54015b0a110056c220c015b09b50056c1ac4015b04230056c011c015b06d90056c1b6c015b00130056c2864015b00ad008ac1604022b013b008ac04cc022b055d008ac15fc022b0825008ac13cc022b0253008ac1934022b08e5008ac061c022b07cb008ac0d9c022b03a1008ac12d40dc500ad80a4802b607f200ad81fa802b604ca00ad81f9802b6087a00ad821f802b6015a01158099804560aba0115824e8045609e6011581dc8045606ca011581ac8045610860115809680456114a0115808a81282015b02350056c2844015b071b0056c03ec015b09910056c105c015b05af0056c1c14015b07df0056c35f4015b00ad02f84011e046a004781fa8011e07de0047821d8011e087a0047821f8011e0276004782ae8011e0bf60047821c8011e04a6004780278011e00aa065e8006c029c001b031f0006c0c34001b030b0006c08ec001b02350006c214c001b00610006c104c001b02690006c099c001b00570006c0994001b0b550006c2844001b0b270006c051c001b01e70006c0fdc001b03f30006c15dc001b05790006c0fbc001b05810006c0054001b06d90006c04ec001b0b7f0006c19e4001b057f0006c11c4001b054f0006c094c001b0c430006c197c001b09a30006c1a34001b0a870006c236c001b00330006c011c001b02ff0006c1174001b083b0006c2414001b090b0006c1ffc001b05190006c163c001b05eb0006c1404001b05b10006c035c001b000d02274079e00ae01e784d78079e081201e782d78079e164e01e784298079e00c201e782098079e04d201e781328079e142201e781fd8079e0d5201e783438079e0d4601e7834a8079e01b201e781ff8079e08e201e7822e8079e11b601e7821a8079e188601e782448079e164201e783d48079e0a9e01e782118079e053201e781578079e0ee601e781658079e0bca01e7852681f8a028f023500a3c09a4028f085300a3c0994028f0b5500a3c2844028f035500a3c056c028f03f700a3c0fcc028f057700a3c0fbc028f058100a3c0054028f06d900a3c04ec028f013300a3c2dfc028f057f00a3c11c4028f015500a3c12dc028f045d00a3c094c028f03ff00a3c1adc028f07cb00a3c268c028f06e300a3c15d4028f034d00a3c061c028f01cb00a3c2a5c028f084300a3c0444028f012d03bd4029e10a600a780308029e04ce00a781348029e082600a781358029e046a00a782008029e07fa00a781fc8029e00ae00a781328029e16aa00a780538051e044e014780f38051e03fa014786448051e191e0147818d8051e0632014780ab8051e138e014782c48051e087e014782bc8051e0276014780948051e07de014781fb8051e0b020147836c8051e0dc6014781fd8051e0d52014783438051e0d460147850c8051e06f2014781ff8051e08e2014785168051e109a0147822e8051e08f2014780a48051e14b2014781048051e15a2014780f68051e03d6014784228051e1086014780888051e078a014780eb8051e028e020b81ac82682041305790104c0fdc041303fb0104c0ffc041300130104c09a404130a110104c220c041309b50104c105c041302e10104c22fc041307050104c35f41055015781348055e04ce015781328055e02ae02098509808261686020981c980826071e020980bc808260d6a020980bb808260dee020984708117203fb085300fec018403fb041300fec004c03fb022700fec099c03fb005700fec099403fb0a1100fec01f403fb008900fec242c03fb01fd0104c0824041703f70105c0fcc041705770105c15e4041700c30105c0fbc041708390105c2dcc041703150105c0294041705010105c140c04170b470105c327c041705050105c0bec0bf1) (ReplayFast.packedGroup 3 0x13b00c0c15fc0303031700c0c322403030d2700c0c01f4030306d500c0c1854030303ed00c0c0604030f08db00c3c24ac1719018181338060608ba0181841d806060d120181835b806060b62018182f5806060ed205c2806ec214c01bb0061006ec09a401bb0057006ec099401bb000d006ec2c9c01bb0b55006ec02b401bb03f7006ec0fcc01bb03ef006ec1b6401bb00db006ec11c401bb057b006ec0c7401bb0577006ec08d401bb0a99006ec133401bb09a5006ec0374030301dd00c0c32240303038700c0c0c6403030b7103714036e070a00db81c58036e072200db81c98036e11ee00db8394814aa015b00570056c2c9c015b09af0056c1024015b02350056c214c015b00610056c104c015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x958593802560b5e009580568025607ee009582bd8025607e6009582bb80256063a009581f7802560db20095806d8025608e2009580c080256099a0095806e80256045a0095836d80256018a0095805f8025619120095818d802560632009480c0c2d54030303ef00c0c1b640303041300c0c00540303023500c0c09a40303005700c0c28440303) (ReplayFast.packedGroup 1 0x256001a0095811a8025610a600958030802560826009581348025604ce0095802b80256135e009581328025616aa0095854c802560812))))
def a4 : List (Nat × Nat) := [(6,0x6b007883901c00cf06002ec1620ae042010407c011), (23,0x38b9a20cba0fe07e83e41e80f1074835018a0b10570210102050027810407c011), (35,0x31b17441fe0fd07883b81a00b605882b80ec03e01c00c8058024), (42,0x2000fd07a036c1960bc), (74,0x6b007f03c41c80e006783001620ae042010407c011), (83,0x1fa0db06602f01580a004e8250120084), (109,0x4001fc0fd06a831417409d), (138,0xff07c83c41dc0eb06a034019e0c505d82b4108011), (163,0x6b031a07141e20e006a82d810207c027810407c03801900c005e02c014809803e00e), (171,0x38a0ff07883901c00cf05d82dc102041), (254,0x35805041fe0f1072038019e0c005d82b808203e01e00c003e011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f5002dc099400b7005b00c5c04ec0317054f00c5c2e34031709c700c5c094c031701d100c5c21940317018b00c7c3224031f041b00c7c3514031f007d00c7c0214031f018f0104c0fbc041304390104c10f404130661021f4063e0eda018f85aa8063e1422018f836c8063e03ce018f84b28063e0b72018f868681b8a00b70227002dc104c00b706a7002dc1a8c00b70235002dc100400b703fd002dc0fe400b703f5002dc015c00b70265002dc2d5400b70a99002dc284400b704cd002dc269400b70257002dc063c00b703ef002dc10ec00b703f3002dc10f400b7043f002dc10dc00b70015002dc0c5400b70c8f002dc0c1400b70039002dc349c00b7007d002dc022400b7008d002dc016400b7005b0104c119404130ca70104c0cc40b79018f82098063e0802018f81fe8063e07f2018f85aa8063e1422018f836c8063e031e0209863180826191e020982c480826087e020982bc80826002a020982c080826086e020980d88082600720209802081442031f0b5500c7c1b64031f03fb00c7c0ffc031f06a700c7c099c031f040100c7c0ff4031f03f900c7c2844031f007d00c7c079c031f01b100c7c1604031f03f300c7c063c086d01e785088079e0cd201e7800a8079e130e01e7807c818d2036306a700d8c0fec0363050300d8c086c0363082b00d8c17b40363042300d8c08fc036305b900d8c2e1c0dc5018f81338063e087e018f85fa8063e1792018f84c38063e01f204068027c0254009f08530027c0184009f02350027c0034009f00ad0027c2134009f02690027c11c4009f00570027c0994009f0b550027c2a64009f004f00c7c0fdc031f03f300c7c0fbc031f06d900c7c061c031f072700c7c3374031f01f700c7c07e4031f084300c7c2114031f00c500c7c1334031f052300c7c0604031f01cb01c34061e0826018781fb8061e0aee0187800a8061e07e6018781f78061e0af60187818e8061e046a018781338061e00ae018781328061e0af20187818a8061e191e018786938061e0112018780458061e011a0187836a8061e07da018785628061e17ee018780508061e10520187809d8358a009f00950027c015c009f02650027c214c009f00610027c08d4009f000d0027c02b4009f07b90027c2134009f02690027c11c4009f04130027c1004009f03fd0027c2d54009f0a990027c2844009f06a70027c013c030f030b00c3c0c34030f031d00c3c1fec030f043700c3c04ec030f055d00c3c0fcc030f057700c3c094c030f03ef00c3c15fc030f001500c3c1f2c030f06d900c3c268c030f06e300c3c106c030f034d00c3c2e54030f0b7100c3c072c030f04e900c3c210c030f072700c3c07fc152d004f804a8013e00ae004f81328013e10a6004f80308013e046a004f80068013e015a004f83dc8013e109a004f81348013e08e2004f82098013e0802004f81fe8013e07f2004f81fa8013e07e2004f85aa8013e1532004f85088013e009e018782748061e0e4e018780fb8061e03f2018783d08061e1086018784228061e018a018782668061e0a46018780e58061e0d620187820d8061e03020187836c8061e198e0187831d8061e08720187818d8061e00260187830a8061e00fa0c8880c0c0e14030307a300c0c1fc40303018f00c0c040403030cbb00c0c0d9c03030453027540316108600c5842980316025200c5842a811a2009f08530027c0184009f04130027c1a9c009f03fb0027c09a4009f02350027c0034009f00950027c02b4009f04710027c1004009f03fd0027c0fe4009f03f50027c2844009f0c770027c0314009f03ef0027c0fcc009f043d0027c10fc009f04370027c0054009f03150027c323c009f03050027c01f4009f00850027c0224009f008b0027c0234009f05010027c1c0c009f00dd0027c04ec009f055d0027c17ec009f04390027c094c009f0d590027c013c030305c100c0c144c030305b100c0c1d640303003f00c0c0cf40c2d00dd82008037607fa00dd81fc8037607de00dd821e80376002a00dd81fa8037600ae00dd813280376153200dd850880376134a00dd821d8037603ba00dd84158108a018b00950062c31dc018b08530062c0184018b02690062c08d4018b000d0062c02b4018b04710062c104c018b04010062c0ff4018b03f90062c015c018b0b550062c1b64018b00c5006ec04ec01bb09c7006ec322401bb00dd00c0c29dc171900dd803e80376080200dd81fe8037607f200dd84e38037607f600dd81ff8037604ce00dd85088037601ba0181821e806060b12018182bb806060afe0181821b806060e82018185e480606130e0181807d8105a01bb007d006ec2d5401bb06d9006ec1a9c01bb0a11006ec005401bb0b6d006ec140c01bb0927006ec105c01bb021b006ec2ea416d500c585aa803160db200c581fd8031607fe00c5811a8031600ae00c5813280316153200c5850880316099a00c584d28031603ba00c580ea803161a0600c5821180316108600c5837180316063200c586448031600fa00c582f280316117e00c584c38031601f600c5820b8031603d607848056c104c015b02690056c099c015b00570056c0994015b03930056c0e3c015b01790056c1a1c015b06b50056c05dc015b03f70056c15ec015b045d0056c27bc015b03f30056c15dc015b031d0056c0fbc015b00150056c02b4018b0ad10062c3174018b06f70062c14ec018b06790062c15e4018b0c890062c349c018b008b0062c2fdc018b06d50062c1704018b03ed03b4402b616aa00ad8343802b607ee00ad81f9802b607de00ad836c802b6082600ad82bb802b6002a00ad82bd802b6063a00ad835a802b604d200ad81c9802b6072200ad8122802b604ce00ad802b802b604ca00ad8241802b6070a00ad8261802b609b600ad8130802b604ae00ad8056803160db600c5850f80316018600c586448031618c600c581838359a015b0b550056c1a1c015b03f70056c0fcc015b03ef0056c1b64015b04130056c2844015b0c770056c2dbc015b05790056c01f4191d) (ReplayFast.packedGroup 3 0x3ef00c7c10e4031f043d00c7c00540c2901758508805d603ce017582dc81b8a0217036f0085c2134021708530085c1ef4021701430085c1c9c021702690085c099c021704cd0085c2694021701290085c0f0402170d830085c1324021704cb0085c2154021700c50085c05d4021703650085c0d64021707390085c12fc0217010b04f34062e046a018b85088062e0616018b81868062e063a018b81908062e0f2e018b816b8062e0276018b82a78062e002a018b815f8062e04a6018b80e88062e1346041a802dc057c00b7076d002dc015c00b703fb002dc0ffc00b7045d002dc2b4400b70061002dc08d400b700ad002dc213400b70413002dc09a400b70267002dc100400b703fd002dc0fe400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x267002dc100400b703fd002dc0fe400b703f5002dc015c00b70265002dc2a6400b70a11002dc0fec00b703ff002dc117400b70ad1002dc1ef400b7018b002dc016c02eb04e900bac123c02eb072700bac050c02eb010b00bac04ec02eb054f00bac074402eb086500bac106c02eb01ff00bac35dc02eb096300bac322402eb007d00bac05d4031f) (ReplayFast.packedGroup 1 0x2dc013c00b70095002dc214c00b70061002dc08d400b7000d002dc02b400b7084d002dc09a400b70471002dc104c00b7))))
def a5 : List (Nat × Nat) := [(39,0x6b007e83c41c80e006783001620ae042010407c011), (45,0x6b032e83c41c80e006783001620ae042010407c011), (86,0xd601c507f83c41c00d506783001740ae02080f8060011), (98,0x7883a81c80d706782dc1620a9), (110,0x1ac0d0e5d108803f41e20ee068030015c0ac0278104060011), (133,0xe284001fe0f907883901c00d4068033c1800b705882b8158090), (192,0x8003f41e20da068033c19a0c505d02b413c09d), (195,0x32e07141fe0f1077037819e0c005d02d81620ae042010407c011), (197,0x1a20cba10007e03e41e20ee06802e81620ae027810407a011), (216,0x1ac0cba5d00e284401c00de06a02a413e09d047021009e030016808002200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x705004ac1234012b0641004ac22bc012b07df004ac01141659001f811a8007e1532001f83748007e07de001f81f98007e07ee001f81fd8007e07fe001f822e8007e00ae001f85688007e07fa001f81fc8007e10a6001f85508007e04d2001f82388007e00b6001f82098007e087a001f81fa8007e07e2001f800f80256086e0095804a80606091a01818647806060112018185828060615aa0181807c8101a012b0235004ac2134012b0853004ac015c012b0265004ac1ef4012b0a99004ac1ba4012b03ef004ac0fcc012b03f7004ac0fec012b03ff004ac1174012b0aa1004ac09a4012b0471004ac2d54012b03fd004ac0fe4012b03f5004ac0fc4012b0643004ac123c012b0727004ac050c012b010b004ac04ec012b0133004ac153c012b0381004ac10e4012b0253004ac1d5c012b01d1004ac2194012b0317004ac0404012b041b004ac0f1c012b01ff004ac3224012b04a1004ac35dc012b0085004ac08a4012b063f004ac00240a1d001f84268007e04ca001f854c8007e0dd2001f81f78007e07e6001f81fb8007e07f6001f81ff8007e08ba001f85688007e0f7a001f85508007e0826001f85088007e1426001f850e8007e091a001f83208007e14b2001f86478007e002e001f850c8007e03da001f80418007e004a001f82848007e108a001f82038007e003e009581248025601f205ba8023c2a64008f000d0023c1ba4008f03ef0023c0fcc008f03f70023c015c008f03fb0023c0ffc008f045d0023c2a84008f06950023c1a8c008f06870023c1aa4008f04010023c0ff4008f02650023c011c012b08d700274011e07f2004784298011e00ae0047854c8011e0dd2004781f78011e07e6004781fb8011e07f6004781ff8011e08ba004785508011e04d2004782388011e00b6004784268011e04ca0047804a8011e0612004781858011e061a0047818e8011e063e0047821b8011e03f6004785098011e098e0047812e8011a012b0235004ac015c012b0265004ac2a64012b0b55004ac0fe4012b03f5004ac0fc4012b0643004ac1ba4012b03ef004ac0fcc012b03f7004ac0fec012b03ff004ac1174012b0aa1004ac09a4012b0853004ac11c4012b005b004ac05fc012b0413004ac10f4012b009500c0c10dc030300ad00c0c123403030c8f00c0c022403030b0500c0c2b54030300fb020b405fe0792017f853b805fe0f4a017f81c3805fe0eae017f84e082112015b02350056c0e14015b084d0056c11c4015b08530056c1c9c015b0cdd0056c07dc015b01f90056c210c015b08450056c0314015b04cd0056c148c015b01330056c0604015b01cb034940256109a0095802b802561532009583748025607de009581f98025607ee009581fd8025607fe0095822e802561542009582098025604d2009584298025604ca009585088025603f60095850980256143a0095826380256091a009583208025611060095818a80256191e0095800b80256143200958691802561a4e0095804180256004a0095836980256170a0095828480256082e009583f68025601f60718802dc015c00b70a99002dc1ba400b703ef002dc0fcc00b703f7002dc0fec00b703ff002dc117400b70aa1002dc104c00b70269002dc10f400b70b55002dc0fd400b703f1002dc190c00b709af002dc099400b7028b002dc102400b7028f002dc24ac00b708db002dc237c00b70a4d002dc2bc400b70901002dc0e1c00b70757002dc1a0c00b70779002dc344400b70b2d002dc09ec00b7048d002dc022400b7031f06474003610a6000d82008003607fa000d81fc8003600ae000d8132800361422000d80308003604d2000d820980036001a005b802d80256012a00ad8056805fe08e2017f8430805fe14de017f869c805fe0962017f8129805fe18ce017f812b805fe028e017f8568805fe08ba017f81ff805fe0d6e017f81fd805fe07ee017f81f9805fe0aee017f82bf805fe0b02017f800a805fe062e017f818f805fe0606017f86a0805fe134605ea80a3c223c0ead00ad8429802b600c200ad8209802b604d200ad8133802b600ae00ad8132802b6048a00ad81c9802b6071e00ad80bc802b60d0e00ad835a802b602ee00ad81fb802b608ba00ad8470802b607e600ad82bb802b6185600ad85e9802b60dee00ad81f7802b6002a00ad80568051e0afe0147829d8051e0cf2014780938051e0db60147850f8051e0186014786448051e0612014781908051e063e0146804ac016c012b000d004ac214c012b0061004ac09a4012b0057004ac0994012b08d7004ac013c012b03f7004ac30ac012b009500bfc34bc070d009581348025600ae00958132802560722009581c9802560a4a00ac802dc003400b70853002dc018400b70269002dc015c00b70265002dc2c9c00b708d7002dc016c012b0d2f01c34016e16aa005b802b8016e04ca005b84298016e00c2005b80068016e164e005b846b8016e009e005b81fb8016e07e6005b81f78016e0db2005b81348016e0722005b81c98016e0d6a005b806d8016e16fe005b82778016e08ba005b818f8016e11b6005b85e98016e1886005b84d08016e0afe005b841e8016e0dc6005b81818016e0cf206728027c09a4009f06870027c34bc0d61000d84298003600c2000d82098003604d2000d8133800360802000d81fe8003607f2000d802b8003604ca000d854c800361422000d811a80036001a004f804a8013e015a004f82388013e109a004f80278016e00b6017f81fb805fe0af6017f80c3805fe07e6017f82bb805fe063a017f8393805fe19ba017f84a9805fe0286017f81f7805fe002a017f836d805fe02ea017f809d805fe0a9e017f82bf805fe04a6017f818b805fe1912017f8693805fe00fa017f8042805fe0112017f8061805fe168e017f8485805fe0f4e017f80528290202eb041300bac09a402eb085300bac133402eb09a500bac04a402eb03c100bac210c02eb04a300bac14dc02eb053100bac215402eb019700bac064402eb04d300bac05fc02eb01a100bac133c0ec9) (ReplayFast.packedGroup 3 0xd8429800360802000d81fe8003607f2000d802b8003604ca000d854c80036001a001f83748007e07de001f81f98007e07ee001f81fd8007e07fe001f822e8007e1542001f81348007e0d52001f83438007e0d46001f834a8007e08e2001f802d8007e008e001f85688007e003e009580a382182003f03fd000fc0fe4003f0853000fc015c003f0a99000fc1ba4003f03ef000fc0fcc003f03f7000fc0fec003f03ff000fc1174003f0aa1000fc09a4003f0471000fc016c003f0413000fc10f4003f03f5000fc0fc4003f0265000fc2844003f0235000fc007c012b0321004ac30ec012b026f004ac09d4012b0289004ac101c012b028d004ac284c012b0a1d004ac1b4c012b05af004ac2404012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6a1000fc0fdc003f03f3000fc1174003f0b0d000fc09a4003f0349000fc0d2c003f0267000fc085c003f0a11000fc2cec003f036f000fc15ec003f0369000fc22c4003f0237000fc0224003f0043000fc017c003f0c89000fc318c003f05cb000fc140c003f0317000fc1c0c003f057f000fc1744003f05f9000fc04ec003f0b0f000fc357c05a1) (ReplayFast.packedGroup 1 0xfc1c04003f0591000fc015c003f09af000fc1024003f07f7000fc1594003f0499000fc257c003f068b000fc104c003f0a4d000fc0054003f))))
def a6 : List (Nat × Nat) := [(6,0xd600f1072038019e0c0057021008203e), (15,0x35807141fc0f907883001780b7058821408203e01e00c005e011), (39,0xd6065d0e284001fa0f10678330160084), (86,0x8003fc1fa0f1072035019e0c506002e816e0b10570274120084), (163,0x1fe0f907883a41c80d40680314160084), (186,0x1c508003f01f60f607883901a00cf06002e816e0b105702b0120084), (191,0x2000ff07e83e41e20e406a031413a084)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b802b8016e04ca005b812d8016e1532005b82068016e0822005b85508016e1896005b80308016e13a2005b84e98016e06f6005b82778016e08ba005b812c8016e034a005b86198016e07fe005b80428016e010e005b80448016e07f6005b81fb8016e1a66005b81f98016e0aee005b847e8016e06a6005b80e78016e16c6005b81f78016e16be005b836d8016e09a2005b81ca8016e069e005b808b81fca003f0057000fc2a64003f0a11000fc1054003f0aa1000fc1174003f03ff000fc15f4003f03fb000fc0fdc003f03f3000fc15dc003f0c39000fc3134003f03ef000fc0224003f06e9000fc293c003f0b5d000fc1b5407d9000d802b800361532000d80068007e003e005b83748016e07de005b81f98016e07ee005b81fd8016e0d42005b81ff8016e1542045c800fc0034003f0853000fc015c003f0265000fc0184003f0267000fc09a4003f0413000fc1644003f06a1000fc2564003f0b0d000fc1174003f03f7000fc1784003f03f3000fc15dc003f0c2b000fc0fbc003f0015000fc007c00b70abd002dc2b4400b7084d002dc016c00bf0bd3002fc15fc00bf0317002fc017c012b0579004ac02540253057b0094c0c7402530c8f0094c349c0253008b0094c023402530bf70094c1b54025303ed056240256001a009584298025600c2009583508025607ee0095802b8025604ca009582bb802561856009582c88025608ba009582f080256003e0095855e8025607e6009581348025615a20095820980256161a0095802d8025617a6009582bf8025600be009582bc8025612b200958426802560f7a009581f78025606960095824c802560aca0095850e802560db60095852c8025603d600958421802560922009586388025603fa0c8e802fc0c5c00bf0413002fc005400bf06a1002fc0fdc00bf03f3002fc0fbc00bf0b0d002fc256400bf0217002fc284400bf0a13002fc337400bf057b002fc1b6c00bf031d002fc322400bf0d27002fc01f400bf0b47002fc25f400bf05d705874016e10a6005b80308016e12b2005b84268016e16aa005b81fb8016e07e6005b81f78016e0db2005b82098016e0aee005b800a8016e1856005b81348016e0692005b81a58016e068a005b81a38016e0932005b81338016e0686005b81a08016e00ae005b81328016e1532005b802c8016e0af2005b818a8016e00b6005f82bd8017e063a005f86478017e1a4e005f80458017e011a005f85fb8017e0daa005f81f682b1200b70853002dc213400b707bd002dc287400b70379002dc296400b704d7002dc07b400b701eb002dc211400b70843002dc0f9400b7052d002dc044400b7018d002dc068c00b7082d002dc07a400b70377002dc148400b70781002dc04b409990059842980166109a005983de801660686005983938016614260059866e8016602860059802c8016e099a005b80998016e0702005b82d38016e078e052e802cc0dbc00b3034b002cc0d1400b30129002cc1e0400b304c9002cc132c00b30855002cc0d8400b301ff002cc325c00b30869026c4007e16aa001f80068007e10a6001f80308007e0d42001f81fb8007e07e6001f81f78007e0db2001f86158007e04d2001f81a48007e0696001f81a38007e12b2001f81a18007e00ae001f81328007e1532001f81c28007e003e005984268016600be005985e8801660b020059818f8016600b6005983938016614260059866e8016604c2005980fb8016603f2005982bd801660d1e0059864b801661326005982298016609b2005982bf8016609f2005981b680166062e005981008016606d20059864480166046e005980468016200bf000d002fc214c00bf0061002fc256400bf001f002fc213400bf0b55002fc1a8400bf03f7002fc0fcc00bf03ef002fc1b6400bf0385002fc09a400bf0057002fc099400bf0a99002fc011c00bf005b002fc0c7400bf031f002fc15ec00bf0581002fc07ec00bf0a93002fc04cc00bf04c7002fc211400bf05a7002fc07cc00bf012d04214016e001a005b84298016e00c2005b83508016e07ee005b82bc8016e062a005b84ac8016e003e005b84268016e0826005b82bb8016e002a005b81f98016e07de005b86158016e161a005b81338016e00ae005b81328016e191e005b86938016e0116005b80468016e0daa005b81f68016e00b6005f82bd8017e158a0bf6802dc01f400b7000d002dc214c00b70061002dc256400b7001f002dc213400b70413002dc1a8400b703f7002dc15dc00b70015002dc30ac00b70057002dc099400b701fb002dc287400b701fd002dc054c098d004784268011e070a004781a58011e068e004781a18011e10a6004783938011e14260047866e8011e03ee004780fc8011e0a5e004784228011e08a6004780628011e09f2004782668011e040604a0800fc214c003f0061000fc104c003f000d000fc1a84003f03f7000fc15dc003f0015000fc0fcc003f0591000fc1174003f0269000fc0d2c003f0347000fc1a2c003f0499000fc1594003f0217000fc015c003f09af000fc2844003f0409000fc236c003f0a4d000fc257c003f001f0023c2f4c008f0bd10023c15fc008f031704cf4007e0e02001f82b28007e0932001f802b8007e135e001f84af8007e0d16001f82098007e0b22001f83508007e07ee001f82bb8007e149a001f82048007e16aa001f81f98007e07de001f836c8007e070a001f800a8007e1856001f81348007e0692001f81a58007e12b2001f810b8007e0682001f84298007e04ca001f854c8007e1422001f800f8011e06160047818e8011e133e004782bd8011e02760047859d8011e1886004785498011e09ea004782998011e0a46004784228011e1086004780cd8011e03e204d2800fc1594003f0499000fc015c003f09af000fc257c003f068b000fc104c003f0591000fc1a84003f03f7000fc15dc003f0a4d000fc1024003f0015000fc30ac003f0217000fc2844003f001f0023c15e4008f03150023c323c008f099f0023c0224008f013b0023c19e40a31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27849a8009e07b2002781ed8009e0e22002783528009e02fa002780bd8009e0aaa002782128009e13de002781fb8009e046a002781f98009e0aee002781f78009e002a0027836c8009e070a0027839b8009e0376002784228009e00be002780f08009e109a002785a88009e0af6002780c38009e063a002785188009e18ee0027836d8009e143e002780618009e1912002781838009e06360027818b8009e082e002782bf8009e0b5e002783828009e0276002782138009e004e07e8802fc15dc00bf0015002fc0fcc00bf045d002fc094400bf0265002fc2a6400bf0a11002fc236c00bf0a4d002fc1bec00bf09f3002fc0dd400bf0377002fc19e400bf09bd03054016e0796005b80ed8016e003e) (ReplayFast.packedGroup 2 0x2dc0eb400b7013b002dc191c00b70581002dc08ac00b7052d002dc329c00b705c1002dc086400b7076902314009e003e002780068009e04a2002782008009e07fa002781fc8009e07ea002781f88009e00ae002781328009e16aa0027802d8009e04ce002781348009e0826))))
def a7 : List (Nat × Nat) := [(6,0x6b007883901c00cf06002b808203e), (15,0x3c41c00ce06002b808203e), (19,0x6b007e83c41c00c0057010407c011), (35,0x4001fe0fd07883901a80cf062830016e0b10570274120085), (44,0x8003fc1f20f107203801a80cf062830016e0b10570274120085), (45,0x2fc15f826c11007c83c41ca0b605882b815208802800f80700370178080022004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4130099c09a4026702670099c28440267013300a1c15fc0287031700a1c32240287007d00a1c02340287014300a9c1ee402a70a0900a9c058402a7015d00a9c056402a7058100a9c1b6c02a7057900a9c15ec02a7001300a9c19c402a70bfb00a9c20ac02a70b4700a9c17ac02a705b500a9c261c02a700fb00a9c05fc082d014381c28050e07ee014381f98050e07de014381348050e04ce014381c88050e0726014380bc8050e02ee0143847b8050e16fe014382928050e13de014381308050e0af6014384d8819ba0267000d0099c1d9c026700570099c09940267001f0099c009c026703f70099c0fcc0267012d0099c016c02670b550099c0fbc026706d90099c0e14026704130099c09a40267085d0099c04dc02670aaf0099c344c026708670099c28f402670a250099c06a4026704710099c05840267057b0099c15e4026709610099c23dc02670b7f0099c1b6c02670c8f0099c0bac026702610099c2f3c0267008d04d8404b616aa012d81f7804b60db2012d81c2804b604d2012d8025804b6185a012d8026804b6186a012d85bf804b61b120d56802dc015c00b709af002dc102400b70b55002dc009c00b703f7002dc0fcc00b703ef002dc1b6400b70385002dc003400b7001f002dc104c00b70269002dc016c025b05910096c0d14025b034b0096c1174025b08bf0096c236c025b05cd0096c15fc025b03170096c04a4025b007d0096c3224025b031f0096c2334025b05810096c04d409ed0129810b804a60b9e01298133804a61422012982e2804a6191a0b0e802dc009c00b703f7002dc0fcc00b7000d002dc007c00b70269002dc015c00b70265002dc016c025304710094c04a4025b031f0096c1604025b01df0445404a607ee012981f9804a6003e01298134804a600ae01298132804a608e201298561804a60afe0129818b804a6135e01298204804a616aa012981f7804a60db201298209804a610ba01298644804a600fa01298043804a6022e01298446804a61ae60129853b804a60eae0129809a804a60af601298688804a607ae012982c0804a60af20129812b804a60606012986c3804a60bce0582808bc099c022f0a11008bc236c022f045d008bc1a24022f0095008bc173c022f05c5008bc32340bd5009584d7802560812009584c28025601f60a9e802dc015c00b709af002dc102400b70b55002dc009c00b703f7002dc0fcc00b703ef002dc1b6400b7000d002dc007c00b70413002dc09a400b70267002dc099400b70a11002dc05e400b706b5002dc05dc00b700db002dc1ddc00b70b7f002dc117400b709ef002dc09ac00b7031f002dc236c00b70b3d002dc329400b7053b002dc15fc00b70c89002dc01f40cdd002780068009e003e002782098009e04d2002782008009e07fa002781fc8009e07ea002781f88009e00ae002781328009e16aa002785088009e07f6002783438009e0d42002781ff8009e08e2002785618009e004e005b85638016e0f72005b85768016e1412005b80ae8016e02b2005b83fd8016e138e005b86448016e00fa005b80418016e00b60095821c802560876009583a08025600c200958009802561556009583728025601f60095831d8025602fe04168030c284400c30c8d0030c20ac0bd9005f85aa8017e131a005f807d8194a00b703fb002dc0ffc00b706a7002dc1a8400b70695002dc1a1c00b70269002dc099c00b70265002dc2d5400b70a11002dc1b6400b706db002dc05fc00b70013002dc286400b70713002dc141c00b70503002dc140400b709cf002dc2eac00b70987002dc03ec082d002781fd8009e07fe0027822e8009e001a0027800f8009e04d2002783508009e00ae002781328009e0d0e002782388009e1586002786188009e080a002782098009e0d4e002782008009e07fa002781fc8009e07ea002781f88009e135e0027812d8009e16aa002785088009e0812002785748009e11b6002786b88009e165e002782d78009e0b6a002783808009e026a002782d98009e0da6002783fd8009e004e005b821c8016e0876005b856f8016e00fa005b83a08016e0dd6005b83b48016e1256005b81c38016e0846005b862d8016e001e005b83d9810b2004f00570013c0ffc004f045d0013c236c004f07010013c26bc004f04090013c0034004f001f0013c104c004f02690013c1004004f03fd0013c0fe4004f03f50013c0994004f0b550013c2844004f06d90013c22fc004f092b0013c0e1c004f04230013c316c004f09630013c1b8c004f0c890013c01f40bc9001f81198007e00ae001f84d78007e1532001f85088007e0816001f82078007e1062001f838b8007e1066001f85508007e1896001f84e88007e1102001f818a8007e191e001f822e8007e00fa001f80428007e010e001f81ff8007e07f6001f81fb8007e07e6001f84ea8007e07de001f82bf8007e1782001f857c8007e130a001f84208007e01f6001f83c48007e11260a9e8006c015c001b0a990006c007c001b000d0013c009c00b706e9002dc0fbc00b703f3002dc0fdc00b703fb002dc1c4400b703ff002dc2a8408b90027800f8009e001a002781288009e00ae002781328009e16aa0027854c8009e1422002780138016e164e005b80f08016e00c2005b81338016e04d2005b82098016e07b2005b81ed8016e0e22005b83528016e02fa005b80bd8016e0766005b81d88016e076e005b82aa8016e11ea005b84f78016e07ee005b822e8016e109a005b84748016e046a005b81f98016e0aee005b85188016e07de005b800a8016e0af2005b80c38016e0db2005b818a8016e06f2005b802d8017e0612005f81908017e18e2005f82038017e0276005f83828017e0afe005f82fe8017e100e005f83788017e04ba005f83718017e06ee03e2802dc0c5400b703ef002dc08d400b70a99002dc284400b70c8f002dc349c00b7007d002dc022400b7008b002dc1b5400b70503002dc140400b703ed002dc086c00b7021d002dc016c00bf04cd002fc15fc00bf04a1002fc08bc08f5) (ReplayFast.packedGroup 3 0x5b850c8016e0a06005b82808016e16ea005b85d58016e130e005b807c8101a004f000d0013c007c004f04130013c099c004f085d0013c015c004f02650013c2844004f0027002dc0fdc00b703f3002dc0fbc00b7012d002dc016c026701430099c04cc02a70b0d00a9c256402a7068b00a9c1ee402a7016100a9c057402a7015900a9c1b6c02a7057900a9c15ec02a7031500a9c323c02a70bf700a9c020c02a70b4700a9c2d2c02a7083700a9c0ccc02a7033500a9c18bc1285014381fb8050e07e60143818e8050e063e014382bd8050e0b02014380ac82ca2026700570099c09940267000d0099c007c026700270099c0fdc026703f30099c04b40267005b0099c2d54026703ef0099c1b640267))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa11002dc0fec00b70687002dc1a5400b706a7002dc2bb400b703ff002dc11c400b70a09002dc213400b7045d002dc2b0c00b70aa7002dc2b4400b709c7002dc21d400b70797002dc322400b7007d002dc020c00b7005b0096c10e4025b043b0096c1d04025b00610096c004c169d005b81fd8016e07fe005b81338016e1422005b836d8016e0026) (ReplayFast.packedGroup 1 0xb70057002dc009c00b70b27002dc003400b7001f002dc104c00b70269002dc100400b703fd002dc0fe400b703f5002dc099400b7))))
def a8 : List (Nat × Nat) := [(6,0x1ac01e20e006002b808203e), (15,0xe203c41c00c0057810407c011), (19,0xd600fd07883901c00cf060010407c011), (45,0x35819741e20e4070033c18008402080f8060011), (47,0x2e916a0aaa0f80700270102041), (48,0x1ac0cba1c5088013c08203001680a402200e), (74,0x1740aaa0fe07c0380102041), (139,0x2e807142200fe07c038010204f02080c0052011), (148,0xd605540e2844010a04f02080c0052011), (161,0x19701fe0f107702bc08203d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27860d8009e108a0027866a8009e0a060027867b8009e19ea002784de8009e08420027823e8009e01ae0bae800fc015c003f000d000fc30bc003f0415000fc26bc003f0473000fc16bc003f0409000fc0784003f05f5000fc03e4003f0407000fc09a4003f08d9000fc0994003f001f0013c009c007b003d0025c11c4009708870025c012c009b054f0026c1e6c10c9004b85aa8012e0db2004b81f78012e00ae004b80068012e185e004b840a8012e07ea004b84d78012e08e6004b82d78012e0812004b820a8012e11b2004b81328012e1532004b80858012e1266004b8647810fa007b0057001ec0034007b08d9001ec11cc007b05af001ec17d4007b00f9001ec101c007b03c9001ec30bc007b0815001ec09a4007b00fb001ec26bc007b0265001ec2d54007b0391001ec2a34007b0a81001ec120c007b053b05304009e00ae002780068009e11b2002782398009e0b5e002782fa8009e01f2002782038009e0792002784d78009e0812002786178009e1852002781348009e01f6002781328009e070a002780bf8009e11ee002781c88009e151a002785408009e03f6002782418009e0a76002783fd83222003f0057000fc0034003f0c2f000fc104c003f05f5000fc02c4003f0815000fc0fd4003f03f1000fc11cc003f05af000fc03e4003f0407000fc26bc003f0409000fc1054003f0c29000fc09a4003f0267000fc2364003f06c5000fc1814003f0601000fc0994003f0b55000fc2844003f007d000fc020c003f0085000fc0224003f001f0013c0fbc004f03f30013c10f4004f00150013c242c004f05030013c1404004f0027001ec05fc007b096f001ec2e2c007b0a1d001ec31dc007b0aad021b4009e07de002781e48009e04d2002781338009e0722002780bc8009e02ee002785468009e0906002784798009e1b3e043e800fc020c003f007d000fc17d4003f00b1000fc0f24003f0269000fc099c003f0603000fc2d54003f0a99000fc2844003f06d9000fc230c003f0385000fc05fc003f0669000fc172c003f062d000fc0e44003f0395000fc27e4003f021d000fc2e24003f011302754003600ae000d84d78003604ca000d85aa800361532000d850880036001a001f800f8009e04ce002781348009e08260027820a8009e03c600278013800f607b2003d81ed800f60e22003d8352800f602f6003d81d9800f6076a003d82aa800f611da003d81fb800f6046a003d809b800f6026a003d8121800f607e6003d85f2800f607de003d82c0800f60afe003d836c800f60dd2003d818f800f61912003d803e800f6011a003d8337800f61312003d84af800f6130e003d807d800f601f2003d820b800f6080e003d843a800f6070a003d8262800f60af6003d8130826c2003f0057000fc2a64003f0aa1000fc007c007b045d001ec1ba4007b03ff001ec0fbc007b03fb001ec0fdc07e5002780068009e0802002781fe8009e07f2002781fa8009e07e20027802b8009e04ca0027854c8009e142200278013800f60dd2003d81f7800f607e6003d81fb800f607f6003d81ff800f608ba003d8550800f604d2003d8209800f60d0e003d8351800f60d42003d8238800f61586003d821c800f6062e003d801e8012e15da004b84268012e02a6004b85048012e0c82004b85538012e187a004b821b8012e1882004b850c8012e1a46004b82468012e15be004b80418012e010a004b80438012e07d2004b850b8012e0da607ec801ec2a64007b0027001ec1ba4007b0401001ec0ff4007b03f9001ec0fd4007b0057001ec0fbc007b03f3001ec0fdc007b03fb001ec0ffc007b045d001ec2a84007b0269001ec1a84007b0265001ec0034007b0687001ec11c4007b0ac3001ec10e4007b0317001ec30c4007b05f7001ec0fb4007b0af7001ec2d54007b03f1001ec190c007b09af001ec1024007b08df001ec35c4007b0b2f001ec236c007b092b001ec1fdc007b0235001ec04d4007b0283001ec30f4007b0757001ec3224007b027b001ec0f5c007b0087001ec0754007b0a91001ec00f4083d002780068009e00ae002781328009e16aa0027800f8009e04d2002780138012e164e004b802d8012e046a004b802580136009a012d8563804b607ee012d81f9804b607de012d8616804b6186a012d836c804b60702012d857a804b61b12012d86ab804b615a2012d822e81ad200b70057002dc009c00b70b27002dc003400b7001f002dc104c00b70269002dc099c00b7085d002dc100400b703fd002dc0fe400b7005b0096c1644025b05650096c1264025b06a10096c2564025b03450096c0d2c025b045d0096c2384025b01430096c04cc025b05cd0096c283c025b09c706444016e00ae005b80138016e164e005b80068016e003e005b82098016e10ba005b83b38016e00b6012d81fb804b60286012d81f9804b6025a0159864480566191e0159818b805660af2015982bf80566026e0cc48096c0fdc025b03f30096c0fbc025b085d0096c050c025b02690096c099c025b04010096c0ff4025b03f90096c0994025b0a110096c01f4025b008b0096c0234025b012d00acc11c402b30a0900acc213402b30ac300acc160402b30aa700acc271c02b3057f00acc15e402b3013300acc243c02b3015300acc15ec02b309b100acc2b1402b3026100acc0fb402b304c700acc1b5402b3025d00acc0bf40d59015380ac828b2026703f70099c09940267084d0099c2a9c026705790099c0fcc026703ef0099c117402670ad10099c342c026708750099c1b6c0267057b0099c2fec02670bc90099c261c026700f90203404b600fa012d81fb804b607e6012d81f7804b604d2012d8133804b604ca012d81c9804b6071e012d80bc804b60d6a012d80bb804b608ba012d84f7804b611c2012d837b804b618ba012d82bc804b60afe012d8096804ce0af6013385fb804ce1792013384c3804ce01f204068096c0fbc025b085d0096c2844025b0a3d0096c049c025b01350096c1b6c025b05810096c004c025b06710096c20ac1621) (ReplayFast.packedGroup 3 0xcf30025c1f0c00970a610025c0c6408d5003d8426800f60792003d80f0800f619ee003d80f6800f619ea003d8421800f610ca003d8400800f60a72003d82998216a004f09590013c2134004f08ad0013c085c004f03f50013c0fc4004f03c90013c0784004f02690013c2d54004f0a110013c01f4004f00890013c009c007b03ef001ec10f4007b0015001ec246c007b0503001ec2ebc007b096f001ec1e94007b0845001ec3354007b0cf5001ec2ae4007b0003021c4009e01120027803e8009e08e6002784568009e0852002784ac8009e109a0027824c8009e0aca0027810b8009e0792002780f08009e04d2002783028009e16aa0027854c8009e14220027836c8009e1186002783d28009e0b9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x815000fc0fd4003f03f1000fc1b4c003f08d9000fc11cc003f05af000fc03e4003f0407000fc0f24003f0415000fc26bc003f0409000fc0784003f0c29000fc09a4003f0605000fc0994003f0b55000fc007c004f03410013c1264004f09590013c22b4004f084d0013c10a4004f00270025c00f4009708450025c07e4009707a50025c308c0097) (ReplayFast.packedGroup 0 0xfc015c003f000d000fc30bc003f0413000fc17d4003f00b1000fc180c003f))))
def a9 : List (Nat × Nat) := [(6,0xd600f1070030008203e), (15,0xcba0f107203801800ae02080f8060011), (30,0x3ab1cb42000ff07e83e41e20e4070035c1a80cf064031415c086), (169,0x4001fe0e406a033c1760af)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f82398007e0c0a001f82fa8007e185e001f846c8007e0b5e001f807c8007e04ce001f81348007e0826001f86148007e082a001f840a8007e0812001f82038007e07ea001f80f08007e0792001f81f88007e003e005b83748016e0c86005b81f78016e070a005b853b8016e0f4a005b81f98016e1386005b866a8016e07ee005b831f8016e0632005b80138016e109a005b84228016e19ee005b80f68016e19ea005b84328016e098e005b82a68016e03f6005b865c8016e086e005b806b8016e1aa6005b83858016e1016005b80688016e0c0e005a806bc105401af0267006bc09a401af0385006bc009c01af084d006bc078401af03c9006bc1e9401af0845006bc07b401af04c7006bc07ec01af017f006bc0d0401af0499006bc22b401af0429006bc00f401af0d0b006b4009e0792002781c48009e0722002780bb8009e128e002780e48009e03d606b2800fc015c003f000d000fc30bc003f0415000fc26bc003f0473000fc16bc003f0409000fc0784003f0815000fc0fd4003f05f5000fc03e4003f0407000fc30a4003f0413000fc09a4003f0267000fc2364003f0265000fc2d54003f0a11000fc02c4003f001f0013c0134004f00270096c0f64025b03db0096c05ec025b05550096c28c4025b0b510096c2134025b02350096c04d4025b09c70096c354c025b07fb0096c3224025b070d0096c01f4025b00d10096c181c025b005b0096c0e14025b077d060e4016e0762005b839b8016e101e005b81258016e040a005b81e78016e048e08228013c015c004f02650013c0034004f08d90013c30bc004f02690013c1054004f001f0013c0134004f04130013c17d4004f00b10013c11cc004f05af0013c03e4004f04070013c0f24004f09af0013c1024004f01e10013c2054004f03f50013c099c004f0b550013c2a64004f0a110013c016c004f00270096c0fdc025b01430096c0fcc025b03ef0096c15fc025b06d90096c230c025b03170096c1e94025b0c890096c3354025b007d0096c26f4025b066902814016e04ca005b81348016e009a005b81e48016e03c2005b811a8016e19fa005b86208016e1972005b846b8016e033a005b80d48016e13ba005b81c18016e19a2005b85538016e10c608a68013c015c004f02650013c0034004f08d90013c30bc004f02690013c1054004f001f0013c0134004f08150013c0fd4004f03f10013c26bc004f04730013c16bc004f04090013c0784004f05f50013c03e4004f04070013c104c004f0b550013c2a64004f0027002dc21d400b70d0b002dc283c00b709c7002dc016c025b05650096c1264025b00d70096c1b64025b096f0096c31b4025b063b0096c0fbc025b0c1506444035e079200d781c28035e0f4a00d7864b8035e19aa04d88063c0fc4018f0b550063c2844018f06d90063c25bc018f0c1b021c4016e00ae005b80068016e185e005b840a8016e04ca005b846c8016e04d2005b820a8016e003e005b80268016e135e005b82398016e0b5e005b82048016e141e005b84e38016e03c2005b86858016e10ea005b81fa8016e07e2005b82fa8016e01f2005b82038016e1852005b82098016e16aa005b85048016e02fe005b83fd8016e0db2005b84b78016e0c76005b86448016e182a03ee8026c04dc15e90027802b8009e001a0027846c8009e08e6002782d78009e0bea0027807c8009e080e002781e48009e185e0027840a8009e07ea002784d78009e0812002786148009e0826002781348009e04ce0027807d8009e04ca002781c48009e0722002780bc8009e02ee002785468009e1502002782418009e0ad6002784ed8009e0a76002783fd8009e19120027803e8009e183a002781c28009e128e002780e48009e03d606b2800fc015c003f000d000fc30bc003f0413000fc17d4003f00b1000fc1054003f09af000fc11cc003f05af000fc1024003f01e1000fc2054003f03f5000fc03e4003f0407000fc30a4003f0269000fc099c003f08d9000fc0994003f0a99000fc2844003f0027000fc007c009b02510026c0f64009b03db0026c05f4009b017b0026c0ecc009b03b10026c1554009b0a310026c2d44009b084d0026c061c009b0d530026c202c009b09db0026c13a4009b06070026c013400b7005b0063c271c018f04cd0063c1c2c018f03830063c10dc018f0abb0063c0fcc018f05770063c19e4018f09bd0063c0054018f091b03054016e0162005b81e48016e1422005b83c28016e18ba005b80258016e040a005b81238016e018e005b824e8016e049603ce8026c015c009b09af0026c11cc009b05af0026c1024009b00f90026c101c009b0c2f0026c1054009b01e10026c09a4009b02670026c2134009b0d530026c2054009b00270026c104c009b00b10026c0f24009b03f50026c0994009b0a990026c2844009b007d0026c0344009b004b0026c1334009b04830026c33cc009b024b0026c0814009b03cf0026c091c1045004b81e48012e0276004b867a8012e183a004b83d282112003f0057000fc0034003f08d9000fc30bc003f0269000fc1054003f0815000fc009c003f0413000fc17d4003f00b1000fc11cc003f05af000fc03e4003f0407000fc0f24003f09af000fc1024003f01e1000fc1814003f0265000fc2d54003f0a99000fc007c009703f70025c0fcc009705770025c0fbc009700150025c1b6400970a770025c1e9400970cd50025c1b8c009703190025c012c009b084d0026c05fc009b08450026c0d04009b04990026c07b4009b0cf50026c00f4009b04c70026c26f4009b04290026c07ec009b07e503cc4012e07ee004b81f98012e07de004b802b8012e001a004b86178012e04d2004b846c8012e08e6004b82d78012e0bea004b807c8012e080e004b84d78012e0812004b81e48012e04ca004b85aa8012e0db2004b83d28012e19aa004b83718012e0632004b82bb8012e1852004b81c88012e071e004b82418012e0ad6004b837b8012e18ba004b83478012e0ff6004b833c83562004f02350013c2f4c18cd) (ReplayFast.packedGroup 4 0x1f86178007e0802001f81fe8007e07f2001f81fa8007e07e2001f82058007e062a001f854c8007e1896001f84188007e081e001f84d78007e04b6001f85aa8007e1422001f84e88007e13a6001f86198007e00fa001f80428007e010e001f800f8016e07ee005b81fd8016e07fe005b822e8016e18de005b82f08016e07de005b821d8016e0f3a005b802d804ce087a0133838b804ce10660133821c804ce178201338375804ce10fa01338096804ce154608e68096c2744025b0c330096c0214025b007f0096c1034025b040b0096c2844025b056f0096c000c025b00e303114016e0b5e005b82d98016e0fee005b82da8016e08ba005b84e88016e1866005b80458016e0112005b80438016e010a005b80418016e00fe005b82058016e062a005b84188016e081e005b82068016e1422005b85af8016e0072005b83988016e1a62005b843e8016e10d6005b82ac8016e0dc2005b83738016e1626005b83d68016e0b26005b83db8016e0036005b83488016e0a0a005b82248016e0b2e005b848a8016e09fa005b82ff8016e0a36005b818982342003f09d1000fc30cc003f0087000fc0214003f0083000fc01fc003f007d000fc0204003f040b000fc0c54003f0b55000fc0fcc003f03ef000fc1b64003f0d93000fc338c003f087d000fc18cc003f083305dd4003600ae000d84d78003604ca000d85aa800361532000d850880036001a))
def a10 : List (Nat × Nat) := [(6,0xf1070030008203e), (15,0x1c407f03e01e20e1040810407c011), (19,0x2000ff07e83e41e20e006a8314178045), (37,0x6b12fd04402000ff07e83e41e20ee06f03501980c806282c415204f02080c0022004), (38,0x4001f20f1067831415e0a9), (99,0x3589974bf41c508802a01380850278104060011), (107,0xeac70332e87142000ff07e83e41e20e4070030013a090), (150,0x71010207902080a4032011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bb0096c1304025b03bb0096c0284025b095b0096c318c025b039b0096c1e8c025b09e30096c0d74025b035903fa40376001a00dd800880376082a00dd80408037610ae00dd800f8037607ee00dd81f98037607de00dd802b8037604ca00dd82098037604d200dd85aa803760db200dd8684803760dc600dd84d780376081200dd806e804b611ce012d82f0804b615f2012d822e804b60d4a012d82c8804b61afe012d86ab804b6063e0580806ec0fcc01bb03ef006ec003401bb0057006ec099401bb0011006ec104c01bb0415006ec09a401bb0b55006ec1b6401bb0d09006ec1b8c01bb0319006ec15dc01bb0015006ec16bc01bb01ab006ec099c01bb0a11006ec2e9401bb0385006ec070401bb06db006ec1cdc01bb0853006ec344c01bb013b006ec160401bb031f006ec322401bb0d27006ec01f401bb0089006ec030c01bb0b47006ec242c01bb072d006ec1af401bb00a5006ec025c12f10081800f8020607ee008181f98020607de008180068020600ae008181328020600220081820980206082a008181348020616aa0081836c802061a1200818371802060632008184d7802060812008182d78020608e6008180d58020604ce0081835a8020608fe008185db8020608ba00818126802060db6008182f0802060186008184738020619120081818f82dfa003f0057000fc26bc003f0409000fc16bc003f0473000fc1004003f0011000fc2054003f03f5000fc0fc4003f000d000fc1054003f01ab000fc104c003f0269000fc0994003f0a99000fc2844003f03fb000fc1c44003f06a9000fc30c4003f0687000fc1a8c003f06a7000fc0ffc003f0853000fc1014003f0857000fc239c003f079d000fc35c4003f031b000fc007c01030ba50040c3424010307910040c2b04010302470040c00e4010303ef0040c10f401030a4d0040c016c010305230040c10e4010302530040c060c01030d290040c106c010306e10040c18f4010306150040c29241af9005b80088016e102a005b81fa8016e001a005b820a8016e0356005b82098016e00ae005b81328016e0276005b823c8016e18fe005b806e8016e0876005b812b8016e0846005b803e8016e0082005b818f8016e18c605e6801cc0fec007303ff001cc16bc00730473001cc1a8c00730695001cc296c007308bf001cc1b6c007306e3001cc00a400730667001cc17940bd9001f80088007e082a001f80068007e0356001f802b8007e135e001f82048007e0b5e001f82398007e1862001f82028007e1ae2001f81778007e07f6001f81ff8007e1276001f83888007e10a6001f83508007e0d46001f83438007e0d52001f840a8007e07ea001f82098007e04d2001f81328007e16aa001f85088007e0db2001f81508007e0dd6001f800a8007e149a001f85968007e0112001f80218007e14c2001f83a08007e027604388008c0034002300570008c099400230b550008c2a6400230c2f0008c312c002304010008c0ff4002303f90008c016c002309d10008c274c00230c330008c02040023007d0008c01fc002300830008c0214002300870008c21fc0023001f0008c00e4002306ff0008c0044025b0b5b0096c3204025b08330096c154c025b012d0099c0fdc026703f30099c0fbc026706d90099c21f41775012d8200804b607fa012d81fc804b600b6012d84e8804b61866012d803f804b60102012d803e804b61532012d8625804b60106012d85ad804b61066012d8044804b6010e012d8042804b607ea012d81f8804b60b5e012d8205804b6062a012d8418804b6081e012d85aa804b61422012d81fd804b607fe012d8218804b618de012d82da804b60b66012d821d804b60872012d8369804b61782012d83b4804b6085e012d843e804b610d6012d85df804b6177a012d83388106a00730c2f001cc1004007303fd001cc0fe40073005b001cc274400730c33001cc021c00730085001cc020c0073007f001cc01f400730081001cc274c00730a99001cc312c00730265001cc2d540073001f001cc004400730b5b001cc20cc007300390096c0fec025b03f70096c0fcc025b03ef0096c1b64025b087d05dd400e6185e00398200800e607fa003981fc800e600b6003984e8800e618660039803f800e601020039803e800e6153200398625800e6010600398132800e613a60039800f800e60022003985ad800e6106600398640800e60dfe00398449800e6011200398043800e6010a003981fa800e607e2003982d7800e608160039818a800e6106200398208800e6081e003985aa800e61422003981ff800e608ba00398637800e60b6a003983fb800e60b66003982f0800e608760039821c800e60ea200398369800e61082003985e0800e60ed200398217800e610fa00398435800e606f2003981a8800e6037a003984b9800e6177e00398096800e60036003982b7800e608320039849b800e6048e003983da800e60bde00398276800e6084600398340800e606ca003980d6800e611f20039810e800e619ca09f48008c1004002303fd0008c0fe40023005b0008c274400230c330008c0234002300890008c021c002300850008c020c0023007f0008c0fd4002303f10008c2a6400230c4b0008c0bbc0023040b0008c0c54002308310008c10440023040f0008c10340023025b0008c284400230ce30008c2d7c002303ef0008c10ec0023087d0008c21ac002303f30008c24e4002300390008c2efc002303f70008c156400230d1f0008c0044026708c50099c0fec0267024d0099c0f84026703ff0099c332c026700230099c24ec026702510099c2d840267078d0099c33940861005b81fa8016e07e2005b854c8016e1896005b812d8016e16aa005b83748016e0c86005b84808016e07de005b86278016e10fa005b84358016e1866005b831f8016e0c82005b803f8016e0106005b80428016e010e005b802d804ce087a01338419804ce110a0bc2802dc2a6400b70c4b002dc313c00b70c33002dc021400b70083002dc01fc00b70a11002dc1ebc16c9) (ReplayFast.packedGroup 3 0x8181fb8020607e6008182bb8020607de0081800a802060db200818684802060dc60081818c80206010200dd842b803760f2200dd81238037601ba012d84de804b6025a01338473804ce0bc20133857c804ce08ba0133835b804ce1afe0133818781d72025b000d0096c015c025b02650096c0044025b04130096c1054025b02690096c2d54025b001f0096c0fdc025b03f30096c0fbc025b06d90096c3424025b0a990096c0374025b09bd0096c15fc025b01ab0096c0204025b08570096c1e44025b02470096c1b8c025b03190096c15dc025b00150096c26bc025b0a110096c2e94025b03850096c0704025b06db0096c1cdc025b08530096c148c025b02530096c060c025b04a70096c34a4025b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4130040c2d5401030a110040c11bc010306d90040c0aa4010306eb0040c2bdc010303ef0040c0c6c010308e70040c0fcc01030c170040c0fdc0103029d0040c1d0401030d710040c01f4010301350040c24cc1911001f80068007e0022001f820a8007e0356001f82098007e04d2001f802b8007e04ca001f85aa8007e1532001f85088007e003e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x110040c09a4010300570040c09940103000d0040c1054010301ab0040c007c010301e30040c23b4010309af0040c1024010305af0040c11cc010308150040c0fd40103) (ReplayFast.packedGroup 0 0x103))))))
def a11 : List (Nat × Nat) := [(8,0x1c4078830008203e), (15,0xfe07c03c41800ae02080f8060011), (28,0xed465d31b174038a0fe057027813004f01f00c0040011), (45,0xd606872e883f41e20ee06002c415c0a902080f8060011), (64,0xfe07c03c418009c02080f8060011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d9000fc0fbc003f03f3000fc0fdc003f03fb000fc0ffc003f046f000fc0044003f0269000fc015c003f0265000fc0034003f0415000fc06ac003f0019000fc0784003f08ed000fc154c003f0815000fc0fd4003f03f1000fc104c003f0a11000fc10f4003f0015000fc007c005b08e30016c0bbc005b05af0016c23fc005b05b50016c24ec005b04730016c1b4c005b06a90016c1a8c005b06a10016c1a9c005b042f0016c1c14005b07690016c2cb4005b00890016c010c005b00490016c318c005b07410016c10e4005b04790016c355c005b02570016c24cc005b043b0016c179c005b07cf02f64007e0022001f82098007e16aa001f836c8007e07de001f840a8007e087a001f800a8007e07e6001f81fb8007e04d2001f802b8007e04ca001f80068007e082a001f80d58007e0032001f80f08007e11da001f80e18007e0aa6001f81fa8007e07e2001f86148007e04ce001f854c8007e1422001f800f800b60872002d8291800b604a6002d802d800b60102002d8485800b6018e002d8301800b612de002d8180800b60da6002d8266800b601ba002d8235800b60006002d8450800b61ad2002d8050800b6013e002d84f2800b60bf6002d801680176087e005d8231801760f82005d83938017619ba005d817c8017605f6005d821b8017604c2005d831d801760a0e005d802e8120201bb01ab006ec078401bb08ed006ec070c01bb0553006ec32f401bb0387006ec06d401bb0b95006ec072c01bb04e3006ec210c01bb084b006ec1eac01bb01f7006ec0d7401bb0367006ec131c01bb03a1025a402060032008185aa802060db2008181f78020600220081840a80206087a0081800680206082a008180d58020600ae008181328020603c20081854c802060a46008181298020600b6008181fa8020608720081820980206002a008181f98020607ee008181348020611da008180e1802060aa6008181f880206142200818200802060d4200818353802060602008182668020612460081864c802060a060081831c8020608360081810d8020613fa008180868020603960081827180206108600818425802060f56008180fb8020606ba008181b380206098e008181d0812d200b70011002dc205400b703f5002dc10e400b70317002dc0fbc00b703f3002dc105400b70057002dc30a400b7000d002dc01f400b70033002dc318c00b70c89002dc1d2c00b7031d002dc2914086d001f80088007e0826001f85aa8007e0db2001f81f78007e102a001f821e8007e002a001f81f98007e07ee001f81fd8007e04d2001f802b8007e04ca001f80068007e082a001f80d58007e0032001f80f08007e11da001f80e18007e0aa6001f81fa8007e07e2001f86148007e1532001f85088007e08f2001f86898007e03be001f80ea8007e00b6001f84218007e08e6001f83018007e0c0a001f84b78007e0ede001f82d78007e0da6001f82728007e09c6001f820b8007e048e001f80868007e0636001f82358007e095a001f85308007e1aba001f850e8007e18ee001f803e8007e010a001f80448007e086e001f82f28007e162a0aac800cc003400330011000cc1054003301ab000cc015c00330019000fc333c160d0019802b80066135e00198204800660b5e0019823980066001a0019800880066082a001980d5800660826001981348006604ce001981278006604ca001985aa80066153200198508800660032001f812f8007e0e02001f836b8007e1a76001f86358007e0d62001f84b08007e11ea001f84af8007e07ee001f82da8007e0b9e001f81f98007e07de001f836c8007e0daa001f86848007e1372001f84d48007e1356001f82368007e0db6001f81d98007e03be001f84328007e0632001f84298007e0b02001f86888007e063e001f82bc8007e1912001f840d8007e00fe001f80418007e11de0d90800cc015c003309af000cc1024003305af000cc11cc00330011000cc2054003303f5000cc003400330415000cc06ac00330413000cc09a400330265000cc007c00330081000cc342400330019006ec0fbc01bb03f3006ec0fdc01bb0c31006ec1a1c01bb06a3006ec1a8401bb0405006ec215c01bb0ac3006ec35c401bb0a01006ec258c01bb0439006ec04d401bb0ac1006ec10ec01bb031f006ec018401bb007d064440066001a0019802b8006604ca001980088006608260019820a8006604d200198040800661a120019800f80066135e001982048006603560019854c800661422001983718006601ba001981fb8006607e6001980968006610ae001983c880066048e0019800c804de11ce013782f0804de15f20137822e804de0b2201378396804de1586013784de804ca0033000d000cc004400330415000cc06ac00330057000cc099400330857000cc1e4400330247000cc104c00330269000cc3424003306e3000cc078c003308ed000cc16bc00330473000cc2a6400330a11000cc2e9400330c17000cc1b6c003309bd000cc004c00330133000cc140c00330019009bc22fc0d6d0133818c804ce14220133803e804ce004201338644804ce061e04fe800cc004c003301ab000cc305c0033057f000cc09a400330267000cc28440033090b000cc04a40033059b000cc18b400330301000cc027c00330135000cc188400330581000cc00640267000b0231404b604ca012d8134804b61a12012d8371804b60356012d80f1804b611da012d84d7804b60812012d82d7804b608e6012d8133804b61422012d8122804b60d6a012d84ac804b60eee012d80bc804b602ee012d85db804b608ba012d847a804b612b6012d8560804b60db6012d82f0804b61b22012d8473804b60052012d860b804b617fe00da806ec26bc01bb0409006ec16bc01bb0473006ec105401bb0413006ec099401bb0a11006ec0fec01bb0c31006ec1a1c01bb0695006ec1a8c01bb06a7006ec0ffc01bb0405006ec215c01bb08bf006ec1e4401bb0a01006ec173c01bb0247006ec1b6c01bb0d5d006ec364401bb05ed006ec00a40bd1) (ReplayFast.packedGroup 4 0x5d80068017600ae005d8132801760022005d820980176082a005d813480176003e005d8684801760dc6005d80d5801760032005d80e1801760f22005d81238017603c2005d8476801760aa6005d8133801761532005d8508801760f7e005d84c5801760db6005d8009801761aba005d8023801760a46005d8129801760306005d820d801760982005d8497801760802005d82638017614b2005d84618017603f6005d8024801760122005d8057801760bca005d82c6801761a52005d8014801760b3e02bc8024c098c009304150024c09a40093025b0024c2c54009300ad03794011e070a004780d58011e0386004784c58011e0aa6004780f08011e11da004783df8011e0f220047823c8011e18fe004786898011e03be004780ea8011e1086004780168011e070e004784978011e008e0a588016c26ec005b01850016c07e4005b05410016c131c005b03650016c0d74005b03bf04f34007e0022001f81348007e00ae001f81328007e001a001f820a8007e0356001f800c8007e03c2001f84768007e0aa6001f840a8007e07ea001f81f88007e1852001f82098007e16aa001f85088007e0db2001f81f78007e07e6001f81fb8007e003e002d80a9800b619de002d821b800b61ade002d821f800b6063a002d831d800b6062a002d8691800b6191e002d8009800b60106002d8045800b6182a002d82cf800b60ed2002d86a3800b60da6042e800fc2d54003f))
def a12 : List (Nat × Nat) := [(12,0x1fc0f1060010407c011), (15,0x7c03c418009c02080f8060011), (22,0x8003fc1fa0ee07383841bc0d906483141800bc05702b0152090), (35,0x2000ff07e83e01e20e106783141800ae0548274130090), (36,0x68932e87142000ff07e83c41c80d406002e816e0ae04e8240098048), (45,0x17442220ff078830015006802080f806002f), (46,0x1974ba00fd07c03c41800ae02080f8060011), (110,0x4001fe0fd07883a41c20cf062830015c0ad04c8240108030), (153,0x8883000b004101f00c0032008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb82098002e082a000b81348002e003e000b86848002e0032000b82a98002e0356000b80f08002e11da000b802e8002e19de000b840e8002e02a6000b86b78002e102a000b81fa8002e1422000b81fd8002e07fe000b80058028611c600a182d78028608e600a1834a802860d4600a1835080286182200a18504802860f2e00a186448028600fa00a1804180286001e00a18609810e2001f05af0007c1b8c001f06db0007c22fc001f001306c84002e001a000b802b8002e04ca000b80088002e0826000b820a8002e04d2000b800f8002e1a12000b800c8002e0aa6000b80d58002e03c2000b84768002e00ba000b86778002e103a000b80a98002e1ade000b80e18002e0f22000b81238002e102a000b81fa8002e07e2000b86148002e1422000b860b8002e0016000f81f78003e0872000f81f98003e087e000f821b8003e063a000f86448003e00fe000f860c8003e001e00a18300802860c0600a1855c802860ed200a180018028607da00a182ad81b42001f000d0007c015c001f02650007c0044001f04130007c1054001f02690007c007c001f0d090007c0064001f05530007c06ac001f01e10007c23b4001f005d0007c33bc001f081d0007c30a4001f01530007c002c001f03ef0007c0fcc001f04370007c0c74001f0c890007c0214001f00830007c01f4001f0c170007c2054001f03f50007c10e4001f0d6f0007c0fc4001f0a110007c1a84001f06a70007c304c001f0a090007c105c001f043b0007c1d44001f078b0007c0184001f05ed0007c004c001f000f0050c1f240c79000b802e8002e001a000b80088002e04d2000b802b8002e04ca000b820a8002e0356000b800c8002e03c2000b84768002e182e000b82098002e003e000b86848002e0aa6000b86778002e103a000b80a98002e1ade000b80e18002e0f22000b81238002e102a000b854c8002e1422000b83718002e0db6000b80058028600fa00a1801080286026600a1864480286137a00a18187802860cb6043e8005c0044001704130005c0034001700570005c0994001704150005c09a40017001f0005c3424001706e30005c06ac001700190005c070c001707910005c091c0017005d0005c0784001708ed0005c154c001701530005c35bc001706db0005c004c00170d5d0005c305c00170cef0005c2074001708150005c0fd400170c290005c099c00170a990005c28440017090b0005c0284001708c30005c179400170b150005c2824001707fb0005c32240017007f0005c30540017054b0005c26f4001705810005c118c0017000b02cd4028604d200a18350802860bda00a1849180286060200a1841582f6a00bb000d002ec004400bb0415002ec06ac00bb0057002ec099400bb0019002ec070c00bb001f002ec1e4400bb0247002ec104c00bb0269002ec342400bb01e1002ec23b400bb0553002ec2a6400bb005d0050c0fdc014303f30050c15dc014303ef0050c1b8c014303190050c00d4014300470050c238c014300a10057c01f4015f0c890057c0c74015f031f0057c15ec015f05810057c3324015f0a2d0057c2874015f054f0057c239414b100a182d78028608e600a1800880286082600a1800a80286001a00a1820a80286035600a1802b8028604ca00a1800c80286038600a183c880286048e00a18134802861a1200a181f7802860dc600a186ae8028603c200a18476802860aa600a1850880286010200a1845f802860b2200a182f5802861aae00a1841581602010300110040c099c01030a110040c104c010300150040c242c0103000d0040c1054010301ab0040c015c010302650040c0064010301c30040c1e44010302470040c09a401030d090040c0fbc010306e30040c3574010303190040c0784010308ed0040c154c010305e50040c2c3c01030ba30040c355c0103011d0040c1604010306db0040c0c7c010307e10040c2dcc1911003581f7800d60dc60035818c800d6001a00358008800d6082a003580d5800d600ae00358132800d6153200358508800d60a46003582bf800d6137a00358129800d60f7600358631800d6191200358287800d6061e0035801a813fa00bb000d002ec004400bb0415002ec06ac00bb0057002ec099400bb0019002ec070c00bb001f002ec1e4400bb0269002ec078400bb08ed002ec154c00bb0815002ec0fd400bb0413002ec0174010303ef0040c10f4010300150040c0204014308e30050c16bc014304730050c1004014306a10050c0284015f043b0057c355c015f054f0057c10e4015f02530057c060c015f005b0057c3234083500a1800880286082600a181fd8028607fe00a182d78028608e600a18354802860e0a00a1835180286002a00a180068028600ae00a1813280286082a00a18134802861a1200a1840a8028607ea00a181f880286142200a1818f80286013e00a1803e80286008600a186448028612f200a1818c825ca013f05af004fc11cc013f0015004fc0fec013f03ff004fc0fc4013f082b004fc17b4013f0b79004fc182412e5008180088020608260081840a8020600ba008181f780206087a0081800a80206001a0081820a8020603560081802b8020604ca0081800c8020603860081800f802060f2200818134802061a12008180f08020611da008182a98020607ea008181f88020604ce0081854c802061422008183df80206131600818023802060872008182918020604a6008180c18020600b6008184978020612160081864680206098e0081852c802060836008180fd80206080200818024802060b8a008185c082ae200bb03fb002ec0ffc00bb000d002ec004400bb0415002ec06ac00bb0057002ec099400bb0019002ec070c00bb001f002ec1e4400bb0247002ec104c00bb0269002ec342400bb01e1002ec23b400bb0553002ec284400bb06e3002ec0174010308e30040c16bc010308bf0040c11cc010306950040c1a8c010306a10040c1a9c010305cf0040c2e8c010307d30040c0474010305ed0040c1b6c010305e50040c00a41b21) (ReplayFast.packedGroup 3 0x401000fc11cc003f08c3000fc16bc003f0407000fc0c84003f0c89000fc01f4003f0083000fc03bc003f05e5000fc186c003f0585000fc15cc003f0189000fc0c94003f0327000fc007c00bb05a904d24007e03c2001f812b8007e03ae001f828e8007e1086001f81308007e03d607248005c0044001702690005c015c001702650005c0034001704150005c06ac001700190005c0784001708ed0005c154c001704130005c099c0017001f0005c34240017005d0005c054c00170cef0005c35bc0017081d0005c002c014303f70050c050c0143057b0050c0fcc014305790050c3224014303ef0050c206c0143008b0050c1b6c01430a150050c2d1c17f5000b80068002e00ae000b81328002e0022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11000fc09a4003f0057000fc0994003f000d000fc1054003f01ab000fc0064003f01e1000fc23b4003f01c3000fc154c003f0413000fc099c003f0b55000fc2a64003f0a11000fc1b64003f0d09000fc26e4003f0791000fc1b8c003f06db000fc091c003f01b3000fc2124003f01af000fc2ec4003f0319000fc004c003f0d5d000fc106c003f) (ReplayFast.packedGroup 0 0xfc002c003f))))
def a13 : List (Nat × Nat) := [(5,0x3e01e20c002080f8060011), (7,0x3b51abcba011e04f02600a804f01f0080022004), (15,0x65d2e803c41800ae02080f8060011), (26,0x17e01e20ee06002b815009802c010407c030), (64,0x6b02fc15502200f106002a413a04101f00c005e011), (79,0x1da8cba5fa2e887142200f104e826009e03001780b4040011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x267000fc2844003f0577000fc00d4003f0af5000fc04ec003f0581000fc0c7c003f0d27000fc3224003f0b47000fc01f4003f0089000fc030c003f090b000fc0204003f0685000fc0294003f0473000fc1814003f009702df4001e0016000780088001e04d20007802b8001e04ca000780068001e082a000780d58001e0032000780f08001e11da000780e18001e0aa60007840a8001e07ea000781f88001e1852000782098001e14220007800f8001e009a0007857d8001e02a6000786778001e1a16000783fd8001e138e000786448001e00fa0007803f8001e010a000780438001e0116000780468001e0096000786848001e0f22000781238001e0366000784248001e035e000781248001e00b6000781f78001e08720007821d8001e0ea20007850b8001e07e60007821f8001e1b520007821b8001e060a000786328001e183200078003802860d8a00a1855c802861a0200a18001802860c3a00a1830c813fa000f0b550003c2844000f04010003c1a54000f06a70003c0184000f041b0003c16c4000f00130003c001c0143063d0050c16f4014305df0050c18741005005b80418016e00fe005b840a8016e138e005b820a8016e0826005b81338016e1532005b85088016e0db6005b83718016e0026005b86ae8016e0c36005b820d8016e0802005b84618016e0ae6005b860a8016e0652005b84de813fa0097007d0025c0fc400970b550025c1b640097063b0025c0fbc009704390025c10ec009700130025c30540097096f00304007e0016001f80088007e082a001f80068007e0032001f80e18007e03c2001f840a8007e07ea001f80d58007e0826001f802b8007e135e001f81328007e1532001f800f8012e07de004b821e8012e0096005b802d80286137200a183c880286036600a184248028600ba00a182918028610ca00a180fa8028603fe04c6802ec09a400bb0415002ec06ac00bb01e1002ec23b400bb01c3002ec2bd400bb01d3002ec0dd400bb0479002ec04ec00bb005d0050c0d04014305650050c0d140143034b0050c0f7c01430d830050c14b413cd005d820a8017604d2005d857a801760276005d80d58017603c2005d823c8017611da005d82a9801760386005d83de8017614e2005d80eb801761086005d80f5801760ea6005d82638017602ea0a58802dc015c00b70265002dc003400b70011002dc104c00b70415002dc205400b703f5002dc006400b7000b002dc007c00b703ef002dc10f400b7004b002dc005400b703f3002dc09a400b701ab002dc078400b708ed002dc154c00b701c3002dc1ef400b703f1002dc30a400b70b55002dc2a6400b70a11002dc016c00bb0473002ec25bc00bb05af002ec101c00bb0321002ec0174014306390050c0c6401430c890050c01f4014300890050c1824014305e50050c2c5401430d350050c12b401430a1d0050c057c014304370050c10fc01430b4905fa4017600ae005d813280176001a005d8008801760826005d820a80176102a005d81fa801760032005d800580176003e005d81f780176087a005d80258017600b6005d8239801760b5e005d8203801760642005d80e18017604d2005d82a98017603c2005d80d58017600ba00a1803e80286191e00a1821f802860e4e00a180f78363a00bb000b002ec003400bb0011002ec105400bb01ab002ec015c00bb0265002ec006400bb01c3002ec168400bb0abf002ec016c00bb0413002ec205400bb001f002ec0fbc00bb043d002ec005400bb0269002ec078400bb08ed002ec154c00bb07bd002ec0fd400bb0267002ec2a6400bb0a11002ec242c00bb005d0050c148c014300c70050c051c014307570050c2194014304cd0050c21bc014301b90050c0454014301ed0050c13a40143048f06bb401760016005d8006801760022005d820a801760356005d802b8017604ca005d800c801760386005d82d080176036e005d81bb8017604d2005d80f08017611da005d840a8017607ea005d8209801761532005d857a8017603a6005d823c801760276005d862e801760992005d80ca801761b06005d860e8017606ca005d80f58017601fa005d863d801760a5a09e6802dc015c00b70265002dc003400b70011002dc104c00b70415002dc205400b703f5002dc006400b7000b002dc007c00b703ef002dc10f400b7004b002dc005400b703f3002dc09a400b701ab002dc078400b708ed002dc154c00b701c3002dc1ef400b703f1002dc30a400b70267002dc2d5400b70a99002dc284400b70401002dc1a8400b706a7002dc355400b700eb002dc016c00bb0639002ec12b400bb0319002ec287400bb015f002ec062c00bb0437002ec10fc00bb0c89002ec349c00bb0bf7002ec01f400bb06d3002ec248c00bb0609002ec10bc00bb0439002ec17b400bb0769002ec355c00bb082b014a4016e0022005b83508016e102a005b800f8016e07de005b821e8016e07f6005b80058016e082a005b80068016e0032005b80e18016e04d2005b82a98016e03c2005b81fa8016e07e2005b80d58016e00ae005b81328016e16aa005b854c8016e19b2005b82d08016e0c76005b802e8016e00fa005b80208016e18c6005b80508016e0a46005b81298016a014308ed0050c11e401430d570050c095c014301950050c24cc0143043b0050c179c0845005d8008801760d42005d8200801760826005d840a80176003e005d81f780176087a005d800a8017607f6005d80058017604d2005d820a80176001a005d800c801760aa6005d80f08017607ea005d80d58017600ae005d8132801761532005d85088017600ba00a1829180286087200a180e8802860ce2041a802ec23b400bb0479002ec355c00bb0195002ec10ec00bb082b02114012e04d2004b80d58012e03c2004b84768012e0386004b82a98012e18d6004b864e8012e18d2004b81c38012e0096005d85d881e42009706b10025c1814009704730025c23cc009709db0025c0fc4009702690025c2d540097096f0025c3684009700430025c012c018d) (ReplayFast.packedGroup 3 0x780088001e04d20007802b8001e04ca000780068001e082a000780d58001e0032000780f08001e11da000780e18001e0aa6000782098001e16aa0007854c8001e1422000780058001e000e001f81fb8007e07e6001f81f78007e0db2001f86848007e1372001f83c88007e0dc6001f836d8007e048e001f818c8007e003e00358026800d619de003580a1800d6137a003582bc800d619120035803f8156a003f0011000fc104c003f0007000fc0fdc003f03f3000fc0fbc003f000b000fc1054003f000d000fc2d54003f06d9000fc26e4003f06db000fc004c003f0057000fc0994003f0269000fc3424003f06e3000fc0c64003f01ab000fc0064003f01c3000fc1e44003f0247000fc0784003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8150003c0fd4000f000d0003c1054000f01ab0003c09a4000f00570003c0994000f0a990003c0064000f01e10003c154c000f01c30003c23b4000f00070005c08d400170ac90005c333c001702070005c2354001704af0005c126400170b090005c302c001701530005c35bc001705950005c13040017092f0005c0e34001704c70005c0f040a51) (ReplayFast.packedGroup 0 0x3c0044000f))))
def a14 : List (Nat × Nat) := [(3,0xf1060010407c011), (46,0x197438a10007f83f01f20f107083201800ae054827812007e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb80298002e0062000b83ea8002e0872000b819d8002e039a06768004c0044001308150004c0fd4001303f10004c001c00130a990004c0034001300570004c0994001304130004c1054001302690004c2d54001306430004c34240013063f0004c0c64001306e90004c0fbc001303f30004c06ac00130c290004c099c00130a110004c0024001709b90005c19040017000b000bc078c002f004d000bc23b4002f0439000bc005c00330553000cc070c00330875000cc283c00330791000cc10dc0033048d000cc091c0033031d000cc006c00330c89000cc348c0033007f000cc020c00330085000cc022c0033065b000cc285400330313000cc1b4c003307ed051d4005e0016001780038005e1532001780088005e102a001781fa8005e07e2001785aa8005e0c860017820a8005e001a001780048005e1372001783208005e0dd2001781f78005e07e6001781fb8005e07f6001781ff8005e00ae001781328005e0826001781348005e1a120017831f8005e0632001782fb8005e07da0017857b8005e0356001784d78005e1422001782048005e1ae2001782d78005e12020017809a8005e08e60017813d8005e0d460017834a8005e063e0017844f8005e1b22001780418322200170a990005c2d54001700110005c2054001703f50005c0fc4001700070005c190c001704150005c0034001700090005c26e4001706e90005c0fbc001703f30005c0fdc001701ab0005c015c001709af0005c09940017043d0005c002c002f01e1000bc070c002f0791000bc06cc002f0849000bc2ec4002f005d000bc148c002f0865000bc07d4002f01ff02634002e000e000b854c8002e0022000b840a8002e07ea000b81f88002e16aa000b83218002e082a000b80068002e0012000b84dc8002e0c82000b82098002e002e000b83748002e07de000b81f98002e07ee000b81fd8002e07fe000b802b8002e04ca000b81348002e1a12000b831f8002e0356000b84d78002e1422000b82048002e051e000b82d78002e1202000b82398002e166a000b83518002e0d42000b83438002e0d52000b834a8002e10a6000b85268002e1b22000b802282cb2001300110004c2054001303f50004c0fc4001300070004c2a640013000d0004c015c001302650004c104c001304150004c09a400130b550004c190c00130d090004c18fc001303190004c1ba4001303ef0004c0fcc001303f70004c06ac00130c290004c099c00130a110004c0024001701e30005c23b40017000b000cc154c003301c3000cc0064003f0cef000fc3004003f0791000fc0474003f048d000fc10dc003f0247000fc1904003f001b000fc0c74003f0c89000fc348c003f007f000fc020c003f008b000fc2784003f055b000fc155c003f0a15000fc1994003f0023000fc1b4c003f02f7000fc1fb408c5000b80088002e04d2000b802b8002e04ca000b80068002e082a000b80d58002e0012000b80f18002e11da000b840a8002e07ea000b81f88002e000e000b854c8002e0826000b85aa8002e0c86000b86848002e0c7e000b818c8002e0dd2000b81f78002e07e6000b81fb8002e0bee000b81f68002e15ee000b81338002e135e000b85088002e0812000b84738002e1ae2000b82d78002e1202000b860b8002e026a000b82398002e04f2000b813d8002e0ea2000b83518002e0d0e000b818f8002e10ae000b86448002e1402000b80418002e010a000b80438002e0c82000b85248369a001300110004c2054001303f50004c0fc4001300070004c2a640013000d0004c015c001302650004c104c001304150004c09a400130b550004c190c00130d090004c18fc001303190004c1ba4001303ef0004c0fcc001303f70004c06ac00130c290004c099c001309af0004c28440013043d0004c002c001301e10004c154c001301c30004c1e44001302470004c00640013011d0004c1904001300170004c0024003f0473000fc1814003f089d000fc16bc003f08e3000fc011c003f0523000fc10e4003f0253000fc060c003f04c1000fc24bc003f09df000fc10dc003f031d000fc3224003f0083000fc0224003f07bb000fc167c003f02f3000fc1634003f009706c040026001a0009800880026082a000980d58002600ae00098132800261532000985aa80026102a000981fa8002607e200098003800260c86000983748002607de0009821e800260016000980e1800260f22000981238002604d2000982a98002603c200098209800261a120009831f800260632000981f98002607ee000986148002614220009820080026003e0009829180026087200098129800260306000984978002608360009825580026098e00098004800d60292003583dd800d6086e0035818e83222003f0a99000fc001c003f06e9000fc0fbc003f03f3000fc0fdc003f0011000fc1a54003f06a9000fc1a84003f06a3000fc2054003f03f5000fc0fc4003f000d000fc2d54003f0643000fc015c003f0415000fc10f4003f000b000fc0064003f011d000fc1904003f0269000fc154c003f03fb000fc0ffc003f0265000fc104c003f0d09000fc18fc003f0319000fc06ac003f0a11000fc011c003f0a6f000fc04ec003f08e3000fc10ec003f05af000fc2404003f0705000fc0c7c003f06bd000fc35d41911001981348006604ca001980d58006603c200198476800660386001982a980066174600198505800660d42001982d7811ca00170a990005c001c001706e90005c0fbc001703f30005c0fdc001703fb0005c0ffc001700110005c2054001703f50005c0fc40017000d0005c015c001702650005c104c001704150005c09a400170b550005c190c00170d090005c18fc001705f70005c0fb400170af70005c06ac001709af0005c2844001704090005c0a3c001702710005c09dc001705af0005c2404001706d30005c11cc00170b350005c1a8c001706a10005c1a1c001706a90005c1a54001708530005c22bc001708570005c293400170a010005c2cb4001706410005c01141b21) (ReplayFast.packedGroup 3 0xa306244001e00ae000781328001e16aa0007854c8001e1422000780068001e0022000781338001e04d2000782098001e18520007820a8001e102a000780d58001e07ea000781f88001e000e00098374800260bee000983218002607de000981f6800261a12000981f98002615ee0009831f8002607ee000980048002e046a000b83578002e1ae2000b846a8002e109e000b82a98002e0386000b82578002e040e000b83c88002e0306000b85858002e042e000b82b28002e0d42000b84568002e048e000b86778002e1802000b84aa8002e08e6000b83028002e113a000b82468002e1ade000b82d78002e0c82000b85a68002e13b2000b83428002e0036000b85f38002e0c4a000b833a8002e0056))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xba70006c1e44001b09770006c3184001b048f0006c0d54001b000b0006c2114001b09bb0006c0e64001b039b0006c1ac4001b01410006c0d740f45000b81c28002e02220b2a8004c001c001304770004c2054001304150004c09a4001300570004c26bc00130b550004c1b6400130c790004c0a84001303ef0004c019c001300630004c1a7c0013) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8150004c10540013023d0004c0994001303fb0004c1a84001307110004c1a1c00130c310004c0ffc001304050004c117400130abd0004c236c001308570004c0024001b) (ReplayFast.packedGroup 0 0x4c015c001309af0004c1024001305af0004c11cc001300070004c11dc0013))))))
def a15 : List (Nat × Nat) := [(3,0x78830008203e), (4,0x65d07f03e01e20d006002b8082011), (5,0xe284001fa0e106d82f817609d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f68008c0034002300070008c11dc002302690008c015c002302650008c1054002300090008c078c002308ed0008c2c9c00230011000dc11740037001b000fc0fdc003f08d3000fc05540ddd001b80048006e000e001b823b8006e082a001b80f18006e00ae001b85938006e04d2001b81328006e11da001b80068006e0022001b822e8006e11b6001b86348006e026a001b80268006e135e001b82048006e0b5e001b82398006e0802001b840a8006e07ea001b82098006e00e6001b80378006e16aa001b85088006e0d46001b83508006e0d0e001b85978006e1582001b86228006e1a22001b81298006e0eae001b80e88006e14ee001b820d8006e0db2001b814e8006e0ea209a28008c11dc0023023d0008c2d54002303ff0008c1ad4002305910008c0fec002303f70008c234c002303f30008c1bbc002304870008c0dec002303550008c0fbc0023048f0008c1b6400230c0f0008c28ac002309510008c1d940023039d0008c0e7c00230125038a4003600ae000d84d7800360812000d82d78003608e6000d854c80036001a00118374800460516001181f78004601f60011807c8004607e600118148800460526001181fb80046079200108006c0024001b00070006c11dc001b04150006c040c001b02690006c015c001b02650006c078c001b08ed0006c26bc001b04090006c16bc001b04730006c08cc001b006d0006c08f4001b0b550006c2a64001b0b270006c00340037004d000dc1c0400370c69000dc04d400370011000dc0fdc003703f3000dc0fbc003706d9000dc29dc00370385000dc005c00370847000dc1bf400370019000dc28bc00370d73000dc15b400370343000dc341c003708dd000dc25b40345001981c280066091e0019808380066112e00198422800660376074c800bc0e14002f0581000bc15fc002f0409000bc16bc002f0473000bc1054002f0413000bc09a4002f0267000bc0e2c002f0391000bc0e54002f0959000bc1ddc002f0177000bc036c002f0d07000bc136c002f089b000bc256c002f08f5000bc26f4002f0257000bc13ac002f05cf000bc08740bb90011800480046000e0011823b80046082a001180818004604d20011802b8004604ca001180f18004611da0011811e80046153200118350800460d0e0011856e8004615de001184238004609be0011853b80046070a00118089800460d62001183ab80046097a001186888004607ae001184b68004603aa0011842c8004610860011802a80046135a08448006c015c001b09af0006c1024001b05af0006c11cc001b00070006c11dc001b04150006c0024001b01e30006c08cc001b04130006c09a4001b02670006c01b4001b00730006c01bc001b023d0006c096c001b0b550006c2a64001b0a110006c236c001b0adb0006c1174001b09050006c0fdc001b0bdd0006c163c001b06890006c1aac001b06b50006c1644001b06b70006c0fcc001b057f0006c211c001b08990006c0fbc001b01170006c1bf4001b00950006c0084001b00330006c0104001b02230006c0424001b09030006c173c001b06e30006c26f4001b07c70006c1384001b04fb0006c08ac001b03130006c1214001b0d3f0006c1f2c001b012f0006c0ce4001b00e30006c026c001b04930006c0b54001b091d0006c1c740899000980038002608ee0009820a8002608260009813480026047a0009802b8002604ca000980048003603c2000d8006800460d4a001181d9800460762001184768004608ba0011832580046033a001185cb800460956001185688004616a6001180f7800460e22001181fb819f2001b00070006c11dc001b04150006c0024001b01e10006c09a4001b023d0006c015c001b02650006c0044001b0bb30006c0034002f0127000bc1174002f069d000bc1ad40ed50011800480046000e0011823b80046102a0011820a8004600ae001184bb8004618c2001185228055a001b00070006c11dc001b04150006c0024001b01e10006c09a4001b023d0006c015c001b02650006c071c001b0bb30006c2e5c001b04ab0006c049c001b0ad10006c07bc0d39000980038002608ee0009840a8002607ea000981f880026082a0009802b8002600e6000984d78002616aa0009854c800260812000982d78002608e600098004800360dd2000d83218003618b2000d813e800361202000d81f780036166a000d85d38003607e6000d834f800361892000d81fb800360d42015a8004c015c001309af0004c1024001305af0004c11cc001300070004c11dc001304150004c09a40013023d0004c0994001300090006c06ac001b01a90006c069c001b0b270006c1ac4001b09610006c0fdc001b0a290006c1174001b06ed0006c15dc001b067d0006c121c001b03550006c1d7c001b08db0006c019c001b036f0006c1944001b0c430006c126c1089000980038002608ee000981348002600ae00098132800260012000d8380800360dae000d8006800461732001180088005e07ee001785148005e0dda001782bb8005e0cfa001782b68005e00ce0017832882112002300570008c0994002300090008c1c04002306d70008c0034002307a30008c001c002304770008c09a400230b990008c26bc002304090008c16bc002304730008c2054002304150008c01cc00230a990008c1a84002307110008c1d5c002308530008c344400230d790008c1a74002300d904bb400360012000d812f80036000e000d823b80036102a000d820a8003600ae000d803980036135e000d85aa8003608de000d836c800360dd6000d81508003615ee000d81f780036166a000d834f800361892000d842982c72001300570004c26bc001304090004c16bc001304730004c001c001304770004c1054001302690004c08f400130b550004c0024001b03f70006c28a4001b03f30006c1bb4001b05770006c19f4001b04870006c0fbc001b00670006c1b64001b0ba70006c0de4001b010f0006c1514001b08db0006c28fc001b045d0006c2e44001b06a50006c16440145) (ReplayFast.packedGroup 3 0x90001c078c000708150001c0fd4000703f10001c104c000702670001c01b4000700730001c01bc0007023d0001c2d5400070a110001c1a8c00070c310001c33ac000706a10001c1a9c00070b1f0001c04c4000704050001c2b0c000706390001c1b64000706eb0001c0a740007029f0001c2af4000700030008c1f84002307510008c173c002307cb0008c00cc002300410008c094c0023050d0008c151c0023022b0008c2a440023022f024240036000e000d823b8003604d2000d802b8003604ca000d820a800360012000d80f18003611da000d840a8003607ea000d81f880036135e000d854c80036001a001180088006e0dd2001b83208006e07de001b80328006e07e6001b81418006e165e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x570001c26bc000702650001c2d5400070a990001c040c000701c50001c11fc000700110001c1b64000702730001c0fbc00070003000dc0fdc07e5001180e280046023a001182e980046116a04e48001c0034000700570001c0994000700070001c11dc000702690001c1054000701c50001c11fc000709af0001c1024000705af0001c11cc0007) (ReplayFast.packedGroup 0 0x1c0034000700090001c001c000704770001c1054000702690001c08f40007))))
def a16 : List (Nat × Nat) := [(1,0x1fc0f1068030013e041), (4,0x78830015c041), (6,0x1fc0f10700340180041), (11,0xbf01c508003f81fa0f407003541980c005602a013e09d04801f8078011), (12,0x1c508003f41f20f1072035017c0b7057827c13a097)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1985a183112002f0003000bc001c002f0477000bc1054002f0009000bc078c002f0269000bc08f4002f0057000bc0994002f0017000cc06ac00330553000cc23b400330a2d06b74005e000e0017823b8005e082a001780048005e03c60017811e8005e00ae001781328005e0006001780e38005e0956001782548005e0466001782098005e04d2001781338005e16aa001780068005e15da001781fb8005e0dfa001780088005e0742001783528005e11da001780bd8005e08ba001780cc8005e108a001786b68005e074a06548008c11dc00230aed0008c071c002302650008c049c00230d6d0008c117400230a2f0008c1ad4154d000d800180036000e000d823b80036082a000d80048003603c6000d81348003604ce000d811e8003600ae000d8239800360bea000d846c800360b5e000d807c800361aa604068001c001c000704770001c1054000702690001c08f4000700570001c26bc000702650001c2d54000704090001c16bc000704730001c000c001b01ab0006c06a4001b01a70006c1ac4001b09610006c0fdc001b045d0006c0fcc001b08db0006c237c001b03ef0006c0f24001b06d90006c0034002308d30008c1bbc00230c430008c15b40023048f0008c0dbc00230c910008c126c1089000d80038003608ee000d820a800360006000d80d58003600ae000d80d480036034e000d84b08003608ba000d846f8003616aa000d84d7800360812000d82d78003608e6000d83588003607ee000d81f98003607de000d836c80036070a000d846d800360792000d80048003604d2000d81338003617ba000d8209800360332000d80cf80036033a000d81198003600da000d811e8003604ca000d854c800360dfa000d8006800460022001781d78005e02fa0017839b8005e101e0017845d8005e03760017808c8005e0a56001780898005e108a001784a48005e020a07648008c2a64002300570008c0994002309af0008c001c002304770008c01b4002304150008c000c002301ab0008c069c002300090008c09a4002302670008c1024002305af0008c11cc002301a90008c1ac400230bdd0008c0fdc002303f30008c25840023045d0008c237c002308db0008c0f2400230b550008c0fbc002306d90008c0034002304130008c0674002302330008c08f4002306fd0008c006400230a2f0008c310c0023056d0008c13d4002308450008c210c002301f10008c0e6c1045000d81f7800360dd2000d8134800360722000d82418005a000700570001c26bc000704090001c16bc000704730001c001c000704770001c1054000700090001c078c000708150001c0fd4000703f10001c09a40007023d0001c099400070b550001c2a64000708ed0001c0034000700030008c0044004706e90011c190c004706410011c0fbc004700650011c01a4004703f30011c0a0c0047048d0011c0fdc004706a10011c1a1c0047085705fe4004600060011800680046000e0011823b8004604d20011802b8004604ca0011820a800460012001180f18004611da001184d7800460812001182d78004608e6001182098004604ce001180398004600de0011811e8004616aa0011854c800461422001180088008e07ee002385ee8008e11a6002381f98008e0dde002382438008e1652002381f78008e0afe002382478008e184e0023836c8008e0db6002386848008e0026002383718008e137a0023800d8008e10ae002386078008e0f220023824c8008e0692002385868008e048e0023859d8008e0eba002382608008e125e002384d98008e07360023811581c5200370379000dc121c00370355000dc28ac00370415000dc09a400370267000dc099400370a99000dc0e54003706b5000dc256400370179000dc117400370765000dc127c003705e1000dc049400370567000dc2af400370873000dc051410190011800180046001a001180038004608ee001181348004600ae0011813280046082a001180048004603c60011847680046135e00118204800460b5e0011823980046102a001181fa800460826001180368004600e60011803780046047a00118508800460d46001186188004619d600118350800460d0e0011856080046080a001185618004610ae0011855e800460022001b83a88006e0876001b821c8006e00c2001b80208006e0036002383c88008e003e0023811f8008e1346002381c38008e04a60546800fc1004003f0269000fc106c003f05ed000fc060c003f070f000fc095c0cc5001b802b8006e135e001b82048006e0b5e001b82398006e000e001b823b8006e0826001b80398006e082a001b81348006e0012001b81328006e0d0e001b83508006e1586001b840a8006e07ea001b80088006e0872001b80018006e0d46001b85608006e047a001b86758006e0876001b80308006e0066001b83a88006e07de001b86188006e080a001b855e8006e001a001b842b8006e03c6001b84768006e0802001b81f88006e16aa001b854c8006e0c76001b80328006e00d2001b85998006e054a001b81518006e095a001b858e8006e1956001b83c58106a002300570008c001c002304770008c26bc002304090008c16bc002304730008c30c4002304050008c2af4002303fb0008c0ffc002305b50008c1054002302690008c0024002302650008c1a1c002306a10008c2b0c002304130008c000c002306a30008c2b040023023d0008c33ac0023000d0008c093c002301e30008c23b40023006d0008c01cc00230b550008c2a6400230a110008c1b64002306db0008c2fe4002308bf0008c1b5400230d090008c01a40023046d0008c00440037079d000dc29dc00370d3b0358400460812001182d78004608e6001183438004610ae001183c880046048e001181fd8004607fe00118353800460d5200118350800460022001b81608006e059e001b83a08006e1a52001b83e88006e0606001b80208006e01aa001b82f68006e0e3a05c88008c215c002307910008c002c00230c0f0008c26ec002302df0008c1f440575) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x30006c001c001b04770006c1054001b00090006c078c001b04130006c09a4001b00570006c0994001b00190006c23b4001b019d0006c0034004707110011c0fdc004708d30011c33240ddd0019800b800660006001980038006608ee0019820a8006600ae0019800c8008e07ee002384698008e02ae06ee800cc000c00330007000cc11dc00330415000cc0024003301e3000cc08f400330057000cc0994003303fb000cc0ffc0033045d000cc00640047084d0011c1ee4004707bd056840066002e0019800180066000e0019823b80066082a0019813480066047a0019802b80066135e00198132800660726001983438006608e6001982fa8006611b2001982d78006601f20019854680066080e) (ReplayFast.packedGroup 2 0x3c03d4000f05f50003c000c000f055f0003c083c000f0d1503b04000e00ae000381328000e000e0003811e8000e08ee000381348000e082a000380048000e03c60003800180036002e000d8006800660356001982a98006611da00198516800660ed60c448006c005c001b))))
def a17 : List (Nat × Nat) := [(1,0x3c4180041), (3,0x1ac428210107883800fe06402a010407c03c), (8,0x1ac01fe0ee072038019e0af04f820408203f), (13,0x7141fc0e407083541800be05d82dc15e0ac04e8204082011), (15,0xd6065d0e284b01fa0f1070836415e04801e00b4052011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5780018015e0abe005784658015e041e005782398015e0b5e005782038015e04260057820b8015e04b60057837a8015e0bea005781328015e17720057842e8015e1532005785aa8015e0ec6005781fc8015e07ea005781f88015e183e005783218015e02ce005780b88015e02d2005780b78015e04d2005782438015e16520057837c8015e1882005780188015e091a005780708015e0096005782b28015e068e005781a48255a0097033f0025c0c6c009700c10025c2a6400970b550025c1d8c009703f90025c0fd4009703f10025c190c0097055f0025c099c00970a110025c29b40097021f0025c25ac0097063f0025c02d4009708bd0025c24fc08c100318604833b2004702650011c307c00470a990011c000c004707630011c0fe4004703f50011c0fc4004706410011c1ba4004703ef0011c0fcc004703f70011c2ee4004701710011c083c004702130011c001c004709290011c157c004706a90011c3334004706a30011c1a54004709210011c005c004700230018c10dc006300310025c1234009700350025c105c009707dd0203400d6153200358374800d607de003581f9800d607ee003581fd800d607fe00358606800d601e6001c8018c2a64006302650018c307c006306e90018c0fbc006303f30018c0fdc006300030018c157c006306950018c2ee400630ccd0018c1aa4006306a10018c0fec006303ff0018c2d54006307630018c0fe4006303f50018c0fc4006306430018c083c006302130018c284400630ced0018c295c006304390018c087c0063096b0018c18fc0063002b0018c105c006304070018c0cfc006300ed0018c22f400630031001ac29cc006b05bb001ac03cc0b3d00318133800c60d2e003183ed800c6102e05ec8015c0fec005703ff0015c1174005705af0015c3034005700f7053f4008e04ca002385dc8008e15320023860f8008e0dd2002381f78008e07e6002381fb8008e0006002382af8008e199a002383548008e0d420023842e8008e0ec6002381fc8008e07ea002381f88008e0c82002381fd8008e07fe002385aa8008e0c86002380b38008e041e002380b78008e0426002384948008e1422002385368008e090e002385948008e043e002384b58008e0c7e002386708008e0032002386768008e091a0023832c8008e0192002380798008e1706002384388008e17d20023822d8008e082e0023864d8295200330a99000cc1ba4003303ef000cc0fcc003303f7000cc1d8c003303f9000cc0fd40033055f000cc310400330b69000cc297c1b610017854c8005e0dd2001781f78005e07e6001781fb8005e0abe0017834a8005e0d46001783438005e07f6001781ff8005e16aa001783b18005e07f2001781fa8005e07e2001783218005e0812001781458005e1662001782d78005e1202001780648005e1446001780128005e003a0017831f8005e091a0017867c80a0a001b0a990006c0994001b0c1f0006c1ba4001b03ef0006c0fcc001b03f70006c000c001b020f0006c05bc001b02130006c157c001b02690006c099c001b025b0006c2844001b09710006c0024001b03d90006c0f6c001b017b0006c1a6c001b07110006c0964001b04730006c17d4001b06f50006c3664001b05af0006c02f4001b0a890006c03dc001b0a690203400260006000982af8002612e20009854c8002604ca0009860f800260dd2000981f78002607e6000981fb8002616aa000983b18002607f2000981fa8002607e200098321800261772000980b880026041e0009810980026000e000984948002604d20009812d8002614220009842e800260012000d8239800360bea000d837a800360b5e000d805e80036082e000d8203800360636000d868a80036190a000d86398003615fe000d811680036197e000d824680036123e000d82b2800360932000d81a3800360c9e000d8364800360e7a027e8004c099400130bb90004c2174001300030004c157c001309710004c2a6400130c1f0004c1ba4001303ef0004c0fcc001303f70004c0fec001303ff0004c2d54001307630004c0fe4001303f50004c0fc4001306430004c059c001301710004c083c0013016f0004c09a400130a110004c31f4001306a10004c1a1c001306a90004c1a5400130cd30004c27a4001307c50004c1dc4001304390004c1d440013043b0004c33ec00130a570004c0c5c0013063f0004c123400130b690004c021c001300d10004c03d400130b310004c30841705000780018001e0ec6000781fc8001e07ea000781f88001e0abe000781348001e04ce000785aa8001e1532000781368001e11d6000784b88001e1196000785dc8001e183e000783748001e0c86000783208001e07de000781f98001e07ee000786668001e08e6000782d78001e0812000780358001e000e0009809180026042a0009851c82ed2000f00030003c157c000f02690003c099c000f026d0003c25c4000f0a990003c1d8c000f03f90003c0fd4000f03f10003c23ac000f0c1f0003c1904000f006b0003c2ee4000f06e90003c0fbc000f03f30003c0fdc000f0ccd0003c11cc000f05af0003c078c000f09750003c04e4000f08cb0003c25fc000f0a110003c17d4000f00c10003c0024000f02430003c06a4000f01a70003c2e6c000f08f30003c2554000f00070006c1554001b0be30006c3214001b00d10006c2e4c1741000782fa8001e08e6000782d78001e0006000781098001e000e000d864a8105a001300030004c157c001302690004c099c0013026d0004c25c400130a990004c1d8c001303f90004c0fd4001303f10004c23ac00130c1f0004c190400130bb90004c1ba4001303ef0004c0fcc001303f70004c3334001305f50004c03040013006b0004c11cc001305af0004c078c001309750004c04e4001308cb0004c28440013069b0004c2f8c00130c850004c0344001300ef0004c2f540013067f0004c024c001300070004c269c00130b1b0004c095c001304390004c34840013043b0004c077c00130bf10004c1754080d) (ReplayFast.packedGroup 3 0xda5002bc03dc14c9002381328008e183e0023854c8008e0006002383b18008e07f2002381fa8008e07e2002383208008e0dd2002381f78008e07e6002385aa8008e0c86002385dc8008e02ce002380b88008e041e002380b48008e0426002380038008e1252002382af8008e04d20023812d8008e10ba002380118015e08e6005782fa8015e0dea005782d78015e082e005782038015e06360057868a8015e190a005784658015e00ae005b864b8016e086e005b80768016e00b60063843c8018e10f60c40802dc0cfc00b700c1002dc2a6400b70b55002dc1d8c00b703f9002dc0fd400b703f1002dc190c00b7055f002dc099c00b70a11002dc087c00b7096b002dc18fc00b708bd002dc24fc0c4d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3ff0006c000c001b020f0006c05bc001b02130006c001c001b07630006c0fe4001b03f50006c0fc4001b055f0006c09a4001b02670006c096c001b0a110006c003400af0641002bc008c00af0251002bc0f6400af03db002bc201400af017b002bc1a6c00af0711002bc202c00af093d002bc276400af0259002bc17d400af06f5002bc366400af) (ReplayFast.packedGroup 1 0x1b0a990006c0994001b0c1f0006c1ba4001b03ef0006c0fcc001b03f70006c0fec001b))))
def a18 : List (Nat × Nat) := [(3,0x7f03c419e041), (4,0x8083f81e20e4070027c08203e), (6,0x4041fc0f1070034008203e), (11,0xd600fe07e03801820a004001f80bc04f02080f803e010), (12,0x1ac01f80f807003041580a8040013c08203e01e00e003e010), (17,0x8083f81e20e4070027808203e), (21,0x76a32e87141c008003f81900a804f01f00ec040019), (24,0x78839018a0c105b82c015e0a9), (26,0x76a04001fc0c805e02a013c08203e01d807c020004), (37,0x1ac41dc0e406082ec1600af04202000fe07d03c81d80c204f02080f803e010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f86c58206200db03ff0036c2e4c00db09c90036c108c00db024b0501401ae1532006b8508801ae0106006b8046801ae07d2006b835f801ae0e86006b836981fb200cf07630033c0fe400cf03f50033c10e400cf03170033c0fbc00cf03f30033c0fdc00cf055f0033c1a5400cf06a90033c1a1c00cf03fb0033c0ffc00cf02670033c284400cf043b0033c310400cf0d210033c2da400cf0d1d0033c17b400cf00d10033c03d400cf0ad703f54018e0006006382af8018e17720063854c8018e183e006383748018e07de006381f98018e07ee006386668018e0d2e006383508018e16aa006383b18018e07f2006381fa8018e07e2006383218018e1422006381ea8018e14ae006380a68018e043e006384b58018e112e0063831f8018e04aa006385f98018e01920063807b8018e0c52006382cc8018e0c36006382d58250200b70003002dc157c00b70a99002dc307c00b706e9002dc0fbc00b703f3002dc0fdc00b706a1002dc2ee400b70139002dc001c00b70269002dc208400b7003105f74015e17720057854c8015e183e005783748015e07de005781f98015e07ee005780018015e0abe005786668015e0d42005783b18015e07f2005781fa8015e07e2005783208015e16aa005783218015e06fa0057842e8015e0272005785088015e0296005782438015e1652005785368015e09160057810f8015e0c7e005786708015e17e6005780688015e0192005786428015e0cb2005786ce8310200330003000cc157c00330bb9000cc2a6400330c1f000cc1ba4003303ef000cc0fcc003303f7000cc333400330697000cc04e4003306a9000cc1a8c00330695000cc008c00330407000cc1a8400330763000cc0fe4003303f5000cc099c00330a11000cc105c00330019002bc10dc00af00ed002bc1f7400af07db002bc123400af05ed002bc294400af0ced002bc03a400af0543021c40066063600198001800660abe001985dc8006615320019860f800660dd2001981f78006607e6001981fb80066199a0019834b8006616aa001983b18006607f2001981fa8006607e2001983218006610ba0019809c8006604d2001980a580066090e001985948006609160019800c8015e0c7e005780188015e092a048c801ac000c006b0009001ac2ee4006b0c1f001ac04e4006b0a99001ac1d8c006b03f9001ac0fd4006b03f1001ac0034006b0641001ac1ba4006b03ef001ac0fcc006b03f7001ac157c006b06a9001ac3334006b06a3001ac1a54006b0007001ac2484006b0017001ac008c006b0687001ac1a84006b03fb001ac0ffc006b085d001ac24a4006b0269001ac2844006b0d49001ac352c006b0417001ac0c6c006b0035002bc263c00af0057002dc0a0400b7089f002dc2aa400b70beb002dc03cc00b70c85002dc0fa400b70c41002dc00c409190057854c8015e0dd2005781f78015e07e6005781fb8015e07f6005781ff8015e08ba0057821a8015e0f2a005784288015e08b6005783b18015e07f2005781fa8015e07e2005784c78015e0636005785aa8015e0c86005781be8015e1422005780a58015e14da005782458015e043e0057831f8015e17d6005786428015e14ce005786208015e01e60057832c83672006b031b001ac000c006b0763001ac0fe4006b03f5001ac2a64006b0c1f001ac1ba4006b03ef001ac0fcc006b03f7001ac157c006b0687001ac09a4006b06a1001ac2ee4006b085d001ac3524006b043b001ac1004006b0b55001ac0fc4006b0643001ac0df4006b0139001ac099c006b0a11001ac2a94006b08c9001ac3484006b0d7b021c4008e1532002383748008e07de002381f98008e07ee002381fd8008e07fe0023822e8008e16aa002383b18008e07f2002381fa8008e07e2002383218008e0abe002385088008e0b5e002384808008e006a0023821a8008e086e002380a58008e09160023831f8008e144600238064829fa002f0003000bc157c002f0c1f000bc2a64002f0763000bc0fe4002f03f5000bc0fc4002f000d000bc1904002f06e9000bc0fbc002f03f3000bc0fdc002f0007000bc2484002f0695000bc1a8c002f0bb9000bc3334002f0687000bc1a84002f0401000bc0fec002f03ff000bc0024002f0b55000bc1024002f028b000bc16bc002f0901000bc36c4002f0023000bc005c00af0b31002bc245c00af00c905114008e15320023860f8008e0dd2002381f78008e07e6002381fb8008e0006002385aa8008e0ec6002381fc8008e07ea002381f88008e0c86002381be8008e17720023842e8008e0272002380038008e1252002382af8008e04d2002385088008e1a92002386a58008e05220023818d8008e192a002384648008e1af60c408006c2a64001b0c1f0006c1ba4001b03ef0006c0fcc001b03f70006c0fec001b03ff0006c000c001b0b550006c1d8c001b03f90006c0fd4001b03f10006c190c001b037d0006c2ee4001b01390006c0024001b00070006c157c001b0a110006c0544001b0acf0006c25c4001b011b0006c05cc001b063f0006c336c001b03710006c0dac001b03730006c10e4001b0c730006c1234001b0b690006c0344001b00e70006c03d4001b0b830006c16bc001b04090006c105c001b08110006c21c4001b00e10006c2604001b05f30006c116c0a1500098003800260006000983b18002607f2000981fa8002607e2000982af8002604d20009812d800261532000985088002604ca000981098002602de000981078002617720009860f800260dd2000982fb8002607de000981f68002607e60009857b8002607ee000981fd8002607fe0009800480036129e000d84ae800360dea000d8204800360516000d8492800360522000d8143800361662000d8343800360e22000d834a800360b5e000d82ce8003601d2000d842e8003617be000d83208003600ca000d80348003617e2000d8246800360876000d867680036167204388004c000c0013016f0004c001c0013055f0004c2a640013000d0004c079400130d190004c00240045) (ReplayFast.packedGroup 3 0x5b86768016e1942005b830d8016e1882005b82dd8016e0b3e0bf0800cc000c00330009000cc2ee400330c1f000cc04e400330a99000cc1d8c003303f9000cc0fd4003303f1000cc003400330641000cc1ba4003303ef000cc0fcc003303f7000cc157c003306a9000cc3334003306a3000cc1a5400330007000cc248400330017000cc008c00330035000cc101c003303fb000cc2d5400330643000cc24a400330269000cc099c00330a11000cc1a5c00330019002dc015c00b70437002dc03b400b7005b0031c018c00cf048d0033c019c00db006f0036c2fcc00db063f0036c245c00db034d0036401be01da006f81fd801be07fe006f8494801be01ee006f8067801be10e2006f824b801be19fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17809c8005e0012001780038005e1252001782af8005e04d2001785088005e0d42001783438005e0d52001786668005e0d460017834a8005e12420017800b8006600460019801a80066080e0019800c8016e14e6005b84c78016e01ea005b80798016e113e005b83898016e0a0e005b81118016e044a005b838c8016e0e56005b82468016e0c7e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1783b18005e07f2001781fa8005e07e2001780068005e0c82001783748005e07de001781f98005e07ee001781fd8005e07fe001785aa8005e0c86001785dc8005e10ba) (ReplayFast.packedGroup 0 0x5e183e0017854c8005e0006))))))
def a19 : List (Nat × Nat) := [(4,0x10107f03c41c0041), (6,0x7f03c41c80e004f820008203e), (11,0x35803f81e20e4070020008203e), (43,0x6b008003c41c80bb04f02000fa06102f010407c03c), (53,0xba414105d01e80bc04f02080f807803b01b807c020004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x518239801460006005182af8014611d60051803d801460012005180038014604ce005185aa8014614220051807c8014601620051800b8014606e6005180118014611be0051816e801460c8a005181558014608ba0051800a80146080a0051857c801460236005182c7801460d1200518618801460b0e005185668014613320051856980146146e005182bd80146058e0051809f81b2a004700030011c0dcc0047000d0011c26bc004704090011c16bc004704730011c157c004708eb0011c01e40047007b0011c0024004702690011c099c00470b550011c0dfc00470c530011c0f24004708910011c0064004700230028c00ec00a303f70028c0fcc00a305770028c0fbc00a3057f0028c005400a306d90028c1dd400a30d050028c2f5c00a30a770028c053c00a300330028c010c00a300510031c218c00c70d950031c27c400c708a70031c0964195d003b8134800ee18a6003b8350800ee1a6e003b8634800ee18be003b865881ac2004700030011c157c004702690011c0024004700190011c0dcc0047037f0011c314c004708910011c0034004709af0011c1024004708eb0011c01e40047007b0011c001c004709290011c099c00470b550011c04f400470023001dc0fdc007703f3001dc15dc007703ef001dc16040077057f001dc0054007706d9001dc341400770303001dc2f5c00770a77001dc1a3c00770033001dc010400770043001dc158c00770723001dc209c00770583001dc0cdc1b09002380018008e02c6002380b68008e06e6002381bf8008e0abe002381348008e18a6002384488008e0792002384d78008e0812002382d78008e08e6002382008008e11d6002380038008e0d42002386188008e1a6e002380178008e0e760023829a8008e0732002384228008e006a00238011800ee077a003b84e281372004703c90011c12dc00470d110011c0774004709a10011400d6074e003581d58130a004703cd0011c1d1c0a4d001986298006606e6001980e980066027e001984eb800661a6e0019856580066107a04b2800bc157c002f08eb000bc02c4002f00fb000bc26bc002f0409000bc16bc002f0473000bc01ec002f0267000bc2844002f08db000bc0b6c002f079d000bc1174002f0015000bc1014002f0af9000bc163c002f0689000bc30c4002f0587000bc0fdc002f060f000bc0fcc002f0999000bc28dc002f0827000bc2464002f003b000bc24340ff1000d800480036000e000d8494800360006000d83b18003607f2000d81fa8003607e2000d82af8003604d2000d81338003616aa000d854c800361422000d85dc80036183e000d809c8003610ba000d8374800360c86000d81f78003607e6000d80068005e0c820017800b8006608e60019844e800660bea001982d78006608120019806080066003200238011800d6080e0035801a8018e082e006380188018e0096006385f88018e00b6006384328018e095e006381218018e173e006383358018e01ee006380788018e0f620d4c802dc04e400b7012b002dc076400b707fd002dc269c00b706bb002dc04040949004b83b18012e07f2004b81fa8012e0872004b818b8012e07de004b81f98012e07ee004b82af8012e04ce004b85088012e0876004b86208012e0ea2004b86428012e1b52004b80418012e010a004b80438369a006300030018c0dcc0063085d0018c04e4006300090018c001c0063055f0018c09a400630a990018c32dc006308210018c1544006301d30018c00c4009703df0025c12bc0097072f0025c129400970365034c400d608e6003582d7800d617720035860f800d60006003583b1800d607f2003581fa800d607e20035854c800d6113a003582fa800d60c8200358060800d6003200358011800d6080e00358374800d607de003581f9800d616aa00358321800d610ba0035809c800d61252003582af800d604d200358133800d6142200358025800d6006a005b85f88016e01da005b802d8018e091a006380a68018e09160063831f8018e016a006383138018e19e20063806f824fa009704730025c16bc00970bb90025c307c009700030025c1d8c009703f90025c0fd4009703f10025c2a640097089d0025c17d4009706410025c0304009700190025c008c009704070025c1ba4009703ef0025c0fcc00970b550025c190c0097037d0025c2174009701390025c157c009702690025c099c009703710025c00c40097048d0025c03840097005b0025c10dc0097014b0025c012c00c701730031c244400c705650031c126400c704a5068d4016e01c2005b819f8016e13ee005b838f8016e0166093e8011c2a64004700030011c1d8c004703f90011c0fd4004703f10011c1904004700c10011c2d54004706430011c1ba40047085d0011c24a40047055f0011c09a400470d510011c105c00470023002dc00d400b701df002dc315c00b70caf002dc1294134d003583b1800d607f2003581fa800d608720035818d800d607de003581f9800d607ee003582af800d604ce00358508800d6087600358620800d60ea20035864a800d61b5200358041800d6010a003580438369a00470a990011c000c004707630011c0fe4004703f50011c0fc4004706410011c2d54004706430011c2174004701390011c157c004702690011c208400470d130011c0dc4004700310011c090c0047048d0011c12540047063f0011c245c00470ae10011c281c004706f90011c0e1c0047019305bb4006608e6001982d7800660bea0019854c80066183e001983748006607de001981f98006607ee001985dc80066125200198001800660ec6001981fc800660abe00198134800661422001985458006618a20019846580066118e001981e9800660932001985f180066190a00198068800660032002382038008e1a2a0023805b8008e050a002384e180f4200330a99000cc307c003306e9000cc2ee40033085d000cc000c00330763000cc0fe4003303f5000cc157c00330269000cc099c00330d49000cc35ec0033043b000cc34840871) (ReplayFast.packedGroup 4 0x47000d0011c26bc004704090011c16bc004700030011c157c004708eb0011c01e40047007b0011c2d5400470a110011c0054004700510011c0934004700230033c10d400cf06df0033c23ec00cf02a70033c0b6400cf045d0033c267400cf037d0033c0ffc00cf058f0033c1a2400cf06b70033c330c00cf03fb0033c15c400cf057b0033c0fdc00cf04590033c0fcc00cf00670036c08c400db09190036c00fc00db004305eb400fe0c56003f8413800fe007e058a8033c102400cf05af0033c10d400cf045d0033c0ffc00cf03fb0033c1b7c00cf02d30033c1b0c00cf004305e54008e00a2002380018008e001a0023800a8008e0abe002384758008e01620023805c8008e0176002383608008e11be002380118236a00a300030028c003400a300150028c157c00a308eb0028c26bc00a300790028c01ec00a300070028c014400c5001584d7800560812001582d78005608e6001582af8005611d60015803d8005614220015815880056056e0015836d800560dce0015800a8019e07de006784e68019e1396006781f98019e0566006780218019e164603f68031c102400c705af0031c157c00c702670031c284400c704350031c1b7c00c708fb0031c0b6400c7045d0031c267400c703ff0031c163c00c706890031c1adc00c703fb0031c15c400c703f70031c116400c703f30031c266400c70d8d0031c29e400c700ab0031c2f5c12310051800680146135e00518204801460b5e))
def a20 : List (Nat × Nat) := [(6,0x3f81e20e4070020008203e), (10,0xfe06082b813c08102080f803c011), (11,0xfe07c03901c00ce06082b810206102f010407c011), (12,0x10007f03f41f20f107203141820a9), (17,0xfe07883901c00ae02080f803c011), (24,0xfe07e03e41e20e407002bc152041), (26,0x2000fd07a036c17809b), (29,0x6b032e87141fa0f907883901820b0), (31,0x1d00aa812e07001b80c806002780f8076030017804401c004), (37,0x2e895501820ac05402000bc04f02080f807801f), (45,0x8003c41dc0eb070033818a0c105782b413a090), (49,0x3f81c80e0067030415c07e030017809e04101f00e0060011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1783538005e0d46001783438005e07f60017861b8005e00120017810a8005e0ec6001781fc8005e07ea001785aa8005e1422001781bf8005e1946001784a28005e08460017836c8005e0dd6001781508005e16fa0017845b835f2002b0bb9000ac26bc002b0409000ac16bc002b0473000ac0bbc002b0003000ac157c002b08eb000ac30dc002b0009000ac0854002b0007000ac09a4002b0b55000ac2844002b0015000bc1b3c002f08a9000bc047c002f000d000bc0fdc002f03f3000bc15dc002f03ef000bc1b64002f0b03000bc339c002f037d000bc22cc002f0ca9000bc3414002f0961000bc0e1c002f08f5000bc15ec002f093b000bc1a2c002f0707000bc010c002f05e5000bc182405c9000d859b80036080a0c308004c001c001309290004c000c001307630004c0fe4001303f50004c0fc40013055f0004c09a400130b550004c2a6400130a110004c0024001b00170006c00340033023d000cc01dc0033094f000cc01d400330071000cc2ee400330c1f000cc102400330287000cc04e40033085d000cc2574003306e9000cc190c0033028b000cc2404003305af000cc122c003303ef000cc11cc0033063f000cc0fcc00330be1000cc0fdc00330641000cc0fec003306a9000cc1a8c00330695000cc1a5c00330b83000cc019400330069000cc02fc0033089f000cc0ffc003300cb000cc0334003300d3000cc2fc400330283000cc12340033027b000cc33b400330355000cc09e400330a2b000cc36140033041d000cc2424003300a9000cc02740bd9001781348005e075a001781d78005e07b2001781ed8005e0766001782528005e134e0017826e823b2001b00070006c000c001b055f0006c09a4001b025b0006c2844001b000d000bc01ec002f0079000bc26bc002f08eb000bc1024002f05af000bc0064002f00170011c04e40047085d0011c2bac004703ff0011c1ad4004705910011c1adc004703fb0011c1d5400470ae50011c0fdc004703f30011c0fbc004700230014c1b7c0053099d0014c00bc005309190014c0b4c00530bd70014c27a4005300290018c2d040db5002f8508800be0abe002f8204800be0b5e002f836f800be133a002f81ff800be07f6002f81fb800be07e6002f81f7800be0d6a002f83aa800be0b22002f8344800be1796002f8014800be0066002f8020800be1682002f836d800be197e002f85ec80b0a004700030011c096c0047055f0011c09a40047000d0011c001c004700190011c005c00470aeb0011c0ffc004703fb0011c0fdc004703f30011c0fbc004706b50011c164400470ae50011c23ac004706b70011c1aac004706890011c04e4004709af0011c01ec004700090011c2d5400470a990011c03e40047067b0011c008c005f03730017c3544005f00310017c1914005f02c70017c2be4005f05cf0017c2f5c005f00290017c25ec005f06db0017c05440ee9002380018008e0abe002380068008e11d60023800c8008e002e002381348008e04b6002380038008e15d60023835a8008e0b22002385728008e0d560023833d8008e01f6002381ff8008e07f6002381fb8008e07e6002381f78008e0d120023842e8008e0272002384d78008e00f20023803d8008e1422002382a28008e012a002386a48008e0b9e0023816a8008e1796002380148008e0066002380208008e12f60023836d8008e197e002385ec80b12003309af000cc1024003305af000cc11cc00330009000cc000c00330763000cc0fe4003303f5000cc0fc40033055f000cc09a40033025b000cc2d5400330a99000cc190c0033028b000cc2bcc003300fb000cc03e400330283000cc0a4400330293000cc310c00330c53000cc0f240033073b000cc14d40033056d000cc0e641089001780068005e135e001782048005e0b5e001780018005e0abe001784758005e00f20017803d8005e000e001781338005e1422001780118005e00260017805f8005e00c60017807c8005e01620017800b80066005e001981fb8006607e6001982bb8006607de0019800c8014611be005183228014608ba0051857c801460b1e0051835a8014612f6005182c380146159a099a800cc000c00330b55000cc0fbc003306d9000cc0df40033055f000cc0034003308eb000cc02c4003309af000cc1024003305af000cc02fc00330013000cc01e40033007b000cc002400330007000cc24a400330269000cc2844003300190028c314c00a303c90028c29dc00a3057f0028c2f5c00a300290028c00cc00a300410028c010c00a308c10028c28d400a3065d0028c293c00a307590028c089400a302230028c1b5400a303ed0028c1da400a300510033c019c00db05810036c32d400db01df0036c1cec00db04b90036c1e4c0989006783ac8019e04d2006781338019e0606006786a78019e1b4e006783448019e013205c88028c2d5400a303ef0028c1b6400a300030028c157c00a305af0028c02fc00a302690028c099c00a30a110028c04f400a3016d0028c160400a309690028c0c0c00a30da70028c1cac00a302f10028c1a2400a307330028c29ec0c61002f8001800be000e002f8006800be0abe002f84d7800be0812002f82d7800be11d6002f8011800be017e002f803d800be00f2002f8031800be002e002f8058800be01f2002f8009800be044e002f8239800be0802002f8004800be1252002f83b1800be07f2002f81fa800be07e2002f8134800be1422002f81fd800be0d42002f8343800be0d46002f8618800be07fe002f8202800be08ba002f83fb800be0b6a002f82d9800be0c8a002f8369800be06fe002f800c800be0792002f801d800be027a002f8017801460e760051829a801460732005184228014600a2006784958019e0376006782118019e13420067826d8019e00720067812b8019e0872006786a0810ea00a309af0028c102400a305af0028c11cc00a3055f0028c23ac00a3007b0028c1d8c00a303f90028c2d5400a30a110028c1b6400a306eb0028c0a8400a30a5d0028c010c1395) (ReplayFast.packedGroup 3 0x99b0011c183c0b0d001980918006606fa001984a2800660382001984fd82c62002f0003000bc157c002f0bb9000bc23ac002f0015000bc004c002f0227000bc26bc002f0409000bc16bc002f0473000bc30dc002f0009000bc0854002f0007000bc1d8c002f03f9000bc0fd4002f0269000bc2844002f03fb000bc1a84002f0687000bc1aa4002f06a3000bc30c4002f0695000bc1a9c002f0921000bc0ffc002f0b19000bc1014002f0017000cc239c00330995000cc090400330889000cc17b400330039000cc0fbc0033043d000cc22dc00330909000cc02ac00330931000cc199c0dc1001780018005e0abe001785dc8005e135e001782048005e0b5e001782398005e000e001784908005e11d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298121800a6161a002984ca800a61a6a00298444800a6037e00298371800a610be00298123800a6072e00298424800a610da0029845c800a6043a0029807f800a606c600298110800a60eca002982db800a60afe002980e9800a6027e05488011c004c0047055f0011c099c00470a110011c17840047045d0011c25ec0047058f0011c1adc0047) (ReplayFast.packedGroup 1 0x298001800a606e6002982af800a604d2002985aa800a607de0029836c800a6003200298091800a606fa0029810a800a61422))))
def a21 : List (Nat × Nat) := [(4,0x7f03c41c0041), (6,0x1ac0cba1c507f03c41c20ce060827c102041), (10,0x7f03c41c80ae02080f803c011), (11,0x32e83f81e20e4057010407c011), (12,0x7e83c41c80e106a031418209d), (17,0x1cf8ba0554072035019c0c102f013c08203e01800bc03e011), (20,0x35817e01f20f107203841a80510278104060011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x18003800060ec6000181fc8000607ea000181f8800060abe000181348000616aa0001854c800061422000185dc80006186e0001803c80006135e00018475800060812000182d78000608e600018000800160dd2000583218001604fa000584808001607de000580918001607e60005851c8001607ee000581fd80016001a00058350800160d460005834a800161a2e0005845b8001607fe00058320800160d060005867d800160c7e000586c880016006e000580228001600a60005858280016167e00058141800161b2e048c8000c2ee4000309af0000c1024000305af0000c11cc000300030000c157c000308eb0000c0024000302150000c09a4000302670000c2d54000300150000c005c000303f70000c0fcc000303ef0000c1b64000301230000c28e4000300010002c0934000b08b30002c32a4000b09610002c0e1c000b06bd0002c0244000b008f0587400060006000182af8000604d2000180048000616aa0001800b8000607ee000181f98000607de0001836c80006042a000180918000614720001800c800060aee000185dc8000611d60001800a800060026000184d78000608120001803c80006186e000185088000600020005857c80016153a000584898001615360005852180016117e00058473800160d56000582c8800161a7a0005858c8001604820005844480016037e000582f5800160dc60005842f800160b720005800280086048e00218424800860042002380218008e1296002382ef8008e0492002385278112a000300030000c157c000302690000c002400030b550000c005c000303f70000c0fcc000303ef0000c1b64000302150000c048c00030a390000c00640003037d0000c15dc00030bb90000c23ac000300150000c004c000309af0000c1024000305af0000c11cc000300790000c30dc000300070000c2844000300230000c239c000300290000c0004005f05910017c34f4005f0b190017c34d4005f02410017c2224005f01bf0017c17ac005f06e30017c217c005f00050017c091c005f08490017c1d74005f0221045c4000600120001800180006186e000182af8000617720001847580006135e00018204800060b5e0001823980006002e000181fb8000607e60001810a8000604d2000185aa8000607de0001836c8000602460001851c8000600320001800380006002a000182bb80006004600018473800060052000180098000600f20001813380006142200018000800be12d2002f8345800be044a002f8526800be133605068000c16bc000304730000c00a4000300030000c157c000302690000c2d54000303ef0000c1b64000300190000c048c0003037d0000c004c000304030000c0854000302670000c284400030b190000c265400030d350000c2224000301bf0000c1b8c0003085f0000c091c000303970000c21240003086d0000c22e40003021d0000c065c000303630000c0884000305cb0000c265c0003075d0000c010c0003077f0000c00041b45) (ReplayFast.packedGroup 4 0x9c0054002703f70009c0fcc00270b550009c000c0027055f0009c0024002702150009c26bc002704090009c16bc002704730009c0034002708eb0009c001400270013000bc01e4002f007b000bc2174002f0139000bc001c002f0929000bc09a4002f0a11000bc34b4002f0b19000bc3594002f057f000bc269c002f04af000bc1604002f0303000bc095c002f0253000bc268c002f00170010c17840043045d0010c1adc00430d4102f54005e16aa001780018005e0abe001780048005e042a001784d78005e0812001782d78005e08e6001780068005e04d20017858c8005e10ba0017809c8005e04b6001784738005e1ac20994800ac2d54002b0003000ac157c002b0009000ac0854002b09af000ac1024002b05af000ac11cc002b000d000ac09a4002b0b25000ac1a841631000d8134800360d0e000d851c8003607ee000d80918003607e6000d81f781b62000b09af0002c1024000b05af0002c11cc000b00030002c04e4000b00090002c0854000b055f0002c09a4000b00050006c28e4001b000d000ac0fbc002b03f3000ac0fdc002b0b25000ac1a841631000d8004800360006000d810a800360abe000d8134800360272000d8002800361472000d85aa800360db2000d836d800361906000d81be800360032000d80a8800360b22000d83668003608ba000d847381782000b07630002c0fe4000b03f50002c0fc4000b0b550002c05ac000b016506954000600060001800480006042a))
def a22 : List (Nat × Nat) := [(0,0x1fc0f107202b808203e), (2,0x3f81e20e4057820408201e), (6,0x35807142000fe070835418201c), (9,0xfe07e03c41c80af0420204082011), (10,0x19741fc0f107202bc102041)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1759 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1759 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1759 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1759 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1759 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1759 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1759 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1759 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1759 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1759 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1759 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1759 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1759 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1759 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1759 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1759 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1759 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1759 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1759 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1759 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1759 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1759 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1759 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1759 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1759 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1759 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1759 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1759 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1759 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1759 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1759 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1759 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1759 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1759 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1759 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1759 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1759 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1759 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1759 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1759 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1759 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1759 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1759 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1759 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1759 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1759 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1759 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1759 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1759 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1759 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1759 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1759 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1759 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1759 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1759 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1759 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1759 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1759 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1759 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1759 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1759 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1759 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1759 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1759 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1759 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1759 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1759 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1759 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1759 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1759 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1759 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1759 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1759 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1759 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1759 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1759 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1759 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1759 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1759 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1759 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1759 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1759 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1759 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1759 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1759 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1759 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1759 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1759 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1759 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1759 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1759 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1759 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1759 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1759 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1759 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1759 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1759 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1759 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1759 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1759 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1759 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1759 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1759 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1759 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1759 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1759 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1759 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1759 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1759 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1759 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1759 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1759 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1759 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1759 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1759 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1759 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1759 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1759 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1759 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1759 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1759 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1759 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1759 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1759 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1759 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1759 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1759 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1759 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1759 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1759 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1759 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1759 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1759 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1759 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1759 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1759 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1759 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1759 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1759 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1759 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1759 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1759 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1759 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1759 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1759 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1759 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1759 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1759 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1759 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1759 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1759 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1759 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1759 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1759 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1759 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1759 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1759 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1759 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1759 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1759 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1759 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1759 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1759 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1759 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1759 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1759 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1759 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 23, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1759 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10711) : outRef i%2≠0 → outRef i/2<1759 ∧ newAt (outRef i/2)=i := by
  by_cases he0_84 : i<5376
  · by_cases he0_42 : i<2688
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
      · by_cases he21_31 : i<1984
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
              · by_cases he29_30 : i<1920
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
        · by_cases he31_36 : i<2304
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
    · by_cases he42_63 : i<4032
      · by_cases he42_52 : i<3328
        · by_cases he42_47 : i<3008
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
        · by_cases he52_57 : i<3648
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
          · by_cases he57_60 : i<3840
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
      · by_cases he63_73 : i<4672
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
        · by_cases he73_78 : i<4992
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
  · by_cases he84_126 : i<8064
    · by_cases he84_105 : i<6720
      · by_cases he84_94 : i<6016
        · by_cases he84_89 : i<5696
          · by_cases he84_86 : i<5504
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · by_cases he87_88 : i<5632
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · by_cases he92_93 : i<5952
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
        · by_cases he94_99 : i<6336
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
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
          · by_cases he99_102 : i<6528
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
      · by_cases he105_115 : i<7360
        · by_cases he105_110 : i<7040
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
        · by_cases he115_120 : i<7680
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
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
          · by_cases he120_123 : i<7872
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
    · by_cases he126_147 : i<9408
      · by_cases he126_136 : i<8704
        · by_cases he126_131 : i<8384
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
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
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
          · by_cases he141_144 : i<9216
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
      · by_cases he147_157 : i<10048
        · by_cases he147_152 : i<9728
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
        · by_cases he157_162 : i<10368
          · by_cases he157_159 : i<10176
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
          · by_cases he162_165 : i<10560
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
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10711 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10711 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10711 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10711 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10711 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10711 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10711 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10711 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10711 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10711 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10711 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10711 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10711 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10711 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10711 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10711 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10711 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10711 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10711 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10711 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10711 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10711 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10711 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10711 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10711 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10711 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10711 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 31, newAt (1728+i.val)<10711 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1759) : newAt i<10711 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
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
    · by_cases he7_10 : i<640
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
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_24 : i<1536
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
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
