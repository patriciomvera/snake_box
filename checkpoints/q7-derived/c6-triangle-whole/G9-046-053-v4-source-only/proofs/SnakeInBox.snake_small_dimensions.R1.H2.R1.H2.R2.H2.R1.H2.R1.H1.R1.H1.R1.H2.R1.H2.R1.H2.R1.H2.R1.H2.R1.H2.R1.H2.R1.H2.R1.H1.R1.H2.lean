import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3d24f3a3ca0f1518ecf1417d414713a44e805184e616d85b704245b316c810616c4f13161c0be02f44e113684d8147451e01b851801b451701b051613b44e51380f120c243730dd41000dac0fd0184300017805303d814304f813a04e40ec03a80e703940b902d40af0120045010c041 else 0x212839d20807f021902ee0ba07ea0bac81b0bb483c1fa0f7f3d68f2e3c6cf593c6814c0454114044c7fd04407fa1fe4f583c647eb030407601d47c11eec7ba3d5c3fe0ffc63e100040718fc40919045fa0e605f93d58f170df83790d2458a0d205893d543133c9066f0b442d615cc5e8) else (if page < 3 then 0x26508cd3e88f9e1c188c426446eb22dcfa13df0f373e74f973e30f5c3d08f1d216c66b1994668199c66619dc86a19e486619f886c19e892319f093619446533d9c938180460a2090608208892f249458f16587f516507f22460f963e44f8b3d6cf2f3c708d4106441a106c41f2120421 else 0x3978e323278ca53654ca7365cde432a8d993798e0c31e4c7e35f0c7835e8e0831f0d793834d623700c3530ecd4c30d0de130e0d49379cd2d36e4bda342cb303424d053508d043408abe33e84fd13ecc0d29a8a693000bff2c94b232accab01e0c78a23d078b23d49663e8cf9f1ce48d8)) else (if page < 6 then (if page < 5 then 0x1c1c6ee1a1065c18385bf166c52910a83a30e1031b0bc426305481160318e42391ce483c2cf003884e243c34e123850ecb3854ecc3becdfe3c24deb37b4dee3ae8ef03674d833a94c863a54ec730fcc4239e4c402fb8be939c0bf039c8bed3a34e8f395ce8439fce7e39d0e5d29f4e5f else 0x20187d51f4470f1c2c70a1b206c018ac62a1890621187861a1864614184c5d2173c5c7171455c15583d50f3828f0a302890a1c2860a1427e09f027909b4db21a20cf8135c9d127389c326d49b3266894a24f493524ac91f23ec8e223648d123188bb21f485720988051f247581ce8727) else (if page < 7 then 0x3150c5330f0c3030b8c0330a0af32b9cae62974a2d29505bb16f480324c880224b8525149c91c1f1891713e491a0e0080120007ff23203171f143191f108b122907b2228089e227c89d12c81410c1010d04100f803d40ed01c4065015c0403f04fc03eec9a323b08ea228482a209c808 else 0x38701e008489f43828cae27cccbc2630eb03a7ced6282ca0d285ca03372898b08b0228009c8792810cd833a06ef34fcd811fd878e1e8c33222b0e191b786c733a46b605f89d22b3cde53758e4927c4d683a24efa3bbcd173bb4ee63b8ce873190ec8306ceb63ad0eb23ad4cec31fcc76))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x23c88f3225083720e07e21b586a417802a10a8889c3eb4031035c9903c14d3536cc836393877f27e8a1302a86042c6423f3364591307400e08c067134d863122ac4121c5c8412a3040b334c81415a83330160df2244416b3ef43dc38a82560f889f227d86332910a1101a8a220908fc2 else 0x2ff8c252914ad0290cb7a3804d57127c4ac12ac4a8128c4a1129889122400240068013168050b141c11d0374038260098123f88fc24589030eb84b012bc38e0d009bf22c0898231cfbe1f8c8163ee48173ee86bc1b547193ee07183edc6101a8c6111a885673ed05693eccfaf3ec0f01) else (if page < 11 then 0x2958b77396cb790340ad63554ed538b0e2e31a4a83346cbad2ec0778136c0d62c4c1321a24a472db8d382c705aa33405ac16b85ab3620d7035b4df12dace3138b4bf52fe8bf93310cc137d0e1a3a90cc32c34e2f3874e1b3224511144cc4635507771df477938dcc203a30db43640ddc else 0xcc1ed055c29e2ff48290b5c9de28489ec276cc7b18180fb3704a5a3254c9613e8a211de876e1dc0006025469e1c3872c112c1fe14001de049c1e1086821c18707a50d7835d0f1418a05f408001e4098026c09c06082f211c446504b412904642f5173475c0e2cd6f382ca7f37a0e0f)) else (if page < 14 then (if page < 13 then 0x21b8e3d3800cde370c96d213865b239c8e82188cdd3450910211857906481f307041eb38ac78d24508e63c3016c0bc015f270820326481ec08144181074a1426281ff2f2c440076483f26ec8ad1e2099f05d09a1059c17526f89af083465014b416d17a476503c06ce14181da23a4049 else 0x2e48de230c477c2704178337cbc01794bc22f8016a08004242e3cc9806a01b1328059f2f88ca80f10b882a84b93265476f3b84772087c649192064607d41f405f01fa38a057802c065814d452c0ae487607907732f24be621e053709d81b815441b606d41d71db4cb121bc87a21dc868) else (if page < 15 then 0x22489a009286b722b8b46366018323c41bd10ac76a36f82d21a0c1641ae816221f01652d74b7018f490e24e4b662d1460b170c54821d09ac092423e2f78c9c1a0054a09f45c4076015a2fa019a090ce3e249c30a05d8cb232bc62219d0247079c54e385887519a43e825889c02a28b7b else (if page < 16 then 0x1d38c7109801c5068c82b25203e30fb452e33806cc202460925243ef14d83ee1f589411fd04112408d753b88dd92c24ca200009d02f9c50e07d81a40f98265019c1680ddc08510dcd0e2f1c5a907002b0066c43d110c53414ac2d8118c5f10af42bc11ac545087885410d86632efcb9e else 0xfc617ec46c150044511bc61d2f60b6011b446e07181bf14a842d0974b5c11803b132e0845325c29f09841b337181b406dc177058c4720b90856366c4732d0c2c011843f106741952ef81a2097c1cc)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3eb8fae3eb8fae3eb8fae0fccfae3240fae081856a3eb851f3eb87ad3eb83081fa8fae0adcfae24b8fae1864467218c1d726d01b03eb81ad1d3c2101eacc9a36a4bc2160cda83eb844e35d814f06342c10fecd832388b280aa4fae092c3dd09602d1185800118c4ed411988cb3674468 else 0x2ee0fae29c06a83eb8fae0770fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb84271aacfae3eb8fae3eb8fae066cfae3eb8fae06f0fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb88e33eb8fae0668fae3eb8fae3eb81e93eb8fae31f0fae357cfae3eb8fae3eb8fae) else (if page < 3 then 0x3eb8fae3eb8fae3eb8fae3eb85383eb8fae3eb8fae3eb8fae0f8cfae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae26d8fae3eb86cc2dd0fae3eb8fae3eb8fae3eb87af3eb8416 else 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae)) else (if page < 6 then (if page < 5 then 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae else 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae) else (if page < 7 then 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae else 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae else 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae) else (if page < 11 then 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae else 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae)) else (if page < 14 then (if page < 13 then 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae else 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae) else (if page < 15 then 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae else (if page < 16 then 0x3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae else 0xfae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae3eb8fae)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x25e12d9784a65e11f978447881bc06202f968447881b406202dc405a025006fa0310168097680b4056025b4056025006e202d0158097f01d80bc057ac07602f015f602f015802f580ec05a02bd602f01680aef01680ac017d80bc05a02b948447881a4062029e4052025004e20290128027901880a404ba4052027012e20290138097f01b80bc04f9c06e02f013ee02f013801f380dc052027dc052027003e701780a404f780a404e007dc05e029013d2819405a025a503280a404b4a02d01480963e111be01f00d805ff01d807c0376c07601f00df601f00d802fb00f8074037f00e806c017b807c02e007dc03e01900bfc032017003de01f007801ef00f803c0173405a01d006cd016804401b3403a011006da01d0088036680b401a00b9a01d006802e6804401a00be804401a00b9202900c8026480a4022009920190088026480a401200792019004801e48044012007c8044012007,0xaba0aa40a8e0a780a620a340a1e09f009c309960968093b090e08e108b308860858082a07fd07d007ba078c075f0732070506d706aa067d064f062205f405c70599056c053f051004e104b2049c046e0441041303e603b9038d03600333030702da02ad027f0251022301f601c8019a016c0140011200e400b60088005a002c0000) else (0x1840be05b027e102e813403bf40c205d026f90308164093020710308147881840a2011e20510248047881840a2049e20510268047881840a204de20510278047881840a204fe205102781269e141a784be9e11fa784469a12fa684466812c08a00dd605b025802f5813c09600bb604f025802f5816c09e04b9e04d025802f5813c09a04bb604f026812e9212fa48447881a40a20499204702280273813c08e007ae04f023801f3815c09e047ce04f024811eb813c092047a084bff01b80bc03ff80ec05e01ffc076037017c101f80bc03f0407e03700fc101f80dc05f0407e03b00fc101f80ec05ff407a03b016c101e80ec03b0407a03b016cec25f3b088fb01d80cc037d80cc05601b820390148067c80e406e029e406e02900cc101c80dc05337097f701b80cc02f3308dc081c4082031e20310148047880c405a011e203101780a7880c405e02d,0xa450a1709e909bb098d095e0930090208d408a60878084a081c07ee07d807c207ac07960780076a073c070e06e006b206840656062805fa05e405ce05a005720544051604e804ba048c04760449041c03ef03c1039303650337030902db02ad027f02690253022501f801ca019c016f0141012b00fd00e700b8008a005c002e0000)) else (if page < 3 then (0x10207d03d81d7e81ec0d605bbc85c6f21618103c81d40730207903a8166040f207703af903b819c06fe40ee06702bdd42df7509fdd424b710b0dc429f710a4dc425f71094dc42237007802000e206e03601a00a17007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c03401400610207102880c6040e206d028f103681a4063c40da069028c081c40de0318103881bc0a3c40de069018c081c40de069e206f03680c6040e206f036f1037819c05fc40de06b017db42670207d03881b7881b409a02dfa07103680b7e81c40da04de206d03580b7881b40d604dfa07103681ae040f2071034f10348124053e40e2069014f903881a4093c40d2067014f1034819c093e40e2069033d8429f610a6d8429361097d8423f61088c081840be05dbe057027807ef816c09e01fc205f027807f0817c0ae01fc205f02b813f0817c0b601f,0xb210af20ac40aae0a980a690a3a0a0b09dd09af09990983096d09570941092b091508ff08e90885082107bd075906f5069106620633060505d705a80579054b051c04ee04bf04910463044d041e03f003c2039403660338030a02db02ad027f0251022301f501c701b1019b0185016f01590143011400e600b8008a005c002e0000) else (0x6b833c1920c78083fc1820bfff05f82bc13ffe0bf05b827ffc17e0b7057ff82fc17609fff05f82ec15ffe0bf05d82dffc1820bf04fff830417e0afff06082fc16ffe0c105f82eff417a0ad04efe830417a09dfd06082f415b820bd0568277f417a0bb056fe830417a0bbc105e82ec13b820bd05d82b7fc1f60bf05dfd82ec1660abfb05e82ec167f20b90548267e41820b904cfc83041720a9c105c82a4133f20c105c82df041720b704ce082e416e0a9ff07b82fc16fee0b7059829efc1720b7059e082c415e091ed05882b414b620ad0528236f41620ad052d882b41560a5c105c82c4153d20b90548297a41620a9052d882a414a089b1054829c14bca0a90528096b41520a5012eb82dc13e097b704f825c10fae09904b821f5c13e09904bdb827c132097cd056824411b9a09d048823724152091044e48264122089810388184083020790388106040f2071030c081f40e20418103e81c40c30207d03c81c6fa171be8586040fa07501ec081f40ea05d,0xb8f0b600b300b010ad20aa30a740a450a1609e709b80989095a092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201d301a401750146011700e800b9008a0074005e002f0000))) else (if page < 6 then (if page < 5 then (0xb901cdb80dec40635e02fad016d580aea40534e0279f00fce80766c0372e01791008c7803e3401b1600b89004c041fe0e1060c041fe0f9060c041fe0fd060c041fe0fd07cff83ec1ee0effd07a837417bfa0fb07a82f6020ff07e83effc1f60db05dff83ec1d60bbff07d83ac1b7fe0fd07d82effc1fa0fb06dff83f41f60ebf907b83d41730107f83e41effe0f706b82dffc1ee0e705bff83e41ee0b7ff07c83dc1affe0f907b839ffc1de0cf057fe83b41d60ade106e83641a3fa0e106e8277f41c20dd066fe83841ba0dbf906c8324133f20e106c8267e41c20d9064f083641ae099e10688334123a20cd0648247841a20cd064f0834419e091e1068833c193a20cf0668247841a20cf066f083741a20cded06e833418bd60db067832fac19e0cd065ed833c19a0cbe106c8344193a20cf064831f9c19e0c7043f3833c1920c7,0xa0c09f709e209cd09b809a3098e09790964094f093a0925091008fb08e608d108bc08a708770847081707e707b80789075a072a06fb06cc069d066e063f061005e105b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xce0660138099c00c803001233819004e0247002e80c003aba02a80eb3817404e01d7002d80c0036ce05b013806df80ae03e00bbe015c0780177002b80c002eae02a80bb3815c04e0176602b809802ec8057012005d740ae01d00bad815c0360177002b00c002cce0560138059740ac01d00b2d81580360167002a00c0028ce0540138051c009e030007b3813c04e00f7c02400f0010e004801800212005500867024009c010cc0480130021900900240042d812003600857024005c010a804800a00213c09000f0043660b2d980cb4a0a4d2809202081ff03ffe81f7ec0f7f2079f703bf781bfb40dbd606be9034f3819f840c3be05fdd02eed816f640b3ae057d1028e7813f3409b9604bc7023df80fef407b7603b,0x8ac087d084e081f07f007ce079f07700741071206e306b4069206630634060505d605a705780549051a04eb04bc048d045e042f040003d103af03800351032202f302c4029502660250023a0224020e01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0x1ba09d04dde8274137b20b904cec8284133720a104cdc826412f3a099cb04d822eac11e08b9b047822e5c11e087a5042c5821f5812c057bc0d602bde06b025fb03781af681ac097bc0da06bce047013ef033809fb81bc0cfa40ce047de069033f503280975819ed812c037ec0b604bbe05b025dd02d812ef81740b75c08e017ee057023df02b805ef815c08f7c0b2057ea055aa045ba055b2055b6055ae05594047d00d8037900c805e580ac0172c03600bac01e00bd803c0172c01a00b8e027003c700b801e3803c00fe009003f16381f02377eb034efe03e00f8078fc07001f00c1f00e003c0183800c0055e0067018009d9c0550277003300c004c,0x7e107bf079d077b075907370715070006de06bc069a06780663064e062d060c05eb05ca05a90588056705460525050404e304c204ae048d046c044b042a040903e803c703a6038503640350033c03280314030002ec02d902ba029a027902580238021901f801d701b601950177015f0147012f010000d100a200800051002f0000) else (0x4001fa0fa07a03b01792e035813c06002f016809801d4e03881840bc04f02300bc01d9e0a204f823c109b307f83e01dc0e606f036c17c0bbff06f827ebc14409f0478212000e106f03341920a0fc07a8390168074da06b7f837c19ffe0e106fda0270130084c105a028413e084e106082d0142084c105a0284122084fc07c03d41c80b4f807a8390168074aa802f008803eaa007c02200faa800a003700338198071028f082d01420910427f83bc1c80af0517f83bc1c80cf0515e010007903b01a00c204901c69415a0a9d2839415bf00a803881a4093f80f804081c4083a50608106d415fc038018afe0558003f41e80ec06e02f36603b01bc001fe0f4074038017007803000dba81cc0e405169406b1e02f008003e01a00b003a881140860426d02e813809b0456cc1760b7d282d7a01b00d006483181895e0a2048823c109de0eb055f783ac197f60ef075fb83bc1cfea0e5052f5839fac1cbce0e5fb06d832f741b609bfb06e836fdc1ae097f706f835fdc1b20d7df06c835f6c1af4a0a3dd05e82777414209d,0xc470bfd0b990b350af90a880a660a2a09e009a4098f096d094b091c08e008a40868082c07f007be078c0767072b06ef06b30677061305f005cd059105550532050004e8049e047b040a03db03c5036e033f030302e002ca028102450223020101df01bd019b01860171015c013a011800f600d400b20090006e0059004400220000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xe046ed07001837783800c1ac41ac05602a6b034d833809da7419c04ecbe0c802462305b00db1002d00697e015802cad45550480042bf0240021b10d36054afc555aa8086042001aaa022810800ad906940e9b20d283d2bf86941580a8ba05b02d01675fc19c04ee4064031700081680a104f82441090007a83901c20de06802d0140084b4c554024804401a009b803c010007103701a00a002dec06e03341940c4046554017807c01f0007f83b81c80de05f02dc1457007802000e206e0360140053a504e0262d015804400a003554027804401f580a8038810406374434a0ac05469415c0ac05400bb4a0ac05401571186cc08203f00fd7f05d00eb80120071028813fe41c20b8050026412c088c005b00fc07601fd283901820b1057828b4a0e506601331102a0051698038018a401a00b0050024803c00f0007c83d81d00d805c74238b83940d4066b4c55408801c40a0029010004401dbb8d633c08100f4001fe0f6077036c17d55009e02f007e941ca09e00f67828812208f0426782bc14408f04257f05700bbdc1900c70434001c20d006082f816809f0425380e206e02f013c09201f003f083741b20cd05a0212aa013c03e00fe80703,0xdd00d9e0d790d470d150cf00ccb0ca60c810c5c0c2a0c050be00bc80b960b640b410b1e0aec0abd0a980a760a610a2509b40968090408bb0889082507c1079e0763073106f506c306860656061705f205b60560052404da04aa04850460040903bf0380030d02f502d302890257022701eb01af018a015b00f70093004a00180000) else (0x6b02d813c09804bfc03641ac0c804c73035819c0c70436d02e813c09b0457303581900c70436702b813c090047fe03ec1d40da05d6582e81580abe406a03301900b405602a008aea07203501980c8022b781c80d4066032008aba07203501980c80229981c80d4066032008a4a07203501980c8022a581c80d4066032008b0207202d01580a97b03901680ac054ba80880140069980880140068780880140069783a80f406e03601ac09402ab883980ec06e034019c08c0269783980ec06e034019c08c0268882700b803c010007403400c97822809402a00d003801800b97821808c02600b0038010007ed474103974303974238183a81c806a03274238183981c806603274038b83980cdc58dda0e40325d0051027804401eba45a9051008ae8169c144022b4c09c00e5a604c0063b583f00f9bb8d8a0d602b6b106d01680a9bb8d8a0da02d6ec362e9c339832009197c19804cd3865fd3867306601334d19cf1082e816c03a01b65e31082d806d88c17403acbc623cbc62105d00eb391886fc82d015c0340175fb05a00d31102d015c0340176222fc82d00697e8ba20a80145fa2e9df805400a2fc1746d415aed315ff480f0,0xd9f0d630d270ceb0caf0c730c370bfb0bcc0b6a0b200ad60a8c0a4209f809ae09710934090408d408a4084007dc0778071406b0064c0627060f05c305770545051304d404a20470044b0426040103cf039d036b0353032102fc02e402b2029a025b0229020401ec01ba01a20163013e00ff00cd009b0083005e0046002e00160000)) else (if page < 11 then (0xd0058028012208c043f7037819e0ca063023bb81bc0d0067832818ddc0de068033c19408e8d016807401c00d802b2815409a0470230117f40ee07603ac1940aa8003fc1f40f6077037bfc1f40f6077037817d0007f83e81dc0de05f7e02f41740b40560273401600a00488230111ec0be05c02dc1640a6f006002c41580a804878034419c0cc0640242000be05c02c014004092019006802c01400969406a02d013809600aec05e02c015a0aa04656027012008d04500326407201d00d8068033c6053025811c088043f702f81600af055023bc01d20e60720320151d80dc068033419408cba05702b015608a0157202d01580a8052828ba81740ac0558228055d40ba05702b015602aea05702b015608a0157803bc1d40e606702bbf01e00ed0720330159e00ed07503901980ac8003e41e80e806c02e3b817c0b0057829811d0007f83e81ec0ee05f4001fe0f6077037817dbc0be050027c134096f605f02e016e0a604b7b02f816e0b2053025a000e106f03701b00a08003841bc0d80680282000f907b03d01d00b88003f41f40ec06e02f2000e106f03701b00d08003841bc0dc0680283701780a004e82681190007f83e81ec0de05f4001fa0fa07a03b01790007e83e81e80dc05e6002fc1740b6057027b9816c0a8053821804dcc0b605702a014e026fa05f02ec1640aa04d7d02f81780bb05902aa000bc05c02c01400408002f81780b80580102000be05e02c01400408083f01f00f00700303e01720b605a02a0131f80f007683a81c80ccff06082fc1680b3ff05f82d01660aff807b83981ac0b6,0x123011e7119e1155110c10c2107910300fe60f9d0f530f0a0ec10e780e2f0de60d9c0d520d080cbf0c760c2c0be30b9a0b510b080abf0a760a2d09e4099b0952090908c00876082d07e307990750070706be0674062a05e00596054c050204b9046f042503db03920349030002b7026e022401da0190014600fd00b40078003c0000) else (0x37011807c030017809802c00e004001eaa04b80dc03e01d80c005e0290075a62aa04400a0030010006c02200ed006482d01600a2050024411c0108003fc1fa0f607703781b00c604b4001dc0e1068033c14008e030013a980cc038817009a04a0168047b81bc0cf064828812208e0424001c20de06803241680a00427703781a00cf066828811c084ff05b82d014409f0488238109fe0fa07b82f01760b905b8277a11c0c1680a504201a80cc02da601b00b8050026803c0170007e83b01b80bf05d82cfb81d40de06d033c11c0878003fc1dc0e405b828813f0007f83b81c80bb051027fd416c0b405982940ea025f907083781a00c105a0212000ff07c82f016e0a002040017c0bc05482941400408003fc16e0b005482800810e027007802000f005001a5006801c00c00520260045d00f807803a81c80c8034bd03e80fc07c03d81680757c04001f40f406c02e00f2800c001f00f00700300104b80dc03e01800bc05400e9701b807c03001780a804d2e03700c005e02a013003a5806c01e00c005a02a0064b80dc03e01800bc04c00ea701b80bc050027811801d4e03701780a004f025003adc07e03781a80cc04e0175300d805c02801340940449d01e807c03c01d80a80353a03d00f8076032015006a7c07e02000fc07403600f4780bc03e010007c03400e8f00f804001f00d005801d1002800c0040011007002220030010004401c00c0045200b00500248118088008a401a00b005002481100114803401600a004902300223c05e01f008003e0160074780bc03e010007c034016b002000c205e02e01600416003081780b805802800829806c02e014009a04a0065300b8050026812808800c88014006002000880380193603b00f8070037013005ad807c03681a80c804c01660010207e03e01e00c0040ae03700f806002e8168039e00ef07683901980acff07e83b81c20be05de802c01400910458223fc1f40f906f030416ffe0fd07b03781820bb,0x167a15fe158b151814a8143713c6136212ff129b123811d51172110c10b5105e10080fb10f5a0f040eae0e570e000da90d520cfb0ca40c4d0bf60b9f0b480af10a9a0a4309ec0995093e08e70890083907e2078b073406dd0686062f05d80581052a04d3047c042503ce0377032002c90272021b01c4016d012400db009200490000))) else (if page < 14 then (if page < 13 then (0x1f80e004801f00e2051d283fc1c80e1068033c1830007f83f01f20ee073834019e0cd06482ea000ff07c839019e0be0516942000ff072033c1820b3f006002b811e071e8470307201c40de064027f8030015c08f03880bfa086942000ff072038413e07c03c0182000ff07e83e41de0e7070837817c0b705982800f0060d284001fe0e106702440f80710300146000ff07203781a00cf05f028a000ff07e83e41ca0e1052e941ca0a8035019b5881840be054027f030b803d41e00e404001d40e206e02800c00535500dc05e028013c07c02b013808003e00ee847032aa04b81c806e03200f806002f014803ad315503660c005602000dc03e01800bc058029010003aaa06cc25c0ac03700f806002f01600a401da507f83f41f20ee072037817dfe0fb07b83901760a204081c4083d00e2e06a03374108003fc1e00e106f02f81660a904881f00f0060d906941fa0f9f006002000e206e02800c005e02d010004401dc00ce03881440235502e206e02800c005e02d012808002200ed283fc1de0e106f02f81760b705481f74a12e05b01b80d203e01800bc05a00ee820f503e01e00ebc0caa812f07803900e206e028013c09a04901c00c005e0290077032aa069425c08403881b807c03001780b401dac40be054027807f771b140be04f00fc001f20e106f03401680a00426940e75502580ce03701b00d6050027813409203e01e00c005e02d0074001fa0e106f0334140091f006002000fa071037014007c03001680831184b81fe0bf037019006002f016808801d0007083781680a004201c40a204fd283f01580a803e5a602af4034d83fc1f60f807202040e206a0320107a086942000ff07d83b81c80e106782fc16e07c03c6942200ac0388124060020008803ba086941fe0f707703840f80788801c4092030014808002200eb4c1100388124060020008803ba083f00f9d041f0078e845d10d284b81c80a803880f806e030017803ba11c0c1c8071037819005fa503901a80cc06401600a2d3155022005001800b4040011007742381869410807103780bc05b0007f83e81f20e106c82f81680a204201f80812006e02800f806002f016808002200e005c001f20e706b82f816e0b105482940f0036f804001e40dc06803381840ae04f01c009a9c0ce03901b80bc05402781340920220074001fe0fd07d83e41c20b805001e00c19c06e02f014009e03e01800bc012007,0x1b791b301ad91a4e19f719a01964190b18c218421790171216ae1657161a15db154114b4141a136612d91275120511d3112c10fc106510290f9c0f1e0ea00e610d930cf90cba0c7b0c170c010b330adc0a5209c50954091708ff087207cb075a06f40690062a060505e0054604ed0496042303bd0325029b0210018600fb007d0000) else (0x6942000ff07c83901820be05e02ec16c0aa04f823f4a10007c83d81c80c105f02f41760b78003e41ec0be05c02dc1620a905282674a10007f83f41f20e405f02dc160040d284001fe0fc07c83bc1d00e407082f81700b705482980fb88834a11002800c00400110074001fe0fd07703901bc0be0516941bc0be04f8247a01bb434a12e072013c07c03001780b74a0ff060827c123a507f83901820af048da60880140060029010004401dd00e2e554097013c07c03001780b401dbb8d8a06102f807f4a0e106c82f817a0b604f827411fa508003841bc0d1064830417a0b7054827f771b14b4c11e02780f804001f0076ee362969823c05e01f008003e00ed283fc1c80e1057827e5e0ea04081f40f407503701ac0b603e01d80ab4a0e406082c4123a5067830417c09fd281f808003f01d00d806601ec905d82e014a0a004f826c13208fe807203601920c60446cc34a10007f83e41c80c1056827c11fa507f83f41ea0c105e02ec1720aa04f81d6000be05c02b414a0a00206cc34a0f807a8392000ff07c83041680b305802b4140040d285381c80e006702780dc06d03301900c00500075a70d282e813c03f017da70d282d813c03f017ecc1c009e03000fc05fb30d284b81c806e01f00c005e02900769425c0e405d01b807c03001780a401d69c3661a508802780c205001f80c005e0110076942200e004f02400e206002800a401da508003fc1ea0e4070833c17d7007a83c01c80c804001d40e206e02800c005355025e0ee06f033c11e08402880ec05e02900f8044013a507203380e206f017dd10d280b0051a502a80b0051a50b004041fe0c1040014005802800f80478106941c00900388146aa069429c06e03201780a805002780b005000e8003fc1820bb05802b4140040d284001c20de0648280123a508003fc1c20cd06082474e86941fe0ce06082440e2051c441a501600a34a09001600a0021a7434a14e06701b80d406902a014005a01f00769c0d283a0182091026012005188caa81b30d284b80e206e01800bc05a01f00755409701b806e03001780b403e00ed3a17106702000dc06102a014004000eff07e83041760a90528280081a507f83f41820b605982a4141f80e006701f00e2051d3a0e006701c40a3a507f838419c0c104881c40a3a507003381820a904881c40d2051,0x1a8719e2196418e6186817a9174316df16a2162215e5159b153514b514761405137a13071294124a11b21175113810d41064101b0f9d0f120ebb0e7e0e000d5b0d0f0cc30c790bfb0b7d0ae30a650a01096908b5086b08390809077e07320698063405dd0586052004ee04b1041703b1031702a4022401c1015d011400d500710000)) else (if page < 15 then (0xd6205a02b0153a0840418207c03c6b00d2833803e00fd28154074036ddc6c502d015b4a0e4068030412208ed2839019e0c105f02be9c07203701780b4054028013c04401b00b803b4a0e005602a00c1e00e5067024010006e01800bc0500200075a60d985001800a804000f806002d0140082000ee05f02cc15e0a50500244081b20d282e81676983661a509604001fa0e407083701820be05e82dc13e03001680a8023e00ae04800c7c010006e02800f806002f014808002200ecbc1a507203841820be054827c074036e0662207802b80dc05001f00c0050020008803b5803c019c090028e220d2839015c07c03c01b80a004f01f00c0052020008803b4a0e105f027c11da5077039017c0b0057823b1103c015c031017e220d281973015807d03881b7b81c80de068033c14a08eee072038419e0a5048823b8183c01d40e403680b71103c015c03101662207802b8062028ce06402400e2051e821a507e83841820bd05481e33815c01f007e700bc03e00fd283b81c80be05782474a0e105f02bc13ff80ae05401f00e2031d982a00740360146cc12003a01b0043660ac01d00d80592e03701680ac03e01b80c005e02d011003b771b14b4c06e02f00f805e029012808003e0110076941c80e10678304123d00d8a1a507201b80bc03e01800bc05a02000f803b4a0e4067830415c06000f803f4a0fd07083781a00c1f806402a00e2069d282d815c02e00f807002fe00cc06402b01000790370140060020008803b4a10006082f81660b005682834a10006082f81660b005482834a0ae02d015805de00ae02080c6b502b812001f007f03311155025c0f005701b807c030014003b2f069417404101e80a2000fd07d03b01c20cd05e670330120071028f030b803c01900ac04001e40dc0500186ee078033812005e01f00c004001ff00386941fe0fc07c03bc1c80e106082f815209f03ee942000fc07d03e41d00e407082f81760b805b02a814009f04c823c1110007f83e81de0e406f03701b20cd064030417c0b7056028812008f,0x1758172616e716a81678164615fc15b2151a14dd145313c613551325123d120e11841104106a102b0f6a0f2d0ed60e970e720e360de00d8a0d3e0cff0cc00c840c1e0bef0bc00b760b390af00ab30a760a3909ae090708bd081607b20768072c06d5063e05da05760539050a04cb043e03f2039b035f02df026c025701bf00d90000) else (if page < 16 then (0x65e0d282d813c04101fff83f417c0bb055027c13b5f812004f007eb1078038018008003701500a004f01f00c00520200076b12aa04780bc05401f00ec04001f0077e0338198071036813bc01c80ce05702b00df6007803801a20cc06402b812208003700f805e02c014008003fac4b4c16004001840a8050026812404001ff006603200da06903200b0051fe0fd07c83d81c80cf063828bc016c0ae03780dbc01c80cc05701bc0c804cf006602b80de06d016dd1078039015c06fd6216004001f40c205c02a014009202000fdf80d280b0051c08d8a5a60b00380100050026812404001ff0072032015c06f03201238b83e015c07803881bf8b83e015c07103781a4093b30d282b808203f00fdf9078039015c06f0327603a81b40cc06582f01600add986941f80f50727c03dc18e0b6f007603801b80d1067032812008cd284001fe0ee07202cc13ffc0f00107803901c20d005f827c103a5072034019e0c1048eee36284bc19e0c906381b80d006702f809ae884b81e00e406082fc0dc03001780a401d55023c0b602f00f807602000f803b4a0e4070033815c07c03c01b80c003e01800a404001fd2833815c09e007da60b081a00c205e028012407c03b01b808003e007b501100280134060029010004401dac4b4c0fd07083740a801f00df4038b9b14b4c111077037819e0c004f024011c08404081bc0d005002680f807603301800a404001f0088022e804401e009e0480140052020e406f034019e0af052e941c80d00578280123bb8d8a12f075033c19a0cb03701b00d605f01578038019c0ae04f01b80c005101f00c00500200074b00d803b01800b405401d008e232d306cc1e0090037014006002f016808003e00eb4c110048014006002f0168082e8069422009e048014006002d0106941ca02c01469415c02e01600a2980cc038817c0b604d01680472f96982c00d104882000c205e02a0140041c0c36417007802000dc05001800b6aa03c0180080037014005e02d0100047589698aa808003881b80c2054028013c052020008e5f0d285801ca0c105802bc12208003081780a0020b803c01820be05802b015009104001b80a003001474038b9b14aa814e03701b40bc050027803ba01c5c0e206f027d841e00c004001b80a003e0148082e00f004001940a0030d2833c17c09f048f8033c18008f,0x1ab31a671a1119df192b18ab18621819174d16c0165d15fa15be1568151f14e0145314211394133e12f21299124f120311a01163113410c4106d104b0ff50fab0f1e0e910e1e0d6c0d2f0c880c150baf0a5209ec09a3095908bf081b07b7071006aa0637060705ca056604d9046603e6033f029801f30166012700b6006c002f0000) else (0x35886942f81780b004b81e00e406082000dc05001800a00417c04001f40d806b030813407602dd625d00d285801ea09e04001d40c205001070309703c019c0ae04f01b809c03e01800a35886942c00f5072030415c09e04882000ea05002700b8041e00e405f02000dc0500107e03c01c80c105702440da04e0176941fe0fd072030417c0ad048c001fe0e406782f814408ed625d00d2858013c08003e81840a0020f0072024010006e0280082e20f007202e815c09e04801b80a003e014808001da50b882e816c0ae04f02400dc06402800f8060028010003b4a0ba03580bc056028d2844015c09e048014006002e01400834a0ff072030415c090027003f4a0ff06082f813e08ef007202000dc04f0107802b813c031014007b4a0ff07203841820be0580283fc1e00c1048014409ffe0f007203841820be054027ffc1e00e407083381820be05b82b015209f04800434a0ff06082b809e00fcbc1a509703fc1c80c105802800dc03001780a403e00e8083fc1ea0e406082d32f06cc34a12e07201b806002f014807c01d978aa81a509703fc1c80c105802a414006e01800bc05a01f00765f2d304402000e106f02800e2050018008002200ed625a607802000dc061028013c060028010004401de00e405782000418881e0031008dd107803900de04fd283fc1c80e106082bfc01c80c004000834a0ff05f027c12208ec445540d284400a00300178080023ac4b4c16004001e40c205e02a0140041ac4b4c16004001f40c2054028008003fa508f02d815c04f01f00b804001f00769423c0b602780f8058028010007c01da507f82ec13e091d6255408f01780a803e01b808003e00ead40ae048013c01fa508802d812005001b00c004000e,0x13ce130d129c120f118210c1106b0ffb0f970f400ec00e6a0dc50d060cbc0c3e0bda0b900b470afe0a9a0a5109ee094a0900084c0802077506a706000559051d04eb04ac0462042603dc036902e9026901eb016d013000b000710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1069 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4038 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000110000010000000000004000000000000001001000000002000000000000000100004000000100000001010100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4039 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4039 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4039 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4039 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4039 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4039 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4039 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4039 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4039 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4039 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4039 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4039 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4039 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4039 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4039 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4039 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 45, refAt (1024+i.val)<4039 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1069) : refAt i<4039 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4039, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1069) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4039, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1069
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b8195805ee0756017b81da805ee0926017b8245805ee097a017b8242805ee06d2017b815f805ee08d6017b8236805ee0d2e017b8241805ee0c7e017b835f805ee0d82017b8142805ee088e017b81d6805ee104e045e80a5c1204029702b500a5c0da40297038500a5c0a3c029703eb00a5c0f3c0297074d00a5c0fe40297070700a5c19f4029706a500a5c1d8c0297063700a5c1324029702b300a5c0cac029703b500a5c0eac0297003900a5c052c02f7041b00bdc0c3c02f704a700bdc126c02f7048f00bdc124402f7048700bdc12ec02f704bf00bdc120c02f7082500bdc119c02f7045f00bdc197402f7082700bdc0a140cd1015f81478057e0e0e015f82408057e056a015f81b48057e0756015f81638057e0e86015f83258057e07d2015f812e8057e07c605ee80a5c0c440297048100a5c0ad4029702b300a5c00e40297076300a5c0a3c0297070700a5c0e140297032b00a5c0eac029703b500a5c124c0297048b00a5c12f40297048500a5c18dc029704c900a5c0da4029703eb00a5c0f3c0297067d00a5c1d340297047d00a5c0fe4029700f500a5c0afc0297046b00a5c11b40297048300a5c1974029706bf00a5c1b040297028500a5c111c029703ad00a5c209c08bd0105824080416056a010581b480416075601058376804160dae010581f0804160f860105822c8041608ee01058173804160f72010581678041608ce01058253804160936010583a98041610520105834c80416104604268039c20dc00e7081d0039c205400e707c70039c1c1c00e704810039c0eac00e703b50039c11c400e704970039c128c00e702b50039c0e1400e703690039c0acc00e708450039c213c00e705050039c0ae400e7045f0039c118400e7034f0039c057c00e700730082c0c3c020b04790082c129c020b03eb0082c0f3c020b07c30082c1044020b05f10082c126c020b02150082c1244020b04a50082c1d4c020b01550082c054c020b06b10082c04cc0fd9007380af801ce09020073840a801ce0f8e007381d5801ce109e00738282801ce057200738230801ce066e0073822f801ce03d200738142801ce108a00738376801ce106e0073840e801ce0e0e0073831b801ce09920073815a801ce070a007381b4801ce083600738188801ce0802007380a5801ce02e20073841a801ce0e8a0073824d801ce093a00738253801ce08ee007381f5801ce079e007383e1801ce0e5600738208801ce0be20073810a801ce08fa0073823a801ce095200738082801ce0f3600738428801ce089a00738039805ee030a017b8090805ee023a017b8321805ee10ae05e68082c106c020b047d0082c0404020b07070082c1204020b02b50082c0e14020b02b30082c0cac020b00810082c1aac020b07f10082c12ec020b01110082c120c020b04670082c11240fed0101808080416020a077e80b8c120402e302b300b8c118402e3034f00b8c1c1c02e302b500b8c0e1402e3036900b8c055402e3015300b8c1e5402e3069900b8c126c02e304a700b8c11dc02e303eb00b8c0f3c02e307c300b8c104402e305f100b8c08540fd9014b820d8052e0622014b82008052e02be014b82408052e102a014b83e38052e0756014b84278052e0a0a014b815c8052e08c2014b822f8052e03fa014b80f58052e056a014b81b48052e108a014b81f08052e0dae014b83768052e106e014b840e8052e0786014b83838052e070a014b81598052e04e6014b82228052e0cc2014b82a58052e029601718029805c600a201718041805c605ce01718428805c6109a017181f5805c6079e01718395805c60822017182f8805c602f20171808a805c6055a017180f1805c60c9e0171823e805c605c601718321805c60a22017181e6805c601f201718284805c6054e017182d0805c606f6017181ba805c6050e05f680afc205402bf07c700afc213c02bf01e900afc0a1402bf048100afc211402bf06ed00afc207402bf02b500afc0e1402bf02b300afc0cac02bf03b500afc0eac02bf016100afc061c02bf003700afc057c02e3030f00b8c129c02e3049b00b8c123c02e3049100b8c1d1c02e3048700b8c1ae402e304bb00b8c12fc02e3048300b8c119c0891015f80c38057e04e6015f80b08057e02ce015f80bd8057e0902015f81598057e102a015f83e38057e0756015f84278057e0a0a015f815c8057e08c2015f81a78057e066e015f822f8057e03d2015f80fe8057e03d6015f81428057e108a015f83768057e04ce015f841b8057e103a015f83838057e0c6e015f82648057e056a015f81c28057e06d2015f81958057e076a015f820d8057e10a2015f81888057e0106015f835c8057e0802015f81328057e0f72015f83ba8057e07d6015f81e78057e0e56015f82f88057e042a015f823e8057e10aa015f82438057e091e015f824d8057e08e6015f824e8057e08ea015f82548057e007a015f80928057e0b86015f81908057e00ca015f82638057e0736015f82a88057e098a015f80af805c609b2017182e8805c602c601718321805c6012a017180b880f3202c700fb03f04057e02be016380b180c56062a0317818b8108e084604d582e78135609aa085981498216601f20859813f82166054e0859821081862030f016700c3c1204030f081500c3c1f1c030f03ab00c3c213c030f050500c3c0ae4030f046100c3c117c030f084500c3c1bb4030f083700c3c2074030f070700c3c061c10b30745042cc126c10b304a7042cc0c3c10b30477042cc106c10b30851042cc1cac10b3047d042cc020410b306ab042a4061e02c20187840a8061e0f8e018784278061e03d2018781428061e0902018784228061e0dda0187840e8061e0756018781da8061e08e20187815a8061e070a018781598061e0656018780c382166061e085982538216609360859824c82166091e08598248821660d320859802d82166090e085982e28216609760859825f8216609060859823381122030f0187042cc058410b30167042cc05ec10b30481042cc21641029) (ReplayFast.packedGroup 4 0x2382408008e056a002381c28008e0566002381958008e0756002381da8008e106e002380398008e051e0023840a8008e0f860023823b8008e094e0023824d8008e091e002382438008e0976002383838008e0f8e002383418008e060a002380788008e05f60023840e8008e05ce002383a98008e0606002382388008e092e002382518008e08f2002383768008e059e002380808008e07aa0023822c8008e08ce002383dc8008e0eea002381b48008e07c20023836b8008e020a002380b08008e0226002381398008e0a96002380cd8008e0ad2002382bf8008e04be002380ca8008e0762002382328008e07ce0023825b8008e06da002381b78008e007e002380118052e03c2014b82918052e099a014b82ad8052e052e014b81078052e050e014b81518052e0b36014b80ac8052e0526014b814f80ea2020b028f0082c1c1c020b04810082c0eac020b03b50082c11c4020b02b50082c0e14020b03690082c0acc020b032b0082c04140297076300a5c20ec0297015f00a5c0fac029703cf00a5c19f40297074d00a5c1a94029703f900a5c052c02f7017b00c3c03d4030f02d100c3c11f4030f02eb00c3c0b54030f041b00c3c069c030f030f00c3c0b74030f04a700c3c126c030f048f00c3c121c030f04bb00c3c120c030f046700c3c1a3c030f063f00c3c127c030f028500c3c1af4030f044700c3c209c08bd017b83b1805ee0e0e017b8240805ee056a017b81c2805ee0566))
def a0 : List (Nat × Nat) := [(17,0x3c01c809104001b8052020), (57,0x1e00e404001b80a0020), (128,0x6b1030817c0a801f), (130,0x12e07f83c01c80c105701b80a204e), (175,0x3fc1e00ce06082400a204e), (177,0x1ac42c008003e81840a8050026812404001f), (184,0xe061b20b803fc1e00e4060824410006e0280138060028)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30f02534008e103a0023840a8008e0f8e002383838008e0902002381d58008e076a002382388008e092e002382518008e0c6e002382648008e056a002381c28008e06d2002381598008e06560023841b8008e00e6002381478008e020a0023803d8008e02c2002380118009e0ec60027841d8009e02be002781f58009e079e0027833e8009e0e9a002783528009e07f2002782008009e004e00ed8076803be061e00ef8253803be093600ef8247803be0ea200ef8248803be0d3200ef8243803be097600ef825f803be090600ef8314803be08d600ef8234803be01ea00ef8077803ce01e6011b823e8046e0602011b817e8046e0252011b83348046e04b2011b812d8046e104e011b833f8046e0c32011b822f8046e0262011b835e8046e02b2011b836e8046e0236012d8262804b60bce012d81cd804b60402012d802f804b60f52057a8094c01cc025307070094c008c025304810094c0ad4025303850094c0acc0253032b0094c0eac025303b50094c03b40253030f0094c129c0253049b0094c123c025304870094c12ec025304830094c11ac025300f50094c2054025307c70094c0a3c025308370094c057c0253067d0094c03cc025302fd0094c03bc025303010094c11f4025304710094c125c025304a30094c18a4025304690094c119c025303690094c0fac025303cf0094c1d34025303f90094c12fc025300270094c1a640253081d0094c1244025306a50094c20ec025307630094c04140253007f0094c01ec025302850094c07ac025301e90094c1b740253049f0094c12640253005b0094c04a4025b01490096c1e94025b04250096c0094025b05ab0096c00bc025b002d0096c1ddc025b03d70096c0cec025b00470096c00040bfd012980b0804a60e0e01298240804a60c6e01298264804a6056a012981b4804a60756012980ac804a60e9201298096804a60416012982f3804a60af60129802481f0201db00270076c120401db02b50076c0da401db03850076c1f1c01db08150076c20dc01db00730076c008c01db015f0076c0a3c01db03eb0076c0f3c01db074d0076c0fe401db07070076c19f401db06a50076c207401db083b0076c1d8c01db01050076c058401db007b0076c0acc01db032b0076c0eac01db03b50076c124c01db048b0076c12f401db04850076c18dc01db04c90076c106c01db047d0076c03b4025300f10094c03d4025302c50094c0b0c025302bf0094c11b4025302c90094c0aec025306970094c04040253003b0094c00a4025306690094c09640253025b0094c19fc025302cd0094c04c4025301590094c046c025304c50094c179c0253039b0094c08040253005f0094c15ec025302890094c0824025304d70094c05f40961002782408009e0e0e002780118009e00e60027840a8009e0f8e002781478009e106e002780af8009e0cfa002783528009e08020027815a8009e06d2002781c28009e07d6002781e78009e0e9a002781fc8009e103a0027841d8009e0ec6002780828009e02c20027803d8009e0756002781da8009e08e20027824b8009e09460027831b8009e0992002781598009e06560027801c8009e0296002781878009e094e0027824d8009e091e002782488009e090e0027825d8009e097e002782418009e0c52002782358009e08d20027807a8009e01de002780798009e08fa002781808009e05fa002780078009e0cd20027812c8009e04b6002784138009e0cfe0027830c8009e08be002780918009e0d7a002780ac8009e0dba002780948009e098e002781cd8009e0416002782628009e0af60027802081f02001f07070007c03d4001f04810007c1f1c001f028f0007c19f4001f00f30007c0bf4001f00ef0007c0c04001f02b50007c0e14001f02b30007c0cac001f03ab0007c0ed4001f049b0007c123c001f04870007c12ec001f04830007c119c001f03690007c0fac001f03cf0007c1d34001f03f90007c12fc001f007d0007c01e4001f007b0007c11c4001f02850007c07ac001f05050007c07f4001f01e90007c127c001f02b90007c1264001f003d0007c1abc001f05a70007c05bc001f05cf0007c024c001f04250007c0ca4001f000f0013c16ac004f002701eb405be0902016f815a805be0566016f801c805be0802016f81c2805be079e016f8383805be0c6e016f8264805be023e016f8091805be098a016f830c805be0c9e067a80a5c1204029702b500a5c0acc0297003900a5c0da40297038500a5c1f1c0297081500a5c20dc0297007300a5c008c0297015f00a5c0a3c029703eb00a5c0f3c0297074d00a5c0fe40297070700a5c19f4029706a500a5c20740297083b00a5c1d8c0297010500a5c05840297007b00a5c0cac029703ab00a5c0ed40297049300a5c122c029704bd00a5c12140297063700a5c13240297041b00a5c11f4029700ed00a5c03c4029700f500a5c0b14029702c300a5c0afc0297046d00a5c0b24029702bb00a5c04040297002900a5c19a40297025900a5c096c0297067f00a5c0b340297012300a5c05640297012900a5c131c0297039b00a5c082c029704c500a5c15ec0297004100a5c0a1c029701ff00a5c134c0297016f023d400a6059200298142800a603d60029840280b02004707c70011c20540047081d0011c20dc004700730011c0414004701610011c01ec0047028f0011c1204004703c30011c1c1c004703ab0011c0ed4004704710011c125c004704a30011c0ad4004703850011c0da4004702b30011c0cac004706ed0011c1b5c004703e10011c1f0c004702cf0011c1164004703030011c11e4004704770011c0b9c004707b90011c1a0c004704670011c129c004703d50011c0c140047049b0011c0a2c004700f10011c04040047048f0011c1d4c004702fb0011c121c004704bb0011c008c005302d30014c1a64005306930014c1a04005301970014c06c4005301590014c1614005305690014c04c4005304630014c0664005306870014c12e4005302590014c00a40297056100a5c0a140b59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x32b0039c207400e700230039c1f8c00e704bb0039c18a400e704690039c12b400e700390039c130400e702730039c152c00e707c70039c205400e706ed0039c12fc00e703690039c0f8400e706d70039c0a9400e703c30039c1c1c00e706370039c132400e7028d0039c0fac00e707c30039c1cac00e704110039c17c400e702150039c1f6c00e707e70039c049400e700270039c05e400e701110039c059c00e701510039c0d6c00e7012f0039c01cc01db04910076c0bac01db084d0076c126c01db02590076c078c01db04a70076c19dc01db05110076c0c3c01db02b90076c09fc01db041b0076c193c01db03110076c1f6401db04c70076c0f3401db039b0076c0d54098900738240801ce0756007381da801ce08e20073824b801ce09460073815a801ce070a00738159801ce06560073840e801ce0046007383f1801ce097600738314801ce08d200738256801ce007200738260801ce04e6007382a5801ce0f8e0073840a801ce0dda0073825f801ce090600738233801ce0e0e0073831b801ce09920073809d801ce0c2a00738224801ce0ca600738188801ce08fe0073830d801ce0dca00738425801ce050a06dc8013c1204004f03ab0013c0ed4004f04710013c125c004f04a30013c0ad4004f03850013c0acc004f032b0013c2074004f00230013c1f8c004f04bb0013c18a4004f04690013c1c1c004f06370013c1324004f07dd0013c1854004f04910013c0bac004f049b0013c1fbc004f) (ReplayFast.packedGroup 1 0x39c120400e703ab0039c0ed400e704710039c125c00e704a30039c0ad400e703850039c0acc00e7))))
def a1 : List (Nat × Nat) := [(7,0x1c0ccbc12f078039019e0c105f814406002f014808002200e), (17,0xf007202000dc020), (19,0x5801e00e407002000c8050026812404001f), (20,0x358955023c0ff06082fc12005e010007c02000e), (57,0xf0072033c12208002800c0052020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7070039c120400e706370039c132400e702b50039c0da400e702b30039c185400e7060f0039c0d3c00e707850039c118400e701670039c0ae400e706a7033b401c609020071815a801c6070a0071840e801c60046007183f1801c6056600718195801c60f8e0071840a801c600de0071825f801c6004e00718146801c61076007181f5801c6097600718241801c608d6007183b1801c60e0e0071831b801c609920071801c801c60dd20071830a801c6006a007181888014a00df01ef036a4014e0836005381878014e094e005382408014e0756005381da8014e08e20053824b8014e09460053815a8014e070a005381598014e06560053840e8014e0046005383f18014e0976005383148014e08d20053840a8014e0f8e00538029801be0dca06dc8034c1c1c00d3013b0034c04e400d304810034c0eac00d303b50034c11c400d304970034c128c00d302b50034c0e1400d302b30034c0cac00d307e30034c12ec00d306290034c11a400d304ad0034c00e400d304c10034c194c00d3025d0034c19f400d306770034c085c00d302130034c0ae400d307db0034c1f9c00d3045f0034c118400d3000b0034c049400d306b30034c054400d301eb0034c04bc00d307e90034c190c00d3003d0034c02540b9d005381528014e0902005381d58014e076a005382388014e056a005381c28014e050a0053805a8014e0166005383f48014e0932005382238014e075a005384138117a004f00230013c2074004f07070013c1204004f06370013c1324004f03b50013c0eac004f02b50013c0acc004f00730013c01dc004f04910013c126c004f04a70013c0c3c004f041b0013c0c44004f00270029c1fcc00a702e70029c09dc00a706730029c00e40f35002782408009e07560027840e8009e076a002780118009e0e0e002780398009e00ee002782488009e0936002782538009e061e0027820d8009e06220027809f8009e02860027815a8009e070a002783f18009e0566002781958009e0f8e0027840a8009e0dda0027825f8009e0976002783148009e054a0027831b8009e0992002781b48009e07d6002783e18009e0e56002782088009e0be2002780138014e042a005381758014e05c6005380bc8014e022a0053808b8014e030a005381728014e01da005384248014e04b6005384138014e08be00538029801a604b2006983cd801a605de0069813b801a6007600698038801a600d2006f8037803be01f600ef82a0803be0b2e00ef82e4803be051200ef81b0803be055600ef81a4803be0afa00ef82f3803be098e00ef82b7803be0ae600ef8258803be053a00ef8205803be07ee00ef81b38153200a707070029c01dc00a704810029c0ad400a703850029c0da400a704110029c0fac00a702a50029c17c400a702e30029c1cac00a702eb0029c0eac00a703b50029c124400a7049b0029c129c00a7030f0029c106c00a703110029c0c4c00a708490029c096c00a707d90029c03e400a707c30029c085400a702e50029c04fc00a701430029c1b5c00a706370029c132400a702b30029c09cc00a700390029c014c01df00510077c152c01df084b0077c1cdc01df00fb0077c0f3401df05a10077c0a9c01df03550077c0cfc01df02870077c15bc01df04c50077c1c6401df057d0077c0aac01df039b0077c0a5401df05c90077c141c01df028303e8403b60c5200ed8240803b6075600ed81da803b6092200ed824d803b6094e00ed8187803b6020200ed808b803b6022200ed8241803b608ce00ed83e3803b6050a00ed80f5803b603d200ed83f4803b605c200ed8402803b60f6e00ed81eb803b6063e00ed82f2803b60b3a00ed807e81c8200e700230039c207400e707070039c120400e700730076c03b401df06ad0077c1fcc01df027703cd403b600e600ed8240803b6056a00ed81c2803b6103a00ed8011803b60fc600ed8159803b6065600ed83e3803b6102a00ed8376803b6097e00ed81b4803b6075600ed81f0803b60dae00ed81da803b608e200ed824b803b6094600ed825d803b60c5200ed8234803b6095a00ed8152803b6078600ed8157803b60e0e00ed831b803b6051a00ed81f5803b60f8600ed8395803b6082200ed82f8803b6042a00ed8013803b6022200ed80b3803b6030a00ed83c2803b60fa600ed8260803b60fb600ed83f3803b60fbe00ed8244803b604ee00ed83f2803b602a200ed81a8803b60fae00ed812d803b6039a00ed833b803b60ba600ed82b0803b60a2200ed815c803b60fd200ed8142803b603d200ed8327803b60ad600ed81b9803b6096e00ed8012803b601da00ef8175803be05c200ef8177803be10ae00ef8275816da01db04810076c0eac01db03b50076c11c401db04970076c128c01db02b50076c0e1401db02b30076c0cac01db081d0076c008c01db07e30076c12ec01db06290076c11a401db04ad0076c120c01db04670076c1c1c01db06370076c132401db04490076c185401db059f0076c0c4401db06e5023f4009e09020027840a8009e0f860027810a8009e056a002781c28009e06d2002782088009e0f8e002781f58009e0046002781528009e0be2002783958009e103a002783f18009e0566002781958009e0dda0027825f8009e0976002783148009e004e00ed8187803b6083600ed8076803be08fa00ef8171803be0fde02e48013c1204004f03ab0013c0ed4004f04710013c125c004f04a70013c12ac004f04a50013c126c004f07510013403b6090200ed840a803b60e5600ed83e1803b6056a00ed81c2803b6103a00ed8011803b60fc600ed8159803b6065600ed83e3803b60dda00ed825f803b6097600ed8314803b60e0e00ed831b803b6099200ed820d803b6062200ed823e803b60c2a00ed8080803b60ea200ed83cb8126a00e700230039c207400e707070039c120400e706370039c132400e703b50039c0eac00e702b50039c0acc00e700390039c01cc01db06ad0076c0b9c01db04910076c19cc01db049b0076c0c4401db04a70076c106c061d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5380118014e0fc6005381598014e0656005383e38014e102a005380378014e097e005380138014e051a0053841d8014e0976005382418014e08d6005383b18014e0756005381da8014e08e20053824b8014e0946005383148014e08d2005382568014e0e0e0053809c8014e027600538029801a600d200718039801c606220071823f801c608360071812e801c60cfa00718187801c60cee0071810b801c6042600718253801c6057200718255801c6094a0071824d801c608be00718230801c60c3a007183a8801c60d3200718359801c600ea007180ae801c60982007183f2801c60036007180f4801c60ca6007180a8801c6093200718090801c600b600718321801c6014a05be8034c014c00d304810034c1f1c00d308150034c207400d300270034c0a3400d3083b0034c0ad400d303850034c0acc00d3032b0034c008c00d307e30034c12ec00d304830034c11ac00d307630034c0eac00d303b50034c11c400d304970034c128c00d306290034c11a400d304ad0034c1c1c00d306370034c132400d300390034c1ba400d306150034c016400d3015d0034c01a408fd005382408014e056a005381c28014e103a005380118014e0fc6005381598014e0656005383e38014e102a005380378014e097e005380138014e051a0053841d8014e07d60053825d8014e0906005382358014e0ec6005380388014e00e6005381888014e083600538029801de061e0077801a801de094e0077824d81bd200e7) (ReplayFast.packedGroup 0 0x5382408014e056a005381c28014e103a))))
def a2 : List (Nat × Nat) := [(19,0x1e00e404882000a0020), (41,0x3c01c80cf040014005e020), (55,0x1a507f833c18209f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c90031c126c00c704190031c123c00c704870031c12ec00c704830031c119c00c704490031c197400c7007b0031c058400c706dd0031c055c00c7012b0031c131c00c7039b0031c090c00c704c50031c15c400c700410031c0a9c00c702370031c134c00c7033b02594009e0e0e002780418009e04f2002780118009e0562002783e38009e0902002781d58009e076a002782388009e092e002782518009e00de0027833b8009e08320027815c8009e08be002782308009e066e002782348009e095a002780138018e0e4e006380348018e00c600738188801ce08fe0073820d801ce0d6600738187801ce050a007380f4801ce094e0073835c801ce09360073803c801ce091e0073824381eba00c707c70031c008c00c700270031c01a400c704810031c01bc00c704190031c09e400c707270031c1c1c00c700830031c0ad400c702b30031c00e400c703850031c0f3c00c703eb0031c0ac400c706370031c132400c703ab0031c0ed400c704710031c0cac00c704010031c018c00e7047d0039c1ad400e7041b0039c01e400e7030f0039c129c00e7049b0039c123c00e704870039c12ec00e704830039c119c00e7065d0039c0a1400e700b50039c111c093d006383e38018e0046006380138018e00d2006382408018e00de0063820c8018e04f2006383938018e05620063833b8018e0572006382308018e066e0063822f8018e0e0e006380418018e056a006381c28018e0566006381958018e0756006381da8018e0926006382458018e097a006382428018e0cfa006383598018e042e006381098018e050a006380f58018e03d20063835c8018e10860063803d8018e00f20063803e8018e011e006383d78018e1002006382438018e007a006382478018e09360063824e8018e094e0063823a8018e0952006381878018e0c3e006380928018e08d6006382368018e02ae006383de8018e026a006383218018e02ee006380b98018e0b9e006382c88018e001a006380038018e067a006380198018e0782006381eb8018e0efe006381308018e00c600738009801ce068e04ce8034c120400d3006f0034c106400d302790034c1c9c00d303ab0034c0ed400d304710034c125c00d304a30034c0ac400d306770034c0ae400d304610034c0cdc00d304690034c12b400d3045f0034c0f0c00d302b50034c0e1400d302730034c152c00d307070034c020c00d302b30034c00e400d303cf0034c0fac00d306370034c132400d303690034c0cac00d306d70034c0f8400d307c30034c1cac00d304110034c17c400d306a10034c085400d3047f0034c11f400d308490034c0bf400d303010034c100400d3041b0034c0a1400d301eb0034c049400d3030f0034c1ae400d302f30034c129c00d3007d0034c023c00d301610034c00f400d3049b0034c055c00d3048f0034c04d400d3012b0034c121c00d3030b0034c190c00d304c70034c12ec00d3064f0034c05dc00d301730034c0e6c00d302430034c120c00d305cf0034c164400d305170034c15c400d304670034c097c00d300070034c09a400d307cd0034c155408c9002782408009e0756002781da8009e08e20027824b8009e0946002783e38009e0046002781588009e0cee0027815c8009e08c20027819b8009e08d20027822f8009e00de0027820c8009e0e0e002780418009e056a002781c28009e079e002781f58009e0566002781958009e031e002780c58009e0c86002782008009e06220027820d8009e0dca002781878009e094e0027824d8009e091e002782438009e0976002782418009e08ce002782248009e004e00698235801a60e5a00698142801a6016a006982238127a004f02b50013c0e14004f02b30013c0cac004f03ab0013c0ed4004f049b0013c123c004f04870013c12ec004f04830013c119c004f04490013c0f0c004f02730013c152c004f04710013c0da4004f06d70013c0f84004f04110013c1a84004f08290013c2124004f04990013c01ec004f02850013c07ac0f79002383e38008e0e0e002382408008e0c6e002382648008e056a002381c28008e06d2002381598008e06560023840a8008e103a002380118009e0fc60027825d8009e0906002780298009e004e00698147801a60f860069833e801a608d600698352801a601ea00698175801a60c2a00698307801a600720069816e801a6079602d48029c1c1c00a704810029c18dc00a704c90029c0ed400a703ab0029c0ad400a702b30029c1ab400a707f30029c0b9c00a704910029c09dc00a7049b0029c1e6c00a704a70029c00e400a7030f0029c19cc00a70311020d4009e09020027815a8009e070a002781598009e06560027840e8009e0046002783f18009e0976002782418009e004e005382358014e0ec60053840a8014e0f8e005383838014e0c6e005382648014e06d2005381da8014e0756005380378014e00a600698248801a6093600698253801a6061e0069820d801a6062200698200801a600e200698087801a600b20069803a801a602ba00698034801ce05d60073812e801ce0cfa0073833b801ce042e00738109801ce057200738171801ce05ca0073822f801ce08c200738359801ce03d6007380f4801ce0fd200738170801ce00e6007783cd801de0fca0077800d801de02a2007781a8801de0242007782f3801de0c86007781b1801de014a05be8039c1e1400e704010039c1c1c00e704810039c18dc00e704c90039c002c00e701250039c054400e7035b0039c04bc00e704c70039c190c00e7039b0039c025400e704c50039c0d5c0b9d007183b1801c60902007183d7820f200d304810034c0ad400d303850034c0acc00d3032b0034c207400d300230034c1f8c00d304bb0034c18a400d303ab0034c0ed400d300530034c124400d3049b0034c129c00d3030f0034c1f1c00d308150034c01bc00d304bf0034c040400d3041b0034c0c4400d304010034c0c4c00d307070034c211c00d3080f0034c0bbc00d307d90034c1df400d3064f0034c19dc0571) (ReplayFast.packedGroup 4 0x13c008c004f02b10013c1f1c004f07070013c1204004f03ab0013c0ed4004f04710013c0ad4004f03850013c0acc004f032b0013c020c004f00270031c1e0400c708490031c0a1400c700630039c01cc00ef0401003bc0c4400ef041b003bc0c3c00ef04a7003bc126c00ef048f003bc121c00ef04bb003bc120c00ef0467003bc11ac00ef03db003bc1bd400ef0079003bc1ae400ef05bd003bc07c400ef003d024f401ce056200738240801ce056a007381c2801ce0f0200738424801ce050a00738383801ce08aa007380c6801ce0322007380c9801ce01060073813c801ce079e007381f5801ce056600738195801ce0756007381da801ce092600738245801ce097a00738242801ce0c320073830d801ce0c9e0073815c801ce0f920073820c801ce0e2a0073835d801ce00f20073835a801ce0c42007382b8801ce03ae007383128146a00c707c70031c008c00c702b10031c120400c702b50031c0e1400c700270031c1e0400c708490031c0a1400c703eb0031c0f3c00c7074d0031c1c1c00c704550031c063400c701910031c064c00c700830031c0acc00c700390031c0eac00c703b50031c11c400c704970031c128c00c706370031c132400c703690031c0cac00c705f10031c1d2c00c702150031c0bf400c7047d0031c0c1c00c703090031c0c2c00c703010031c049400c7041b0031c11a400c7064f0031c0c3c00c704ad0031c0ae400c704a70031c11fc00c7))
def a3 : List (Nat × Nat) := [(17,0x780390100020), (19,0x78039019e06e02800bc052020), (41,0xf0072033815c06f), (52,0x7f83c01c80cf060824410206e030014005e029), (56,0x5d008803c015c09e048014005c020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x182538000609360001800780006091e0001834c80006090e0001802d800060976000183d28000609060001836e80006084a0001823380006004a000182d580006005e00018016800060eee000181eb800060676000180008009e008e05fe8010c09e4004302b10010c1c1c004304810010c1c5c004307630010c1d4c004304550010c1cac0043049b0010c19dc004304a70010c0ae40043030f0010c117c004304610010c106c004303110010c11f40043006302004007e004e001f83e38007e0902001f815a8007e070a001f81e78007e07d6001f80118007e0562001f83838007e0756001f81da8007e08e2001f824b8007e0946001f81598007e0656001f800f8008608aa002183c0800860326002183a68008610920021814280086004200778188801de083600778187801de094e0077824d801de091e0077834c801de090e0077825d801de090600778314801de08ce00778234801de095a0077823f801de0e9600778109801de0f4200778235801de094a0077803c801de02ba007781ed801de0266007782e2801de02ae0077802d801de0c8a007780f881262004307c70010c008c004302b10010c1204004302b50010c0e140043001f0010c1e04004308490010c0a14004307070010c11540043018d0010c0644004301930010c009c004302790010c0f3c004303eb0010c0acc0043032b0010c0eac004303b50010c124c0043048b0010c12f4004304850010c1004004306190010c186c0043064f0010c0ae4004307c90010c106400430021003bc1c5400ef0033003bc126c00ef04a7003bc0c3c00ef041b003bc11f400ef0621003bc15c400ef01d7003bc18940a350021824080086056a002181c2800861092002181428008607d6002181e7800860e9a0021813c800860e0e0021831b800860992002181b48008605660021819580086076a002181d5800860be2002183a580086042a0021817e8008608fa0021816a8008606020021820d80086034e002181878008605ba00218253800860076002180998008609360021824780086090e0021825d80086090600218233800860892002183898008602c2002180ab80086023a002182f380086098a002181508008600be0021811a800860ae2002183f5800860556002182be80086051204d6800fc009c003f0279000fc1f1c003f0481000fc0ad4003f0385000fc0f3c003f03eb000fc0a34003f0023000fc0ac4003f03ab000fc0ed4003f0471000fc0acc003f032b000fc01bc003f0419000fc007c0043083b0010c008400ef0311003bc106c00ef030f003bc129c00ef049b003bc123c00ef0699003bc121c00ef04bb003bc1e7c00ef0483003bc01e400ef0467003bc1a3c00ef049f003bc07ac088d00218240800860f8e0021813c80086051a0021800f800861076002180118008605620021833b800860572002182308008608be002180378008608320021801380086056a002181c280086079e002181f5800860e0e002181d580086076a002182388008608020021803180086004200778165801de08fa0077820d801de061e00778253801de0936007783ae801de050a0077805a801de088e049e8010c1204004307c70010c09e40043028d0010c007c0043083b0010c0acc004300230010c0ac4004306770010c0ae4004304610010c0d3c0043045f0010c01bc004304190010c009c0043067d0010c1acc004302170010c084c004302850010c07ac004301e90010c2104004300330010c126c004304a70010c0084061d00338240800ce056a003381c2800ce056600338195800ce076a003381d5800ce091e003383ae800ce090e00338235800ce097604828010c1f1c004301e90010c07ac004302850010c1204004302b30010c0d3c004302790010c1c1c004302b50010c0e140043032b0010c18dc004303b50010c11d4004304a90010c0084006704bb0019c120c006704670019c11ac0067061d0019c1d74006700790019c11cc0067068f0019c16f4006705c50019c157c006700490019c20fc09c9002183e38008603d2002180f580086050a002182008008609020021815980086069e0021819b800860e0e0021815a80086070a00218195800860756002181da8008609260021824580086097a00218242800860c6e002182648008606d200218243800860d56002182478008604ee00218099800860c5e0021823980086093a002180ab8008600f60021803c8008600fe0021804f8008600b60021809380086023a00218311800860c86002182f38008608d600218236800860052002180bf800860306002181508008609ae0021836c800860b7e002182d980086063a002183bf80086003a002180198008607ae0021819d8008607820021800280086008e05fe800fc1204003f03ab000fc0ed4003f0471000fc125c003f04a3000fc1f1c003f0023000fc0ac4003f0677000fc0ae4003f0461000fc0cdc003f0469000fc12b4003f02b3000fc0d3c003f045f000fc01bc003f0419000fc009c003f02b5000fc0e14003f03cf000fc0fac003f0707000fc0da4003f032b000fc18dc003f07c3000fc1cac003f0411000fc17c4003f0215000fc2124003f0285000fc07a4003f0073000fc0c44003f047f000fc1b94003f018f000fc062c003f0063000fc1734003f0169000fc157c003f0729000fc0084003f001f026e401ce04f200738383801ce09020073831b801ce09920073815a801ce070a007381b4801ce056600738195801ce076a007381d5801ce080200738031801ce0e4e0073823e801ce05aa0073817e801ce06020073817c801ce0836007380d3801ce061e0073816e801ce094e00738099801ce00b60073824d801ce0b8a00738247801ce00fe0073804f801ce02c200738243801ce02ae0073825d801ce024e0073808e801ce090600738321801ce0bce00738233801ce02fe007380c1801ce05420073826b801ce0b7e007382d9801ce0a8e00738144801ce063a00738131801ce04d6007382ba8118a00c7018f0031c062c0c85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f80ae8007e024a001f80058007e02ae001f809a8007e0256001f83218007e098e001f80ba8007e02ee001f81cd8007e0b42001f82e78007e06b204c48007c1bac001f072b0175400060f8e0001824080006056a000181c280006079e000181f580006051a0001801180006056200018383800060756000181da8000608e20001824b800060946000181b4800060566000181958000604f20001801080006003e000181478000601ee000180a6800060e9a000183348000604ca000182088000607f20001833a80006050a000180f58000603d20001820c80006020a0001833e8000605e60001817c8000600f60001803f800060d4a0001816580006060e0001823e8000608d20001820d80006061e) (ReplayFast.packedGroup 2 0x1f82408007e0f8e001f80008007e0e0e001f80118007e0562001f833b8007e0572001f822f8007e0802001f82308007e00c6001f80078007e0566001f81a78007e00de001f831b8007e0992001f81da8007e0756001f824a8007e05d6001f815f8007e090e001f833e8007e042e001f81098007e0f5e001f81718007e05ca001f80638007e00b2))))
def a4 : List (Nat × Nat) := [(0,0x1e00e406781b805e020), (7,0xd283fc1c80cf06082440c002e), (15,0x1c0c1e00e4067830415c06e02800c0052020), (25,0x38198881e00ae04801b80a003e01800a004000e), (49,0xe820f504081d40e2061), (57,0x38183d41e00e4070033c1980c806082e811c08103a81b80a003e01800bc05001f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f82f38023e030606348002c1204000b02b30002c1f1c000b03ab0002c0ad4000b03690002c0f84000b06d70002c008c000b02b10002c0004000b03c30002c1bb4000b04190002c09e4000b07b90002c1004000b001f0002c004c000b00610002c20cc000b05050002c0ae4000b04610002c0d3c000b03370002c117c000b01e90002c07ac000b02850002c0fa4000b069f0002c1a74000b07070002c18dc000b04c90002c0ed4000b04710002c0e14000b032b0002c01dc000b049b0002c1264000b048f0002c1a64000b04270002c016c000b04870002c1714000b04bb0002c0324000b007b0002c01fc000b01610002c120c000b04670002c1ef4000b063d0002c0bfc000b02fb0002c04cc000b01570002c0a7c000b01270002c0474000b06190002c190c000b05e70002c1314000b01cd0002c05fc000b01830002c0a84000b04d70002c08d4000b06d90002c16fc000b031d0002c1084000b077f0002c0074000b00d90002c0f5c000b02930002c0cec000b04250002c00140b4900778383801de090200778253801de095200778022801de08ee00778070801de01c6007780b2801de101200778322801de026601568030c1f1c00c307070030c120400c303ab0030c0ed400c304710030c125c00c304a30030c0ad400c303850030c0da400c302b30030c0cac00c303050030c0c1c00c3047d0030c0b5400c304690030c106c00c301a70030c174c00c3030f0030c0b7400c302f30030c129c00c300b50030c126c00c3048f0030c121c00c304bb0030c120c00c306df0030c119c00c3007b031f4004e0f8e001380118004e08020013800f8004e0902001380008004e04f2001383768004e0f720013820c8004e056a001381b48004e0756001381f08004e0dae001381e18004e0562001381578004e0e0e001381da8004e08e20013824b8004e09460013831b8004e0992001381c28004e0566001381958004e04e60013801c8004e0a96001383508004e004e001381f48004e0d3a001384198004e0d3e001381428004e03d6001382828004e0d720013815c8004e01c6001380b08004e08be001382308004e066e0013800980186061e0061823c80186094e006182528018609560061824f801860c0a0061809280186007a00618085801860212006180ab8018609c20061809a801860256006182c680186098e006182778018602e6006181cd80186017604d28009c0cdc002704810009c0004002702790009c1ee4002706b90009c0584002700e30009c01f40027007b0009c0374002703ab0009c0ad4002703850009c09cc0027054b0009c0acc002700390009c008c002704190009c1004002702b10009c1f1c002707070009c18dc002704c90009c0ed4002704710009c0cac002700450009c126c002704990009c127c0027048f0009c00f4002704870009c12ec002704830009c119c002707bd0009c18f4002702ff0009c0bec002701250009c055c002702a30009c04d40027012b0009c1fd4002706430009c131c002701e30009c05dc002701730009c0e6c002702430009c14a4002705cf0009c1314002702970009c08b4002702290009c001c002704d30009c12e4002704b10009c0f5c002700c30009c0d1c0027001302ca40116056600458195801160c6e004582538011609520045823a8011608ee0045831e81812004f03ab0013c0ed4004f04710013c125c004f04a30013c0acc004f032b0013c18dc004f03050013c0c1c004f047d0013c0be4004f04690013c18ec004f00b30013c1ae4004f007b0013c038c004f059f0013c16b4004f002f03b84007e0902001f815a8007e06d2001f81d58007e07c2001f836b8007e0786001f81588007e0e0e001f81c28007e031e001f80c58007e0c32001f830d8007e0c9e001f815c8007e0a0a001f83628007e0e36054a8000c008c000307c70000c1c1c000304810000c0ad4000303850000c0fac000303cf0000c0004003f001f0013c0a3c004f00f70013c1eb4004f074d0013c0bac004f067d033a4007e0002001f83e38007e0902001f815a8007e070a001f81e78007e07d6001f80118007e0562001f83838007e0756001f81da8007e08e2001f824b8007e0946001f81b48007e0566001f81958007e003e002781888009e0836002781878009e094e0027824d8009e091e002783a88009e0922002782438009e0f5a002782078009e00420027825d8009e10920027822a8009e004a002782418009e0c52002780fb8009e03f6002780f98009e0326002780448009e08ce002782348009e093e0027820c8009e0932002782568009e08fe002782608009e0e960027810b8009e0426002782358009e0956002782528009e07b20027837a8009e00b20027803a8009e02ba00278013801160fbe004583888011602660045800d801160b7e004580ab8011600c20045808e8194a004f07070013c0494004f000b0013c0244004f01570013c173c004f012b0013c01140ca5001f80008007e0046001f81588007e0f8e001f83838007e0902001f82008007e004a001f833b8007e0042001f800f8009e0572002783b18009e08be002782308009e00c6000e8012c1204004b02b50012c0e14004b03cf0012c0fac004b02b10012c1c1c004b03ab0012c1154004b07810012c064c004b01910012c0634004b08490012c1864004b061b0012c193c004b02b90012c140c004b07c90012c0bac004b06210012c15c4004b01d70012c18940a35001f82008007e0002001f80118007e0562001f83e38007e0e0e001f82408007e0c6e001f82648007e056a001f81b48007e076a001f81d58007e00de001f833b8007e0572001f822f8007e08c2001f80318007e001e001f80108007e092a001f81758007e057e001f800f800960fbe0025833e800960d660025810b8009604260025841e8009603d2002581718009605ca0025803a8009602ba002581708009602660025800d8009602ae0025809380096023a00258321800960bce002580c18009600c205be8010c07b40ee5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4850009c200c107500058200800160902000581e18001604f20005800080016004600058158800160f8e00058383800160756000581da8001608e20005824b8001609460005831b8001609920005815a80016070a000581b480016056600058195800160dda0005836b8001607c20005820c800160f720005800f800160026000580308001607d20005834e8001610660005834f80016050a000582828001603d20005815c8001608be0005823080016000a008f81878023e08f2008f82538023e094a008f82558023e0936008f824c8023e091e008f834c8023e00b6008f82438023e0266008f82e28023e0976008f803f8023e02c2008f82418023e02ae008f82338023e024e008f808e8023e0c86) (ReplayFast.packedGroup 2 0x618083801860e0e0061824080186056600618195801860d760061803d8018601c6006182cf801860b5a006181fd801860b720061818c8018606820061819180186069604408009c0ad4002703850009c0acc0027032b0009c0eac002703b50009c124c0027048b0009c12f40027))))
def a5 : List (Nat × Nat) := [(0,0xf0072033c0dc020), (2,0xe060f0072030412206e02800c005e020), (9,0x6941fe0e406082b812000f), (15,0x3a083fc1e00e40608244102061), (16,0x34a0ff072033c1820af), (18,0x3a083fc1e00e4067830010202e), (19,0x34a0e4070033817406e030014006002f014808003e00e), (34,0x1ac4cbe1a50a703381980c8037015003e00e), (48,0x3660f007201b80c205002780f806002f014808003e00e), (59,0x6b132f83c019c0cc06402d80dc05402800f806002f014008003e00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb50061c02cc018708330061c1b24018708010061c1274018701b70061c175c018701c70061c0f7c018703e70061c091c018705e902c04027e0b72009f81598027e0656009f831b8027e0b3e009f82d68027e069607708030c120400c304610030c0cdc00c3045f0030c0eac00c302b50030c0da400c3003f0030c0f8c00c307c70030c0fa400c303850030c09cc00c3054b0030c0acc00c300390030c09e400c300050030c004c00c303c30030c000400c300230030c0ac400c306370030c132400c303b50030c11c400c3032b0030c0184013f009f0061c037c018700a50061c126c018708290061c123c018701b70061c121c018704bb0061c120c018704670061c1974018702850061c02d4018700b30061c1b240187049f0061c1264018705d70061c071c018703df0061c0f9c018702470061c17a40b0100a5824080296075600a5815a80296070a00a58139802960a9600a5815980296007200a5820080296056200a58383802960c6e00a5826480296094e00a581878029608ee00a5831e802960b7600a582dc80296012a00a580ab80296054600a5809a8029606ba00a5830d80296098e00a580f180296073600a5812180296098a00a5838780296017a00a58254802960196077e804fc1f1c013f03e9004fc1204013f03ab004fc0ad4013f0369004fc0f8c013f0023004fc0ac4013f0451004fc09bc013f0385004fc09cc013f054b004fc09e4013f0013004fc0f0c013f0001004fc1ebc013f07bf004fc0104013f0833004fc1b24013f0801004fc06dc013f01bb004fc06e4013f05d7004fc071c013f03df004fc0f9c013f022d004fc14bc013f0529004fc148c013f0207004fc091c013f0245004fc13e4013f0371004fc115c013f044b02b14018609020061823080186066e006183e38018607d2006181d580186056a006181b48018607c6006180118018605620061822f8018608a20061813780186070a00618139801860a960061813c801860026006181e1801860002006181da8018602ba006180b2801860f5e00618243801860f7e0061824780186106600618364801860936006180db801860376006180dc80186094e006181878018608ee0061831e801860b720061814480186008200618400801860bae006180e38018607be006181f380186045a0061829780186040e0061822b80186089605628020c1c1c008304810020c18dc008304c90020c02d40c2d003f8030800fe0902003f81d5800fe056a003f81c2800fe04e6003f82a5800fe0566003f801c800fe0f8e003f813c800fe000a003f8009800fe0802003f81e1800fe0002003f8011800fe0562003f8383800fe0c6e003f8264800fe06d2003f8195800fe076a003f8165800fe08fa003f820d800fe061e003f8253800fe0936003f8247800fe0dea003f8243800fe00f2003f806f800fe02ba003f825d800fe0906003f8233800fe0cba003f8142800fe013e003f820c800fe07ea003f81f2800fe0d92003f801f80106057200418047801060e3a0041830c801060d8e004180db801060376004180c4801060c36004181de801060a3e004181c880106048e004181f68010608b6004180d280106038e0041829a8010606fe03e6801fc1204007f02b5001fc0eac007f0385001fc09cc007f054b001fc0acc007f0039001fc18dc007f04c9001fc0cac007f03b5001fc11f4007f041b001fc0c3c007f04a7001fc126c007f048f001fc121c007f04bb001fc120c007f0467001fc1974007f0285001fc0f0c007f02b1001fc0da4007f03e5001fc1b24007f0401001fc11c4007f045f001fc1184007f00a5001fc186c007f01e3001fc1434007f01b5001fc1b2c007f02f9001fc1d9c007f00b1001fc019c007f049f001fc1704007f0271001fc00fc008300410061c1194018704c50061c068c0187023b029840296090200a5815a80296075600a581c28029604e600a582a580296050a00a581e180296056200a581b48029607ca00a5836480296107200a5823e80296083600a5818780296094e00a5838380296076a00a5823880296056600a5815680296026a00a581ef8029602ae00a580e480296039e00a580278029605e600a581f3802960b8200a580588029603c200a5813a802960dfe0498804fc1204013f02b5004fc0e14013f02b3004fc0cac013f03ab004fc0ed4013f047d004fc106c013f030f004fc129c013f049b004fc123c013f0487004fc12ec013f0483004fc119c013f0471004fc125c013f04a3004fc0c1c013f0469004fc0c14013f0039004fc1c1c013f026f004fc18ec013f05bb004fc16e4013f0095004fc055c013f06c3004fc0104013f00c1004fc1704013f032501eb4025609020095815a8025605660095801c802560e0e0095831b8025609920095808f80256009e00958262802560b82009581cd8025606ca04c68030c120400c303ab0030c0ad400c303850030c09cc00c3054b0030c1f1c00c302790030c001400c300130030c100400c300010030c008c00c302b10030c1c1c00c3018f0030c062c00c306190030c186c00c3064f0030c023c00c304190030c0184012b0477004ac1164012b02c7004ac129c012b0467004ac126c012b0825004ac01e41021008f81d58023e0572008f82828023e0d9a08388030c0adc00c300230030c1c1c00c3018b0030c120400c302b50030c0acc00c300390030c00dc00c306370030c0ed400c3026f0030c041c00c300610047c02d4011f00b30047c1ccc011f05570047c04dc011f008f004ac0254013f00df004fc0574013f05b9004fc0294013f0079004fc027c02ad00a581ae8163a013f0481004fc0ad4013f02b3004fc00e4013f0707004fc0cac013f0637004fc047c013f004f004fc139c013f036502e0402560d6e06e88047c1204011f02b50047c0acc011f00390047c1c1c011f03850047c0cac011f03ab0047c0ed4011f04930047c122c011f04bd0047c18dc011f07b50047c037c011f03fb0047c16e4011f00cd0047c033c011f04e70047c030409b5) (ReplayFast.packedGroup 3 0x7b50067c11d4019f03f102544032e0c7a009e8052c0184014b003f0052c1204014b07c70052c09e4014b00050052c004c014b00010052c008c014b08250052c1aec014b00b50052c02cc014b07790052c030c014b00df0052c0574014900c383998030e100200c3837a8030e075a049c8030c09bc00c304810030c0eac00c302b50030c0da400c3003f0030c0f8c00c307c70030c0fa400c303850030c09cc00c3054b0030c09e400c300050030c004c00c303c30030c000400c300230030c0ac400c303b50030c117c00c304610030c0cdc00c300610061c01ec018700790061c038c018707af0061c121c0187048f0061c126c018704a70061c0c3c018704770061c18f40187009f0061c0a140187))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd9803d8036600f200d98071803660f5e00d9824380366091e00d9824d80366094e00d981878036608ee00d980678036608d600d9816480366090600d98065803660d8200d981d681afa019f07c70067c0fa4019f07070067c1204019f02b50067c0e14019f02b30067c0cac019f03ab0067c0ed4019f04930067c122c019f04bd0067c187c019f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6181d580186056a006181b480186007e006181f1801860f8e0061813c80186000a0061800980186000200618011801860562006181da8018604de0061803080296014a) (ReplayFast.packedGroup 0 0x1860902))))))
def a6 : List (Nat × Nat) := [(31,0x1c0c1e00e407003040dc05001800bc052020), (32,0xba212e078039015003701800bc03e00e), (48,0x1c0c1e00e406081b80a003001780a404001f), (71,0x1b30d284001fe0f9072030415a09f), (74,0x1c0c25c0f007201b80d204b01800bc05200e), (79,0xd2853823c06e02f01500a004f01f008003e00e), (97,0x3661a508802400a003a01b00c004000e), (101,0x358869429c11e03701500a004f01f008003e00e), (103,0x32f84402000f007082800a0030014808002200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f50045c0294011701130045c01ec011700790045c038c011700d90045c126c011701150045c0a14011700b50045c02cc0115011582408045604de0115806c804560936011582538045608ee01158187804560e0e0115815a8045606d2011581d5804560196011581df804560d52011581648045608ce0115813b804560c16011582c9804560b52011583118045607ae0115800d8045608ea011583008045609520115814c80456020e011581838045607c603f08052c0014014b00010052c09e4014b026f0052c13d4014b003f0052c1204014b07c70052c004c014b04010052c008c014b02b10052c1c1c014b03ab0052c0ed4014b04710052c125c014b04a30052c18dc014b04c90052c0ad4014b03850052c0da4014b02b30052c0cac014b00a5008ac043c022b0035008ac037c022b015d008ac03bc022b0285008ac02d4022b00b3008ac1de4022b0469008ac022c022b049b008ac127c022b0499008ac123c022b0699008ac109c022b03ad008ac121c022b045f008ac1184022b04bb008ac018c022b0483008ac119c022b006b008ac0c14022b047d008ac18ec022b05bb008ac16e4022b00bb008ac179c022b0353008ac0d64022b0157008ac01b40b8100bb81fe802ee01aa00bb818d80f5a01730481005cc0ad401730385005cc0ac401730447005cc0eb40173045f005cc0714017303c3005cc1c1c017303ab005cc186c017303df005cc062401730239005cc160c017306fd005cc0e840173024d005cc143c017303b7005cc182407d9006b815a801ae070a006b81f4801ae00d604468045c1204011707790045c1004011703c30045c0004011700230045c0ac4011707c70045c0ad4011703850045c0da4011702b30045c0cac011706370045c0ed4011703ab0045c129c0117030f0045c11dc0117041b0045c18f4011705bb0045c16e4011702870045c02ec011702b70045c0ae4011707350045c155c011701a70045c022c01730731005cc00ec017300d7005cc123c01730487005cc12ec01730483005cc119c01730115005cc11f4017303e9005cc0f8c01730833005cc1754017301af005cc06cc017301ad005cc06ac01730117005cc046c01730725005cc0794017300fb005cc110c01730207005cc088401730475005cc02e408f5011b81f48046e0902011b815a8046e070a011b81588046e088e011b83838046e0c36011b837b8046e03120618808bc1204022f03ab008bc0ad4022f0369008bc0f8c022f0833008bc06cc022f01af008bc0f0c022f02b1008bc1754022f02b9008bc0abc022f0707008bc0ed4022f0471008bc0e14022f04a1008bc1a24022f01d3008bc186c022f07cf008bc0624022f0619008bc18340a7901158240804560ef20115831e8045604de0115820080456078601158011804560562011583e3804560e0e0115815a8045606d2011581d580456031e011580c5804560c320115830d80456039a0115808a8045e04720117837c8045e0df6011780d78045e0356011781f38045e0842011782998045e04da011781498045e04d2011782cc8045e0766011781a28045e06460576808ac0734022b0287008ac1de4022b03c3008ac18dc022b04c9008ac0eac022b03b5008ac11c4022b02b5008ac0da4022b04a1008ac1a24022b01dd008ac143c022b01af008ac06b4022b01ab008ac03f4022b0105008ac1084022b0379008ac0e24022b04ff008ac11ec022b0555008ac02fc08c9010581c680416046a0105823d80416017a04c4807ec18dc01fb04c9007ec195c01fb0581007ec0e7c01fb0237007ec131401fb00bd023d4035e08e600d781d681272017704a7005dc11dc01770481005dc1de40177030f005dc18f4017705bb005dc0a1c017705b9005dc106c01770401005dc0ac401770707005dc18dc017704c9005dc0ad401770385005dc0da4017702b3005dc0cac017703b5005dc0eac0177045f005dc11840177034f005dc018c0177047d005dc0fa4017703e3005dc114401770833005dc03cc017701af005dc06b4017700f9005dc123c01770699005dc121c017704bb005dc120c01770467005dc03ec01770207005dc11d401770407005dc02ec01af00b9006bc0f5c01af05e7006bc035c0efd00fb8297803ee0d9e00fb81088158a01f303e9007cc0ad401f30385007cc11cc01f3049d007cc01ac088d00f381d5803ce076a00f38249803ce056a00f381c2803ce056600f38195803ce0a9600f38246803ce04ee00f3825d803ce0d4600f382418119a01df026f0077c09e401df04810077c00cc01df08530077c126c01df00ed0077c032c01df030f02534029604de00a5801f80296090200a583e38029604f200a5800280296002600a5820080296000200a58011802960e0e00a5806c80296093600a580768029600c200a5805a80296016600a5840080296018600a58052803be08be00ef80318118201db07070076c120401db03370076c0efc01db06a90076c118401db0467034840366076a00d981d580366091e00d9834c80366090e079e8052c0a14014b04810052c1f1c014b02790052c004c014b00230052c0ac4014b02b50052c0e14014b03690052c0eac014b02b30052c129c014b030f0052c106c014b047d0052c0fa4014b03e30052c111c014b00a5006cc069c01b3006b006cc0b6401b306c103d0402960f8e00a581f4802960e0e00a5824080296075600a581da80296092600a5815a80296070a00a5815980296065600a5815e80296091a00a5825d8208200d703ab0035c0ad400d703690035c0f8c00d703e90035c0f0c00d706470035c1a2c0c35006181378018604f20061824080186056a006181c280186056600618195801860756006181da8018609260061824580186097a0061824280186006600618429801860b7a006182e28018609360061825380186061e0061831e801860cbe006182338018608da00618241801860b260061825d8018600d606aa801fc008c007f07c7001fc09cc007f003f0030c0184014b04190052c07bc105d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4980d6801260366004980d7801261072004981c2801260b7a004982e28012600920113813a8044e00ca0113824e8044e0bba011383458044e03b60113830d8044e0886011383828044e0e06011381128044e04aa04208032c18dc00cb02b30032c0eec00cb005b0032c0194022704610089c0d3c0c2500a5824080296075600a5815a8029606d200a581f28029603de00a581e180296056200a5838380296070a00a580c780296031600a5830c802960c3600a5832780296057200a58047802960a9600a582ea802960e3600a580e6802960d1200a580f280296047200a5837d8110a0117003f0045c1204011707c70045c09e4011700050045c004c011700010045c008c011702b10045c09bc0117) (ReplayFast.packedGroup 2 0x115815a80456070a011581d5804560502011581dd8045608be011582b5804560c9e011583798045604a201158129804560a420115829780456073e011581c581402022703830089c1b8c0a5d004981e180126056a004981d58012606d2004981f28012603de004982ea801261066))))
def a7 : List (Nat × Nat) := [(31,0xe060f007203040dc05001800bc052020), (36,0x1d04c461a509704001fe0e4070830416c0a904f81b807c03701800bc05000e), (48,0x38184b82200f006702400dc05402800f806002f014008003e00e), (50,0x6940cc03b01b80bc056028), (53,0x1d0434a10007f83901c20c105f02ec16e0a9), (69,0xe060f007203040dc05001800bc04001f), (82,0x3a083fc1e00e4060827c102061), (92,0x74107f83f01e00e406f030417c0bb05b82a4102036), (93,0xaa812e035813c09604701800bc05a00e), (107,0x31186cc074036), (108,0x6220d2844013c09002800c0050020), (118,0xc4612e07801b80aa03001780a003e00e), (119,0x381853825c11e078033812006e02800f806002f014008003e00e), (121,0xd285381c80a803701900bc054028013c05000e), (124,0x3a0988c34a10007f83901c20c105f02a4074036), (125,0x10007803a01c80e106f03601a20ce0630280120088), (126,0x1c0cd621a507f83f41f20e406f030417c0bb032015009e047), (130,0x3a11c0cd620ff07c83dc1c80df032015009e047), (137,0x6942000e106f02f817a0b6050027c13a08f), (138,0x34a10007f83901c20de05f02f416c0ac0500270076037), (141,0x74107f83f01e00e8072038417c0b805b82a414c081)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x751005cc18a401730469005cc12b4017304c1005cc119c017302b1005cc1c1c0173063b005cc1b7c01730825005cc16e401730285005cc02d4017300b3005cc117c01730461005cc127c01730499005cc022c0173047f005cc018c0173078b005cc055c0173011f005cc013c01730653005cc0d940b81008b80ec8022e0786008b815a8022e06d2008b81d58022e07d2008b81f18022e0d92008b82eb8022e038e008b81ef8022e07ce008b81238022e0bd20580801fc0eac007f02b5001fc0e14007f0273001fc152c007f03b5001fc11c4007f0497001fc128c007f02b3001fc0cac007f041b001fc0c3c007f04a7001fc126c007f048f001fc121c007f04bb001fc18a4007f0469001fc09e4007f082b001fc0f0c007f02b1001fc0da4007f06ed001fc1b5c007f03e1001fc1064007f06a1001fc20a4007f0499001fc01ec007f00b3036f400160902000581e180016000200058011800160562000583e380016056a000581c28001606d2000581d58001605660005820080016000a003f801f8022e011600b9820c802e607ea00b980f7802e607ca00b9841c802e6024200b9808b802e600ea00b9803c802e602ba00b98094802e60bbe00b9805c804be1066012f8417804be0812012f80d7804be0366012f80d5804be034e012f82ea804be0dc2012f808d804be0ac6012f80f2804be0456012f8221804be0a5e012f80ce804be0e02012f812a814ca0173027d005cc1004017300a5005cc1204017303ab005cc0ad401730369005cc0f94017301ef005cc0fd4017303c3005cc0ac4017302b3005cc0b54017301a7005cc1754017301c5005cc174c017301af005cc06ac0173012f005cc0be40173068b005c404be0902012f815a804be070a012f8159804be0656012f81d5804be076a012f8200804be014a012f823e804be0836012f8187804be094e012f824d804be091e012f8243804be0976012f816e804be0596012f8158804be0bbe012f80f7804be1072012f81b4804be07ca012f81fa804be0e0e012f8238804be092e012f8140804be00ce012f8097804de03ca01378221804de0972013780ce804de002e013783d2804de0a6a01378151804de0266013783a4804de06da013781d7804de094a013781d1804de0ab2013781c9804de0f96054e8097c09f4025f02b10097c1c1c025f04810097c186c025f01890097c1864025f03b90097c08e4025f07cf0097c1d9c0acd01298240804a603de0129841c804a607560129815a804a606d2012981f2804a607ea0129813c804a6002601298200804a6078601298158804a6076a01298238804a6070a01298159804a6065601298094804be105e012f80d3804be0baa012f8089804be025e01378239804de05820137816b804de091e01378243804de09760137825c804de026e013f8250804fe0bba013f8096804fe04ea013f81b7804fe074a0544809bc1204026f02b5009bc0e14026f03ab009bc0a04026f0067009bc116c026f056b009bc1e94026f02b9009bc1bcc026f0749009bc117c026f064f009bc0e6c026f03a1009bc094c026f0521009bc14bc026f038b0280404be0902012f8158804be07ea012f80f7804be0756012f815a804be06d2012f81f2804be1072012f81e1804be105e012f82ea804be0226012f8159804be034e012f8383804be0162012f8025804be0b82012f813a804be025a012f816c804be0ad6012f8036804be0e82012f80938055a025b03f50096c07bc025b03ab0096c0ad4025b03690096c0f94025b08390096c0f0c025b05d50096c044c025b04430096c20cc025b01ad0096c06cc025b01af0096c0e14025b05dd0096c1a2c025b061b0096c1c14025b02250096c1c0c025b02550210404a6080201298052804a60902012980f7804a61072012981d5804a6056a012981b4804a607ca012981e1804a6056201298383804a6076a01298238804a6092e0129831b804a6099201298159804a605aa01298182804a608fa01298179804a6034e012982ea804a6083601298058804a600960129816e804a6061e0129817c804a60b82012981fe804a6007601298345804a603b60129813a804a600da012982f3804a6098e0129830d804a60886012980ab804a6023a01298125804a60312012980e5804a6053e01298255804a60c3201298113804a60da20129829e804a60a2a012982ed80fba022f0481008bc1f1c022f0279008bc004c022f02b5008bc0e14022f02b3008bc0cac022f03b5008bc0eac022f01170094c123c025306990094c121c025304bb03d0404860f8e012180118048608020121804580486083201218052804860902012180f7804861072012181d580486056a012181b48048607ca012181fa80486007e0121813c80486000a0121800980486078601218000804860562012181c2804860566012180198048609360121825380486061e0121820d8048608fa0121841980486105e0121820480486035e012180d9804860356012180d3804860baa0121808b8048600f201218024804860bbe0121808d804860dc2012180f2804860ac601218221804860456012180ce804860a5e012183808048604aa05328024c012408e5011782408045e0786011780118045e05620117815a8045e0756011781b48045e07ca011783e38045e03de0117824d8045e094e011781878045e0836011780528045e08fa011784178045e0baa011781598045e034e011782048045e07ea011783838045e022e01218416804860dc201218311811d2022f0481008bc0f0c022f0023008bc0ac4022f02b5008bc0eac022f0369008bc0f94022f07c7008bc07bc022f049b008bc129c022f030f008bc106c022f00a5008bc11f4022f082f008bc1754022f02b3008bc069c022f0833008bc06b4022f01b3008bc06bc022f0409008bc20e4022f03f5008bc0e14022f0801008bc044c022f0443008bc0454022f049d008bc1774022f068b008bc186c022f0705008bc0894022f042f008bc1084022f00fb008bc0e3c022f036b008bc0e7c09f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4a70027c126c009f07510027c0eac009f03b50027c11c4009f04970027c128c009f02b50027c0e14009f02b30027c0cac009f048f0027c121c009f04bb0027c18a4009f04690027c12b4009f04c10027c120c009f04670027c1f1c009f02790027c0004009f04790027c20ac009f03c30027c008c009f02b10027c1c1c009f03690027c09cc009f054b0027c00fc009f046b0027c1bd4009f00790027c037c009f015d0027c02e4009f04190027c07bc009f03e50027c20bc009f06c90027c11fc009f018f0027c062c009f00a50027c1d64009f01170027c0724009f01c70027c0c34009f03e70027c078c009f050d0027c06d4009f07fd0027c1264009f00670027c1704009f004f007fc055c01ff078b007fc03fc0243010303bb4045e03de0117841c8045e07560117815a8045e06d2011781f28045e0786011781da8045e08e2011781598045e093e011780588045e00960117824c8045e0b82011780ec8045e0d420117813a8045e03760117837f8045e061a011781238045e0a26011781ff8045e0bb603dc805cc120401730005005cc0c440173041b005cc0c3c017304a7005cc126c017307c7005cc09e401730001005cc0eac017303b5005cc11c401730497005cc128c01730479005cc20ac017302b5005cc0e14017302b3005cc0cac0173048f005cc121c017304bb005cc120c01730023005cc00fc0173046b005cc1bd40173015d005cc037c01730079005cc00d401730273005cc152c0173) (ReplayFast.packedGroup 0 0x27c1204009f00050027c0c44009f041b0027c0c3c009f))))
def a8 : List (Nat × Nat) := [(2,0x703078039018206e02800c005e020), (31,0x6ee0d283fc1c80c104882040dc04f01800bc052020), (36,0xe826230d284b82000ff07203841820b6054827c0dc03e01800bc05000e), (39,0xf007203040dc05001800bc052020), (69,0x6942000ff07a83901c20c105f02ec16e0ad), (150,0x3a086942000ff07203841820bb05b02a815209f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5824080016056a000581b4800160756000581e180016002e00058002800fe01ee003f8025800fe0dda003f836b800fe07c2003f8341800fe0d36003f820c800fe07aa003f8182800fe08fa003f8253800fe008e003f8145800fe01ce003f801f8013e0936004f81428013e0d26004f82138013e036205608025c20c402bd004780008011e0e7a004781378011e0e0e004780118011e002e004780028011e01ee0047813c8011e0f8e004782408011e0d06004783d38011e060a0047823e800fa002f0279000bc0004002f0023000bc0ac4002f07c7000bc1c1c002f0481000bc0ad4002f0369000bc0eac002f027b000bc1d8c002f0083000bc1d4c002f0081000bc1bb4002f03e1000bc126c002f06a9000bc1064002f07b9000bc129c002f030f000bc11dc002f041b000bc0c44002f0401000bc007c002f047d000bc0fa4002f069d000bc20cc002f069f000bc0a14002f01eb000bc0114002f00e10404400160902000581e18001604f20005800080016004600058158800160f8e00058157800160e0e000581d580016076a0005823880016092e0005825180016056a000581c280016056600058195800160c6e000580028005e06220017820d8005e061e0017823c8005e094e001784158005e0936001782478005e0ea2001782438005e0976001782418005e0c52001782338005e08d2001782568005e009e0017834c8005e084e001780358005e0832001780f78005e0dda001782358005e0f42001783248005e00f20017806f8005e008e001780258005e04fa0017800b801760ebe005d8369801760b5e005d823f80176056e005d80b580176031e005d80c5801760b9a0460800bc0014002f0311000bc106c002f030f000bc129c002f049b000bc013c002f0427000bc1204002f02b5000bc1f1c002f03ab000bc0da4002f0023000bc01ac002f0419000bc0f94002f03c3000bc0ac4002f0001000bc0ed4002f0471000bc125c002f04a3000bc11e4002f0699000bc0acc002f0385000bc0cac002f048f000bc121c002f04bb000bc120c002f0467000bc09e4002f082b000bc1bb4002f046b000bc1924002f07a1000bc01e4002f00df000bc011c002f004b000bc174c002f01ab000bc06bc002f01c5000bc177c002f0075000bc07bc002f05d5000bc20e4002f03f5000bc09dc002f0751000bc18a4002f0469000bc12b4002f04c1000bc0a04002f0067000bc005c00bb047f002ec102400bb06e1002ec158c00bb0211002ec14bc00bb0701002ec095400bb0567002ec14cc00bb0767002ec069400bb019d002ec1d9400bb04fd002ec1f3c0a55001781408005e05060017806f8005e00ea001782418005e0902001783e38005e0dda001782358005e07560017815a8005e06d2001781f28005e03de001781fa8005e076a001782388005e092e001782518005e0c52001782348005e08ce001780118005e0562001783838005e031e001780c58005e014a0017802e8005e03ca001782218005e0972001780ce8005e002e006d83d2801b60a6a006d83c5801b604d6006d80868134200bb030d002ec08e400bb052b002ec159c00bb07cf03b34012e0902004b81e18012e056a004b80f78012e0756004b81b48012e07ca004b82ea8012e1072004b81fa8012e076a004b82388012e092e004b82518012e070a004b81598012e0656004b81888012e0836004b81878012e094e004b824d8012e091e004b82438012e0976004b83148012e08d2004b82568012e0906004b82338012e04f2004b84158012e0e0e004b824f8012e0162004b8025801760932005d82e0801760bba005d83458017603b6005d813a8017600da005d802e802e6088600b980ab802e607ae00b98231802e6039600b9814f802e606da00b982b0802e60a6a00b980d6802e6033e00b981f6802e6096600b98126802e6017e00b98290802e60b7600b981cf802e60a0200b98081802e60e06047e8023c1204008f00050023c0c44008f041b0023c0c3c008f04a70023c126c008f004f0023c1a64008f02b50023c0e14008f02b30023c0cac008f03ab0023c0ed4008f048f0023c121c008f04bb0023c1f1c008f00230023c01ac008f04190023c1bb4008f07a10023c01e4008f04830023c11ac008f01ef0023c109c008f07510023c11c4008f04970023c128c008f06290023c11a4008f04ad0023c1304008f04670023c09e4008f00010023c11e4008f082b0023c182c008f06e70023c16f4008f05c50023c0f5c008f00a50023c016c008f0047005cc1d7c08fd006b8002801ae0622006b820d801ae061e006b8253801ae0936006b8027801ae084e006b8240801ae0d32006b83a8801ae0756006b81da801ae08e2006b824b801ae0946006b815a801ae070a006b8159801ae0656006b8247801ae090e006b825d801ae0c52006b8234801ae095a006b8260801ae0906006b8233801ae0f8e006b813c801ae0002006b823c801ae1056006b8011801ae0562006b8383801ae0c76006b805c801ae050a006b805a801ae0166006b824f801ae0932006b807f801ae08d6006b83d0801ae0c92006b803c801ae01be006b82dd801ae0b72006b805d801ae00d6011783c58045e0ca6011781a98055a00d704810035c0eb400d704610035c117c00d703ab0035c0ed400d704710035c125c00d704a30035c0ad400d703850035c0acc00d7032b0035c0c4400d7041b0035c0c3c00d704a70035c126c00d7048f0035c121c00d704bb0035c18a400d704690035c12b400d702b10035c1c1c00d700630035c01ac08fd00ff81e1803fe056a00ff81b4803fe075600ff836b803fe07c205d2805cc000401730481005cc0eac017303b5005cc11c401730497005cc128c0173041b005cc11e4017302b5005cc0e14017302b3005cc0cac0173030f005cc129c0173049b005cc123c01730487005cc12ec01730629005cc11a40173063b005cc120c01730467005cc1f1c01730279005cc20ac01730369005cc1b7c01730709005cc01ec017306d7005cc0f841045) (ReplayFast.packedGroup 3 0x7b0003c064c000f07bb0003c0ad4000f02b30003c00e4000f02730003c0ae4000f02b70003c19c4000f02b10003c0eac000f03b50003c11c4000f04970003c128c000f06370003c1324000f03850003c0da4000f032b0003c11e4000f04770003c1164000f03030003c0bc4000f02fb0003c0bfc000f04a70003c119c000f003d0003c0244000f01250003c126c000f05cf0003c055c000f048f0003c097c000f000d0003c001c002f02a3000bc04ac002f0487000bc1194002f05e3000bc131c002f04bb000bc08a4002f07b3000bc0e6c002f04b7000bc0fb4002f05ab000bc1314002f0517000bc0684002f008d000bc1554002f0287026940016000200058011800160562000583e3800160e0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1780718005e00f6001782538005e09520017823a8005e061e001780658005e077e001783bc8005e08ce0017804881902000f02790003c0014000f026f0003c146c000f04810003c008c000f07070003c1154000f00890003c0644000f04010003c1864000f018d0003c186c000f064f0003c0004000f073d0003c1aec000f01610003c01f4000f) (ReplayFast.packedGroup 1 0x5e0902001780118005e0e0e001780028005e08aa001780448005e0322001782008005e0c32001780c68005e0c36001783278005e00020017839e8005e0d76))))
def a9 : List (Nat × Nat) := [(2,0x1e00e406081b805e020), (3,0x1c0c1e00e4066032017e0b6037014009c03e01780a404001f), (11,0x1c0ccbe0f0072033019006e028013c07c03a01780a404001f), (37,0x1fe0f00670304120051), (127,0xd284001fe0e406082dc152091)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6350027c047409dd001d839e800760e0e001d8240800760c6e001d826480076056a001d81b4800760756001d8253800760952001d823a80076061e001d800e8013e00f6004f803f8013e01c6004f80b08013e0196004f81df8013e0d52004f817b8013e08ce004f80508013e0266004f80ab8013e0c6a004f808e8179a003b073d000ec09e4003b0481000ec1714003b001d0027c1274009f04330027c119c0e25001d825380076061e001d839e8007600b6001d804c800760d52001d8022800760c7a001d8070816b2002b0001000ac09e4002b0707000ac008c002b0005000ac1154002b0193000ac0224002b073d000ac00fc002b0481000ac0644002b0401000ac1864002b018d000ac186c002b064f000ac0adc002b026f000ac19c4002b02b1000ac18dc002b04c9000ac0ad4002b0385000ac0da4002b02b3000ac0cac002b03b5000ac0eac002b0477000ac0b4c002b0459000ac214c002b02f5000ac0bec002b02ff000ac129c002b01a7000ac119c002b007b000ac01fc002b00b7000ac0584002b049b000ac1c44002b02db000ac1624002b048f000ac1d44002b05c7000ac016c002b0133000ac121c002b05bf000ac055c002b04bb000ac098c002b001d000ac0054009f011d0027c12e4009f04250027c118c009f04c50027c179c009f022d0027c0c9c009f039b0027c14a4009f05ab0027c151c009f037d0027c026c009f05750027c0a2409ad004780008011e0e7a004781378011e0046004783838011e000a0047822a8011e0112004780c68011e04f2004783e38011e055e004782408011e0756004781da8011e08e20047824b8011e0c6e004782648011e056a004781c28011e06d2004781598011e06560047828d8011e0502004780eb8011e008e004f802780156093600558247801560ea20055834c80156090e0055825d801560906005583148015608ce005583898015600f6005580718015602c20055806580156013e005581878015602160055808480156094a005582558015609be00558099801560b96005580ab80156023a00558262801560bce005581cd8015600be005580668135a009f073d0027c1c1c009f04810027c18dc009f04c90027c0ad4009f03690027c0acc009f032b0027c0eac009f04a70027c12a4009f04750027c0c3c009f00770027c0cb4009f032f0027c0ccc009f03350027c1aa4009f07790027c1cbc009f01330027c0374009f01610027c055c009f05b50027c0474009f00cd02f34011e04f2004780028011e04de0047828d8011e0002004783838011e00460047822a8011e0326004780448011e0e7a0047801f8011e0902004780c88011e08020047830c8011e031a0047830d8011e0c9e0047815c8011e0562004783e38011e0756004781da8011e08e20047824b8011e09460047831b8011e09920047815a8011e05660047823c8011e05a6004781818011e10a60047817d8011e05fe0047803b8011e034e004780b08011e09360047816d8011e0ea2004780998011e02ae0047814f8011e023a004782628011e07360047811a8011e0a7e004782f18011e045e004781168011e0842004780e88110a007f0481001fc0eac007f03b5001fc11c4007f0497001fc128c007f02b5001fc0e14007f02b3001fc0cac007f0305001fc11f4007f0307001fc106c007f0469001fc0c3c007f04a7001fc126c007f048f001fc121c007f04bb001fc120c007f06df001fc119c007f007b03894001e0902000783838001e0046000780028001e08aa000780c88001e08020007830c8001e031a0007830d8001e0c9e0007815c8001e0112000780c98001e04f2000780008001e0562000783e38001e056a000781c28001e06d2000781d58001e04e6000783dd8001e0a96000781f48001e07a6000783198001e0d3e00078003800fe0cae003f800b800fe08b6003f811c800fe0cda003f8290800fe074203b6800bc0fa4002f01df000bc091c002f0521000bc0e7c002f0237000bc0edc002f03ed000bc08c4002f022902944001e09020007815a8001e06d2000781d58001e0e0e000780118001e000a0007822a8001e0322000782008001e0c32000783e38001e0002000780448001e04f2000780c68001e0326000783dd8001e07d2000781588001e0c720007830d8001e0c9e0007839e8001e0d76000780b08001e01c60007803d8001e05660007801c8001e04e60007815c8001e076a000782388001e092e0007831b8001e0992000781c28001e0656000780038005e0386001780df8005e0c060017800b800fe007e0047824d8011e091e004782438011e0976004782418011e0c52004782338011e0196004781878011e094a004782558011e0c82004780928011e012e004780ab8011e096e004780958011e044a004782638011e0842004781cd81542007f0481001fc008c007f0707001fc0014007f0455001fc0224007f0191001fc1004007f0619001fc0634007f061b001fc193c007f0001001fc1cf4007f06bb001fc038c007f007b001fc0324007f02b3001fc129c007f04a9001fc11d4007f030f001fc0494007f00cb001fc0cc4007f0335001fc0efc007f05a3001fc119c007f005503204005e0902001781d58005e056a001781c28005e04e6001782a58005e05660017801c8005e0e0e0017831b8005e0992001781b48005e05f60017817f8005e024a001780ab8005e0546001780958005e098e001781cd8005e0aa2001782108005e045e001781128005e0a52001780f380f9a000f04810003c008c000f07070003c0014000f04550003c0224000f01910003c1004000f06190003c0634000f061b0003c193c000f00010003c1cf4000f06bb0003c038c000f007b0003c09bc000f02790003c0eac000f03b50003c11c4000f04970003c0ad4000f03850003c0acc000f032b0003c146c000f02810003c001c002f0017001fc126c007f049f001fc123c007f0091001fc121c007f04bb001fc120c007f0629001fc119c007f00cb001fc0c3c007f04a5001fc19040955) (ReplayFast.packedGroup 3 0x3ab000ac1c1c002b0023000ac0014002b0455000ac0644002b0401000ac1864002b07c7000ac0004002b0279000ac064c002b0089000ac1cf4002b003f000ac0fa4002b02b1000ac18e4002b018d000ac186c002b064f000ac0ae4002b02b7000ac0ed4002b0471000ac125c002b0385000ac0acc002b032b000ac18dc002b0047000ac070c002b01f1000ac06fc002b0603000ac15c4002b00150027c0074009f049b0027c1c44009f04990027c123c009f07510027c1a64009f005b0027c121c009f05c50027c12ec009f007b0027c01fc009f00e30027c0584009f04830027c18a4009f04670027c032c009f009f0027c0c3c009f010b0027c0424009f04a50027c12ac009f01330027c055c009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7813c8001e0562000783e38001e09020007815a8001e070a000781b48001e0756000782008001e0c320007830d8001e0c9e0007815b8001e05720007800380056007e001581f48005607a600158319800560d3e0015800a8005e0ca20017832b8005e0a96001781698005e084e0017800b80076003a049a800ac1204002b02b5000ac0da4002b) (ReplayFast.packedGroup 1 0x780008001e0e7a000780118001e0e0e000780028001e08aa000780448001e031a000780c88001e0326))))
def a10 : List (Nat × Nat) := [(3,0xe060f007202440dc05001f00bc04001f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b50019c12440067049b0019c129c0067030f0019c0b9c006702e90019c0ad4006703690019c0f4c006703e90019c1a7c006706d70019c1a74006708330019c0114006701eb0019c03841015000781588001e0e0e000782408001e056a000781c28001e06d2000781d58001e031e000780c58001e032600078003800ce08aa003382a5800ce0dd6003381f0800ce01fe00338176800ce05de00338344800ce0572064e8006c1c1c001b04810006c0ad4001b03850006c0eac001b02eb0006c0f44001b06eb0006c1cec001b04550006c140c001b01910006c0634001b02b90006c0c24001b064f01854001e0562000783838001e09020007815a8001e06d2000781d58001e031e000780c58001e03260007822a8001e0dd60007836b8001e07c2000781768001e05de000783628001e0572064e8002c0004000b00230002c0ac4000b07c70002c1c1c000b04810002c09e4000b00050003c1154000f06710003c064c000f01910003c0634000f000d0003c001c0067028f0019c00cc007f075b001fc1c34007f0743001fc106c007f0311001fc11f4007f0401001fc0fa4007f0619001fc186c007f0223001fc08ac0a4d00338240800ce004600338002800ce08aa0033813c800ce0e0e00338338800ce0326003380c8800ce031a00338006800ce000e00338044800ce000200338158800ce0f8e0033815a800ce070a00338159800ce0656003381da800ce075600338335800ce0d0a00338182800ce061200338185800ce094e00338327800ce09360033815c800ce091e00338243800ce097600338241800ce08ce0033820a800ce003a0033820c800ce0f7607a6800ec0ad4003b0385000ec0da4003b03ab000ec17ac003b0807022d40036050a000d805580036015e000d8053800360832000d83ab800360612000d81858003605e6000d817c80036075a064e8003c008c000f07070003c0014000f04550003c0224000f018d0003c0644000f01930003c09e4000f06710003c0004000f02b10003c1f1c000f04810003c0eac000f03b50003c11c4000f04970003c128c000f02b50003c0e14000f02b30003c0cac000f00070006c1064001b000d000ec007400670033001fc0c44007f041b001fc0c3c007f0479001fc129c007f049b001fc123c007f0699001fc121c007f04bb001fc18a4007f07a1001fc11a4007f0079001fc12b4007f06ef001fc19bc08fd00338240800ce0f8e00338011800ce056200338000800ce04f200338383800ce000a00338338800ce08aa003380c9800ce0322003380c6800ce011200338003800ce083200338006800ce003a0033815a800ce070a00338159800ce0656003381d5800ce076a00338249800ce09160033825e800ce090a0033800b800ce080200338019800fe0cde003f824d800fe08fa003f8253800fe0836030e800ec0ad4003b0385000ec0acc003b032b000ec0eac003b03b5000ec124c003b048b000ec12f4003b0485000ec005c003b0279000ec0074007f0757001fc19bc007f01f5001fc1004007f06b9001fc0c44007f0079001fc106c007f030f001fc129c007f049b001fc123c007f06f5001fc121c007f046b001fc12ec0905001d8182800760596001d823e800760eb2001d820d800760936001d81878129a002f0279000bc200c002f0459000bc0b1c002f046701ed400360f8e000d801180036000e000d820c8003607ea000d838380036000a000d822a800360112000d80c6800360322000d80c98003604f2000d8338800360002000d8158800360902000d81d580036076a000d823880036092e000d825180036056a000d81c28003606d2000d8159800360656000d831b800361026000d82f58003608a6000d84038003608b6000d815c8003608be000d823080036066e000d81a7800360b9a000d83218003608d2000d80b4800360802000d8256800360622000d823f800360982000d820d800360d3e000d83e280036061e000d823c800360956000d810f80036094e000d8252800360936000d824f800360932000d824780036090e000d825d800360906000d823380036082a000d80068005e0abe001783888005e0dce001780998005e00fe001780b08005e02ae0017831a8005e023a06528006c008c001b07070006c0014001b04550006c0224001b04810006c1ae4001b01250006c00f4001b00910006c01f4001b00b70006c171c001b05cf0006c028c001b000d02124001e0046000783838001e000a0007822a8001e0112000780c68001e0322000780c98001e04f2000780008001e0562000783e38001e09020007839e8001e002a000781888001e08fa000782008001e000e001781f48005e0c320017830d8005e002e001d8019800760936001d825380076061e001d823b80076003a003f803d800fe00f2003f8071800fe0196003f8354800fe0592003f813b800fe0b26003f8311800fe0036003f823a800fe0952003f8111800fe0436003f81158149a003b0279000ec1204003b0015000ec0c44003b073d000ec00cc003b00ed000ec0184003b0035000ec037c01dd001782408005e0e0e001780118005e000a0017822a8005e0322001780008005e01120017800a8005e0622001782008005e0c32001780c68005e0c36001783278005e0f8e001780c98005e08fa001781f48005e000e0017839e8005e04de001781588005e056a001781c28005e0566001781958005e0756001781da8005e0926001782458005e097a0017835d8005e00f60017803c8005e01c6001783d78005e090e001782478005e0936001782538005e061e0017823b8005e0196001781648005e0c3e001783da8005e08ea001782548005e04460017810d8005e04560526800ac1cf4002b03ab000ac0ed4002b0471000ac125c002b04a3000ac0ad4002b0385000ac0acc002b032b000ac106c002b030f000ac11e4002b04a7000ac126c002b048f000ac121c002b04bb000ac120c002b0629000ac119c002b0469000ac1b7c002b063b000ac01ec002b05bd000ac197c0b89) (ReplayFast.packedGroup 4 0xd8002800360002000d8011800360562000d83e3800360e0e000d8240800360756000d81da8003608e2000d824b800360946000d815a80036070a000d81b4800360566000d8195800360c6e000d800380036001a003381f4800ce07a60033834f800ce0066003f81e8800fe0dd6003f839d800fe0db6003f83d5800fe08aa003f8281800fe0832003f810f800fe0322003f80c6800fe0572003f822f800fe08c2003f819b800fe0c86003f8234800fe0802003f8188800fe0836003f8187800fe08f2003f83bd800fe094e003f8255800fe094a003f831d800fe0936003f8302800fe091e003f8070800fe090e003f825d81b7a006707c70019c008c006700050019c001c0067000d0019c0ac4006707070019c1204006703b50019c0eac006704910019c126c006704a70019c0c3c0067041b0019c0c44006704010019c00cc007f0419001fc1bb4007f0455001fc0644007f018d0337400ce0902003381d5800ce000a003381da800ce09220033824d800ce094e00338187800ce081a00338233800ce000200338173800ce05d200338011800ce05620033815a800ce06d2003383e3800ce000e00338006800ce07a6003381f4800ce0d3e00338383800ce0e7e0033831e800ce0066003f822a800fe0322003f80c6800fe05da003f8177800fe0c9e003f8319800fe008a003f8070800fe100a003f83fb8035a0067073f0019c0eac0067))
def a11 : List (Nat × Nat) := [(2,0xf007201b805e020), (3,0x3fc1e00e404882040c202e), (6,0x1e00e404881b807c020), (10,0xddc1a506701b80a003e01800bc04001f), (11,0x56a067024005e00f), (14,0x34a0ff059827c12208e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d80c9801b60322006d80c6801b608fa006d8185801b60612006d820d801b60de6006d8327801b6061e006d81fa801b6094e006d820c801b60ffe006d8054801b6075a02f88033c120400cf02b50033c0e1400cf07c70033c001c00cf03d10033c003400cf02850033c1cec00cf00010033c008c00cf02b10033c1c1c00cf03ab0033c0ed400cf04710033c125c00cf04a30033c18dc00cf04c90033c0da400cf02b30033c0cac00cf03c30033c10ac00cf004b0033c1d5400cf02650033c0fcc00cf04190033c017c00cf041b0033c0c3c00cf04790033c129c00cf049b0033c123c00cf07510033c121c00cf04bb0033c120c00cf06290033c119c00cf046b0033c11a400cf081b0033c12b400cf063b0033c1bd400cf04c10033c037c00cf015d0033c16ec00cf05b90033c018400cf00670036c01ac00db061b0036c00fc00db06f30036c063c00db01270036c11fc00db01570036c131c00db06c30036c090c00db00bd0036c14e400db038d0259401ae0b76006b8383801ae0f16006b8329801ae06a601568033c1c1c00cf04810033c18dc00cf04c90033c04d400cf018b0033c055c00cf047f0033c0d4c00cf04c70033c0e6c09890061806a8018601a2006181eb80186017e0776802fc0ac400bf0707002fc120400bf0311002fc11f400bf0401002fc063c00bf018b001f4001e000a000780008001e0046000783e38001e0e0e000782408001e076a000781d58001e09220007824a8001e05d2000782068001e05ce000781758001e0936000782438001e08ce000780c98001e01d2000780038017e094e005f822a8017e0ff6005f81878017e0836005f83318017e0622005f82008017e014a005f820c8017e00e2005f801a8017e01be005f82dd8017e0b72005f802e8017e0766005f81918017e0696005f81eb8017e017e0718802ec103400bb0467002ec0c6400bb0341002ec0f5c00bb00d3038c4016e0836005b81888016e0a72005b820b8016e0486005b82588016e01a204c68027c0ad4009f02b30027c00ec009f003903cd400ce083600338188800ce0c9e0033815c800ce08aa0033815a800ce070a003381d5800ce056600338139800ce0072003382a5800ce01fa003380f1800ce0bae045a8006c0004001b00230006c0ac4001b07c70006c1c1c001b04810006c0eac001b03b50006c11c4001b04970006c128c001b02b50006c0e14001b02b30006c0cac001b000d0019c00cc009f004f002dc0f4400b706db002dc205c00b70419002dc115400b70191002dc063400b70089002dc015400b70401002dc0c4400b7041b002dc1c2400b7030f002dc11e400b704a7002dc18ec00b7049b002dc11a400b7048f002dc18a400b70487025d4015607d2005581d5801560c420055830c801560c360055829b801560c9e0055828180ae2009f00330027c0a6c009f000d0027c0014009f00010027c008c009f02b10027c1f1c009f07070027c1204009f03b50027c0eac009f04910027c1254009f02e90027c1034009f02e70027c0afc009f049b0027c121c009f07fb0027c03ac009f04a70027c0c3c009f041b0027c0c44009f04010027c013c00ab0191002ac063400ab066f002ac106400ab0071002ac18f400ab0035002ac037c013d004f82408013e0756004f80028013e076a004f82488013e0936004f82538013e061e004f820d8013e0622004f82008013e056a004f81c28013e0566004f81958013e092a004f82438013e0976004f80068013e057e004f83838013e0002004f81738013e01d6004f82068013e0ff6004f83b18013e05d2004f83e38013e0066004f81f48013e0046004f81588013e06d2004f822a8013e07c6004f84108013e006a004f806f8013e02ba004f80658013e0832004f80f78013e1072004f84178013e0812004f81398013e034e004f82ea8013e0f36004f80238013e0de6004f83458013e0e82004f80f28013e05c2004f80938013e02ae004f80998013e0e92004f82548013e0742004f81088013e0436004f82978013e0e02004f808a80b7a008f04810023c0eac008f02b50023c0da4008f03e30023c07bc008f08330023c20bc008f01ab0023c06bc008f02b30023c069c008f01b30023c20e4008f03e90023c0ac4008f03850023c046c008f01130023c15ac008f05dd0023c04b4008f02750023c0dbc008f03a502a2400ce001a00338000800ce004600338158800ce0f8e00338383800ce0902003381d5800ce076a00338238800ce092e00338251800ce056a003381c2800ce06d200338159800ce0656003380198011e07a2004780238013e0596004f81828013e08fa004f81838013e0c96004f820d8013e08d2004f81878013e094e004f824d8013e091e004f840d8013e090e004f825d8013e0906004f83fd8013e0dea004f801a8013e0dbe004f820c8013e07ea004f80fd8013e07e6004f83798013e1072004f81858013e031a04548023c1204008f02b50023c0e14008f07c70023c0f44008f00230023c0ac4008f07070023c0eac008f03b50023c11c4008f04970023c128c008f03690023c0acc008f032b0023c063c008f018b0023c064c008f04550023c10ac008f01ed0023c1d54008f03f30023c1064008f003f0023c1004008f03110023c106c008f030f0023c11e4008f04a70023c041c008f049b0023c1c24008f048f0023c206c008f04870023c11ac008f04bb0241400fe08aa003f815a800fe06d2003f81d5800fe0c32003f830d800fe0df2003f8327800fe0572003f822d800fe03ba003f8123800fe0a1a003f8287800fe0a72003f81bb800fe0482003f81f3800fe0702051c8019c0034006700050019c0004006700230019c1f1c006707070019c1204006703b50019c0eac006704910019c1254006702e90019c1034006702e70019c0bac006702bf0019c126c006704870019c119c0067043f0019c10c4006701930019c129c006704550019c0c3c0067041b0019c0c44006704010019c0294006704190019c01c4006700350019c037c0195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x31813d800c609220031824d800c60dae0031815f800c61042003180ae800c601be0031801a800c6078600318253800c6061e0031820d800c6062200318200800c6055a003180c4800c6026a00318176800c602ae003180188019e0832006784178019e008e05d48018c0eac006303b50018c12440063049b0018c129c0063030f0018c106c006303110018c013c006302e90018c0a14006306370018c13240063063d0018c16ec006305b90018c0d4c0063005d0018c1314006303b30018c08d4006300310033c0d2c00cf05210033c0b8400cf024d02584001e001a000781428001e0046000781588001e0f8e000783838001e09020007815a8001e070a000780038019e07a200678033801b608aa) (ReplayFast.packedGroup 2 0x318383800c609020031815a800c606d2003181d5800c6000e00318011800c6056200318002800c6000200318173800c60f8e003181f4800c607c600318316800c61056003181c2800c6056600318195800c6076a0031824a800c6090e0031825d800c6001a00318142800c61066))))
def a12 : List (Nat × Nat) := [(3,0xf007203800dc020), (6,0xf007201b807c020), (24,0x3c01c80c105701f40dc020), (25,0x1ac434a10007f83f41f20e406f02f8140054027811c080029), (31,0x1d0434a10007f83b81c80be05801f00f0040), (35,0x1d041fe0fc07803901c20c105e82b813e081), (39,0xd282b80ca02e), (42,0x7410d284001fe0ee07082bc0f8078), (45,0x74235884001fe0fd07b03b81c80be032015009e04b), (46,0x69415c04f025811c05c017), (47,0xdde0ff07803b81c80e005f02c0102040), (48,0x1bb8d8a554035813c096047), (53,0xe8071736295502e014e07801b80d405e028013c06000e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b10003c1f1c000f07070003c1204000f03ab0003c0ed4000f04710003c125c000f04a30003c0ad4000f03850003c0acc000f032b0003c1f8c000f00530003c12ec000f06290003c11a4000f04ad0003c001c001b04550006c1e04001b01930006c0644001b018d0006c2124001b00050006c0064001b000d0012c1244004b00250016c126c005b04010016c129c005b03110016c106c061d000d8152800360e0e000d8240800360272000d809d80032003303eb000cc0acc0033034f000cc1d4400330461000cc126c003302b9000cc129c0033030f000cc106c00330311000cc100400330621000cc15c4003301d7000cc1894003307c9028d4003607d6000d8159800360656000d831b80036076a000d81d5800360982000d8276800360ca6000d82e6800360c42000d8230800360ae2000d815c8003603ae000d83128116a000b04810002c0ad4000b02b30002c0014001b003b0006c00e4001b02dd0006c0f2c05a9000782408001e0756000781da8001e08e20007824b8001e09460007815a8001e070a000781598001e0656000780008001e0fc60007825d8001e0c52000782348001e095a000782418001e08ce000783e38001e00a6000781f58001e0e0e000780118001e028e000781588001e06d2000780378001e0cee0007820c8001e05720007822f8001e08c2000781a78001e098200078003800360e4e000d8002800360cfa000d83958003607c6000d835980036042e000d823580036050a000d80f58003603d2000d83ed800360c3a000d801a80036001a0019814b80066030200198297800660032002d8177800b605c2002d8327800b60f7a002d81a1800b60e32002d8148800b6067a002d827e800b60b56002d81b9800b6005604b8800cc0a5c00330481000cc0eac003303b5000cc11c400330497000cc128c00330629000cc11a400330001000cc1c1c00330637000cc1324003302b3000cc0cac00330139000cc04ec00330615000cc13a400330311000cc106c003306dd000cc0c3c00330343000cc129c00330777000cc162c00330499000cc0cf40033002b02d5400360902000d815a80036070a000d8159800360656000d8000800360fc6000d825d800360906000d8029800360f8e000d8011800360562000d833b800360572000d823080036069e000d81d580036076a000d823880036092e000d8251800360c52000d823480036095a000d826080036000e000d8002800360e56000d82358003600de000d820c800360e4e000d838380036028e000d833e80036042e000d83ed800360c3a000d802c80036006a000d80638003601b6000d822f800360d66000d80f5800360fd2000d8109800360fce000d80f480036050a000d823380036028a000d809e800360282000d80068006605c2001983de800660022001981a3800660e320019819e8006606760019819c800660b56001982d08006606460019800180f5a002304830008c119c002307070008c1204002305f30008c165c0023079b0008c0064002300110016c113c005b04250016c0f5c005b00930016c010c0b9d000d824080036056a000d81c2800360566000d8195800360002000d83f1800360976000d82418003600a6000d83e3800360046000d8158800360cee000d815c8003608c2000d81a7800360756000d81da8003608e2000d824b800360946000d83148003608d2000d8256800360982000d800380036000a000d83958003608d6000d8037800360832000d8393800360e0e000d80a3800360cfa000d810b800360fb6000d830e8003600b2000d801a8003601b6000d822f800360d66000d80f5800360fd2000d8109800360fce000d80f480036050a000d814680036028a000d809e800360282000d831b800360992000d809c800360276000d830a8003609c6000d8188800360836000d836e80036061e000d8253800360936000d824c80036001a002d81a3800b60eee002d82ae800b6067a002d8016816aa001b04830006c119c001b07070006c1204001b05f30006c165c001b06990006c0064001b044f0006c00f4001b04250006c024c0b9d000782408001e08c20007822f8001e0e0e000780c78001e0316000780318001e0fb2000783278001e05de0007809c8001e027606528002c1204000b03ab0002c0ed4000b04710002c125c000b04a30002c0ad4000b03850002c0acc000b032b0002c1f8c000b04bb0002c18a4000b04690002c12b4000b07070002c18dc000b04c90002c0bac000b0615023f40006004600018158800060f8e00018383800060902000181d580006076a0001823880006056a000181c280006001a0001814280006000e000181f4800060002000581e8800160db60005840b800160a6e00058223800160ada0005820c8001608aa00058216800160caa0005805681282000300070000c0034000302850000c0014000300230000c1c1c000304810000c0004006304550018c19d4006301910018c0634006307570018c0bb4006302ef0018c1064006307d50327400060902000181d580006000a000181da8000609220001824d80006094e00018187800060836000181888000608020001815a80006070a000181598000606560001824a80006090e0001825d80006000200318173800c60f8e00318003800c607d20031814d800c6001a00318142800c6004600318158800c60e0e003181b4800c607c600318415800c60c5a00318419800c604f60031836b800c6057e00318410800c6006a0031806f800c602ba003180188019e05de006783798019e00ce006d820c801b61072006d8337801b6105e006d8154801b6024e006d8139801b6034e006d80ab801b60f36006d8099801b60e92006d8254801b60736006d81d0801b60456006d81f8801b60a42006d8297801b60e02006d81c58140200cf03ab0033c0ed400cf04910033c126c00cf04a70033c0c3c00cf040d0033c119c00cf02e90033c18f400cf05bb0033c16e400cf005d0033c0ecc00cf03230033c0d2c00cf03d70033c02fc0e31) (ReplayFast.packedGroup 3 0x4a3000cc18dc003304c9000cc0ad400330385000cc0c1c0033047d000cc0c240033030b000cc11a40033041b000cc193c003304ad000cc0c3c003302b9000cc11fc003304a7000cc140c0033049b000cc19e400330751000cc19cc0609000d8152800360562000d8383800360902000d81d580036076a000d823880036092e000d8251800360c6e000d826480036056a000d81c2800360566000d8195800360786000d8010800360856000d840b8003603da000d802f800360836000d81878003608f2000d8253800361032000d824d800360976000d83a8800360c52000d83398003608d2000d8256800360982000d823f800360f12000d80c7800360316003e8003c0004000f02a50003c008c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49b000dc123c00370487000dc12ec00370629000dc11a4003702a5000dc1c1c0037029d000dc0d5c003703b7000dc009400370699000dc1c4400370277000dc006c005b07990016c1504005b05bf0016c12bc005b02750016c0924005b020d02b9400960122002580058173a00330707000cc1204003303ab000cc0ed400330471000cc125c0033) (ReplayFast.packedGroup 1 0x37041b000dc0c3c00370481000dc0eac003703b5000dc11c400370497000dc1294003704a3000dc0ad400370385000dc0acc0037032b000dc129c0037))))
def a13 : List (Nat × Nat) := [(0,0x7803900dc020), (2,0x1e00e407002b80de060), (3,0x78039015c020), (6,0x3fc1e00e406082bc10206f), (8,0x5a60a604a01e00cc05701b00d005c028013409404901b80c005c011), (12,0x2000ff07803901c00af03e01e00de060), (13,0x6ee0a604b02500ff07e03c01c80cf06602e80de06c034019c0be04902080dc060011), (18,0x128034012408203701800a404c011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b831b8006e0012001b824d8006e094e001b81878006e0836001b81888006e0802001b82658006e08ba001b82338006e073a001b822f8006e0f8e001b80378006e0826001b82248006e0046001b825a8006e0036002b805a800ae016600d68011c1f1c0047025d0011c0fa4004704810011c0004004700090011c126c004704a70011c0c3c0047041b0011c0c44004704010011c0f24004702b50011c0acc004701a90011c1174004706670011c1c94004706190011c0a3c004702190011c085c004702130011c1c7c08d5001b82408006e0002001b81e48006e056a001b81598006e0352001b822e8006e08ce001b83e38006e00de001b82098006e0892001b81d58006e06d2001b800c8006e0ede001b81f18006e04ba001b81f48006e0016001b80048006e0936001b82538006e061e001b820d8006e0622001b83838006e0036002383ce8008e0c7e002380988008e02c2002380aa8008e02b2002381478008e018a002382f7811d200370481000dc0004003703c9000dc0ad4003702b3000dc06a40037045d000dc119c003707c7000dc01bc00370413000dc1124003703ab000dc0da400370019000dc1dbc003703e3000dc0974003703e9000dc002c0037039d000dc117c00370707000dc00dc00370659000dc01e400370161000dc006c004705d90011c14940047052d0011c17bc004707230011c10140047074f00ac4006e0902001b80008006e0792001b815a8006e0566001b80d48006e0876001b81478006e043207ae800cc00040033000b000cc1204003302b5000cc0e740033045f000cc0ae4003307c7000cc0eac00330505000cc00240033049b000cc129c0033030f000cc0f24003302b3000cc06a40033045d000cc119c00330385000cc0cac0033043b000cc12ec00330437000cc1c1c003303b5000cc124c0033048b000cc12f400330485000cc003400330413000cc1bb4003306d5000cc012c0033046b000cc005c00330477000cc1e44103d000d8000800360016000d8240800360012000d824d80036094e000d818780036056a000d81ce8003608be000d81e4800360566000d80d480036086e000d808080036000e000d805a80036016600d68005c1c1c001704810005c020c0017008103ce4001e0902000780008001e07920007815a8001e0566000780d48001e08ba000782338001e0892000780048001e0936000782538001e061e000781ce8001e08be0007821b8001e0e0e000780038002e04fa000b806b8002e0fee000b803d8002e0d22000b82fe81e72001302b50004c0acc001301a90004c0f24001303b50004c0eac0013048f0004c109c0013003702374001e0902000780008001e07920007815a8001e0566000780d48001e08ba000782338001e0892000781ce8001e08be0007821b8001e0e0e000782398001e100a0007803d8001e0d220007832c81e72000705370001c15b4000702390001c08dc0007045b0001c093407d9000183e3800060e0e00018240800060756000181da8000608e20001824b8000609460001815a80006070a000181b48000605660001819580006004600018158800060002000381528000e028e000380a08000e028a000380038000e001a0003822a8000e0326000380c88000e031a0003800c8000e07d20003836d8000e00aa0003820c8000e0802000381888000e0836000381878000e094e0003824d8000e091e000383a88000e090e0003825d8000e0906000383148000e08ce000382348000e095a000382608000e0f120003823c8000e0f5a000382078000e04320003810b8000e1092000382358000e0956000381428000e03ee000380f98000e07b20003837a8000e0932000380638000e006a000383de8000e0006000983bb80026067a0009819d800260672000982d5800260b420009801580026001204248001c0004000707c70001c0abc000707070001c1204000700230001c0ac4000700070001c0034000704550001c06440007018d0001c0a94000701930001c0064000700550001c1004000703110001c106c0007030f0001c129c0007049b0001c1d44000703ab0001c0ed4000704710001c125c000704a30001c0ad4000703850001c0acc0007032b0001c123c000704870001c12ec000706290001c11a4000704ad0001c1304000707890001c09e4000706370001c11e4000703690001c103c000708490001c140c000702b90001c1184000705cd0001c05b4000703e90001c1eb4000702130001c120c000702190001c11ac000702170001c12ac000701f70001c051c000701450001c119c000706db0001c1064000703d90001c1bd4000700db0001c0164000700350001c0a14000701f30001c1264000707bd0001c127c000700c70001c01d4000700030005c193c0017001b0005c16dc0017035f0005c0d8c0017009d0005c1294001701410005c1e640017002f0005c1a64001705b10005c002c0f61001b82008006e0622001b820d8006e061e001b82538006e0902001b81d58006e076a001b82388006e093e001b824b8006e094a001b82518006e056a001b81c28006e0566001b81958006e0936001b82478006e090e001b825d8006e0c52001b82348006e0ea2001b83838006e0282001b80a38006e054a001b81588006e053a001b81a68006e06ae001b83138006e004a001b82b88006e0d32001b82808006e0f32001b814881dda000704010001c0c440007041b0001c1204000703ab0001c0ed4000704710001c125c000704a30001c1c1c0007030f0001c129c0007049b0001c1d44000702b50001c0e14000702b30001c0cac0007048f0001c121c000704bb0001c18a4000704690001c12b4000704c10001c1e24000704790001c120c000704670001c05140007013d0001c0504000701470001c0a94000702b10001c0abc000703690001c0f140007001b0001c16dc000704c30001c0a84000702350001c15c4000704f30001c0a54000703950001c1ddc0007057d0001c0cec000703390001c080c000705a10001c000c08c9) (ReplayFast.packedGroup 3 0x7830c8001e000e002b8011800ae0826002b8376800ae08d6002b83b6800ae019e002b8091800ae02ba01528011c02d4004700b3006b4001e09020007815a8001e06d2000781d58001e0e0e000780008001e0792000781598001e03520007800c8001e0ede000783e38001e04ba000781f18001e07d2000780048001e0936000782538001e00360007823b8001e0c5a000780058001e08ba000780038008e0826002383768008e08d6002383b081db2000f00010003c002c000f04810003c0024000f049b0003c129c000f030f0003c0f24000f02b50003c0acc000f01a90003c10dc000f063d00034006e0902001b80008006e0792001b815a8006e0566001b80d48006e0032001b83b78006e0016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x781e48001e0872000780058001e073a0007822f8001e0572000783e38001e0756000782828001e00120007824d8001e094e000781878001e0836000781888001e08020007822e8001e0732000781cb8001e0e0e000781b48001e0032000783b78001e07d20007812e8001e07c60007800d8001e0a860007823b8001e0006000784158001e0c5a) (ReplayFast.packedGroup 0 0x1e0002000782408001e056a000781598001e0352))))
def a14 : List (Nat × Nat) := [(0,0x3c01c8020), (1,0x8003fc1f20ee06f02f81680b3), (3,0x1e00c105702000dc020), (4,0x188834a0e5), (5,0x78039406202f), (6,0x1e006e03080bc04001f), (17,0x6230d980fc05e01f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ab001ac1414006b0385001ac0da4006b0267001ac0f84006b03a7001ac1e3c006b0119001ac16e4006b05bb001ac00dc006b025b001ac00d40073079d001cc113400730695001cc1c8c007300cd001cc17e40073021d0214400d6090200358159800d600a20034801bc1204006f0009001bc126c006f04a7001bc11dc006f03c9001bc0ad4006f02b3001bc06a4006f0437001bc0c3c006f0663001bc16ec006f05b9001bc0da4006f03ab001bc0f84006f0267001bc09ec006f03c3001bc0e74006f045f001bc0ae4006f0707001bc0e14006f050d001bc1584006f027f001bc00c4006f0035001bc1e74006f044d001bc1a54006f0723001bc0334006f05f9001bc0874085100358240800d600120035824d800d6094e00358187800d6083600358188800d608020035830c800d607920035815a800d60566003580d4800d608ba00358233800d6086e00358383800d6009a0035802b800d6088a003581ae800d60cca00358060800d60c0e003581eb800d601a6077e8018c0ad4006303690018c0eac006301c90018c073c0063045b0018c076c07cd002f815a800be073a002f822f800be0572002f81d5800be0a0a002f81e4800be0566002f80d4800be08ba002f8233800be04ca002f8201800be107204128015c1c1c005704810015c0004005700090015c126c005704a70015c0064005706850015c0f24005702b50015c0acc005701a90015c1dbc005704770015c0c3c0057045d0015c119c005703850015c0cac0057043b0015c12ec005704370015c00ac005f046b0017c1e44103d002b8383800ae0902002b8000800ae0012002b824d800ae094e002b800c800ae0d0a002b81e4800ae056a002b8159800ae0352002b821b800ae0ede002b8346800ae02a6002b80aa800ae08ee002b8187800ae0cc6002b8003800ae073a002b822f800ae0572002b83e3800ae0756002b8282800ae0836002b8188800ae0626002b831b800ae0992002b80de800ae0f1e002b83c6800ae0232002b808f800ae0b72002b81ae8107a00330007000cc1204003302b5000cc00040033039d000cc117c003302b9000cc1f1c003303ab000cc1414003303c3000cc00240033049b000cc129c0033030f000cc106c00330311000cc1004003303c9000cc0acc003301a9000cc117400330467000cc1c1c00330385000cc0da40033028d000cc0fac00330233000cc103c0033006f000cc104c003300190015c1dbc0057025d0015c0f8c005700030015c17d4005707690015c18640057028f0015c085c005702130015c11ac005703d90015c1c7c005700870015c02140f3900198000800660902001983e38006600de0019820980066000e001981198006607d60019815a80066073a0019822f800660572001981d5800660a0a001980048006609360019825380066061e0019820d8006606220019820080066070a00198159800660656001981e48006603520019821d8006609760019821b8006608ba0019838380066020200198015800660032002f8235800be01ea002f8016800be021e002f8423800be101e002f83be800be000606188016c1204005b00010016c0f24005b02b50016c0acc005b01a90016c10ec005b079f0016c1ebc0f39002b8240800ae0002002b81e4800ae056a002b8159800ae0352002b822e800ae0e0e002b813d800ae0056002d8235800b6010e002d804281e72005704810015c0004005703c90015c0ad4005702b30015c06a4005704370015c00240057049b0015c129c0057030f0015c1f1c0057006f0015c104c005701010015c0e14005700070015c0da40057040f0015c08cc005703eb0015c0e740057045f0015c0ae4005703ab0015c1414005703c30015c18dc0057041b0015c0c44005704010015c132c005707070015c0f84005705f10015c1da4005704750015c09640057025b0015c03c4005703c70015c12d40057078f0015c059c0057015b0015c1d3c0057021502f64006e07b2001b80878006e0222001b82fd816b200330481000cc1f1c0033006f000cc0ad400330385000cc001c00330369000cc103c00330233000cc0fac00330001000cc0e740033045f000cc0ae4003303ab000cc1414003303c3000cc18dc00330009000cc126c003304a7000cc0c3c0033041b000cc0c4400330401000cc132c003303c9000cc0acc003301a9000cc10ec00330707000cc0f84003305f1000cc1da400330475000cc09640033025b000cc03c4003303c7000cc12d400330847000cc059c02a5000782408001e056a000780008001e073a0007822f8001e0572000783e38001e0756000782828001e00120007824d8001e094e000781878001e0836000781888001e0802000781598001e0352000781e48001e0732000781cb8001e0e0e0007821c8001e000e00198158800660032001b82a18006e0036002b83b7800ae07d2002b829b800ae0ada002b8001800ae0c32002b80c4800ae0c56002b82c3800ae048a002b822d800ae047a03ec800dc0ac400370481000dc000400370009000dc126c003704a7000dc0c3c0037041b000dc0c4400370401000dc0ad40037039d000dc117c003702b9000dc1f1c00370707000dc0eac0037018f000dc003400370619000dc104c003703f5000140066000e001981588006609020019815a80066056600198000800660352001981e48006608720019831b8006600120019824d80066094e001981878006608360019818880066080200198265800660f8e001983838006606d2001981d58006607d60019803780066082600198006800660ede001981f1800660032001b82ec8006e0e4a001b830c8006e031204b4800cc120400330001000cc0f24003302b5000cc0acc003301a9000cc00340033076f000cc0e740033045f000cc002400330023000cc117400330467000cc1124003307c7000cc0fac0033000b000cc126c00330385000cc0cac0033043b000cc12ec00330707000cc0a3c00330219000cc11ac003307a3000cc20840033079d000cc01e40cb1) (ReplayFast.packedGroup 3 0x4a70015c0064005704770015c00bc005703c90015c0ad4005702b30015c06a40057045d0015c1c1c0057076f0015c1a140057002b001ac00dc006b046b001ac1bb4006b00350209400de090200378000800de00120037824d800de094e00378187800de07920037815a800de0566003780d4800de08ba00378233800de070a00378195800de08760037825d800de086e00378383800de0f220037804281e72006b0481001ac1f1c006b0001001ac0024006b049b001ac129c006b0019001ac11dc006b002f001ac00ac006b027b001ac0f24006b02b5001ac0acc006b01a9001ac10dc006b0707001ac1a14006b076f001ac1a34006b030f001ac198c006b0007001ac0e74006b045f001ac0ae4006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35824d800d6094e0035800c800d608ee003581f4800d607c600358316800d6005e003581e1800d6061e0035820d800d6062200358200800d6079200358159800d603520035821b800d60d3e0035834e800d6037a00358022800d60a1a003582b0800d602ca00358018800d60e1606188015c1204005707c70015c0004005700090015c126c0057) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x358240800d6000e0035815a800d6073a0035822f800d60572003583e3800d6075600358282800d600560035839c800d60826003581b4800d60e0e0035812e800d60012) (ReplayFast.packedGroup 0 0xd60002))))))
def a15 : List (Nat × Nat) := [(3,0xf006082b80dc020), (12,0x1e00cf06082000dc020), (13,0xb4c5540b081780a003e018008003e011), (21,0x1e00e006082000dc020), (22,0x4401e009e0480140060020), (23,0x34a0ff072830409e00f), (24,0x34a0f906082f41720b3), (26,0x3c018209104001b8060020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f821e800be0012002f824d800be094e002f8187800be08ba002f8233800be070a002f8195800be0876002f825d800be086e002f83e3800be06d2002f80178010e08ee004383428010e0cc6004380218015600a2005582098015607e6005584098015608d6005583fd801560f22081e8028c120400a302b50028c0acc00a300010028c06a400a307070028c0f2400a300070028c115400a3043d0028c002400a3049b0028c129c00a3030f0028c117400a304670028c0e1400a3032b0028c10ec00a304bb0028c0e7400a3045f0028c10dc00a306370028c132400a304350028c100c00a307f90028c00f400a3079d0028c03940ed50043800c8010e09020043815a8010e0002004381ce8010e08be0043815c8010e0566004380d48010e0792004381cc8010e072e004383e38010e07560043821c8010e0a86004380068010e0006004381fa8104a005f00190017c1204005f02b50017c0acc005f00010017c06a4005f07070017c0f24005f00070017c1154005f043d0017c0024005f039d0017c117c005f02b90017c1174005f04670017c0e14005f032b0017c10ec005f04bb0017c1f1c005f03ab0017c1e04005f002b0017c10e4005f000d0017c104c005f08130017c11ac005f00f50017c0f6c005f064d0017c1e74005f065b0017c02ac005f00a7006b4006609020019815a800660002001981ce8006608be0019815c800660566001980d4800660792001983e38006607560019828180066087200198006800660826001980fc8006603ea045a8003c1204000f06370003c0004000f00090003c126c000f04a70003c0c3c000f041b0003c0c44000f04010003c132c000f02b50003c0e74000f045f0003c0ae4000f02b30003c06a4000f03c90003c1f1c000f07070003c0da4000f03ab0003c0f0c000f05050003c0064000f02b10003c010c000f027b0003c001c005f076f0017c0f8c005f050d0017c1584005f00390017c00dc005f06190017c06240969000782408001e0f8e000780008001e00120007824d8001e094e0007815a8001e073a0007822f8001e0572000781d58001e0a0a00078003800be0032002f8026800be08ee002f8017801460e0e0051802180146029e0051815880146061e0051820d80146062200518200801460792005181598014603520051822e8014608ce005181c28014606560051821d8014609760051821b801460c6e0051826480146031e00518331801460c320051801e80146006a0051806f8014608d60051820e80146010a079c8026c0ac4009b04810026c0004009b00090026c126c009b04a70026c0c3c009b041b0026c0c44009b04010026c0ad4009b039d0026c117c009b02b90026c0acc009b01a90026c0f24009b07c70026c1c1c009b03ab0026c00ac009b004d0028c186400a3018f03b74010e0032004381588010e000e004382408010e056a004380008010e073a0043822f8010e0572004383e38010e0756004382828010e07860043831b8010e00120043824d8010e094e004381878010e0836004381888010e0802004382658010e0792004381598010e03520043822e8010e08ce0043821b8010e0e0e004382648010e06d200438021801460ede005181f48014607c60051839c801460826005180268014608ee00518017801460c5a0051831e80146007a0051806f80146005a005180de80146006a00518286801460ac20051830c80146006e005180c4812d2009b07c70026c0fa4009b02b10026c1204009b00010026c0024009b049b0026c129c009b030f0026c106c009b03110026c1004009b02b50026c0e74009b045f0026c0ae4009b02b30026c06a4009b03c90026c1c1c009b03ab0026c08cc009b002b0026c14dc009b056d0026c1864009b01890026c18ac009b05870026c0914009b045b0026c08f407d90043800c8010e0562004380038010e09020043815a8010e0002004381ce8010e08be0043815c8010e0f8e004381d58010e0a0a004380048010e0936004382538010e061e0043820d8010e0622004382008010e0792004381598010e03520043822e8010e08ce004381c28010e06560043821d8010e09760043821b8010e0e0e0043831b8010e0992004380c78010e01ee0043830c8010e00560043823b8010e005e004383318010e006a004382358010e007a0043806f8010e0c220043820e81e72007b041b001ec0c44007b0313001ec16e4007b05bb001ec00ec007b041f001ec0354007b00d1001ec0f5c007b00bf03bf400ee0182003b805e800ee07ae003b806981dfa007303c3001cc14340073003102b0400d607860035815a800d606d2003581d5800d607c2003580de800d60a1a0035801881582005703eb0015c08cc000500198240800660002001981e480066056a001981598006603520019822e800660e0e0019801a800660032002b8235800ae010e002b804281e7200330481000cc18dc00330001000cc00240033049b000cc129c0033030f000cc106c00330311000cc1004003304cb000cc0ad40033039d000cc117c003302b9000cc0f0c003307c7000cc0eac00330505000cc0da40033002b000cc0f8c0033025d000cc00d40033027b000cc143400330561000cc00dc003304b5000cc00c400330007000cc1ce400330413000cc1c1c00330019001cc11dc007303e9001cc18b40073002f001cc0f24007302b3001cc06a400730437001cc1a7c0073069d001cc1c8c00730045001cc1d3c0073016500ad400de0756003780ee800de03ca0037822d800de038e0442801ac1204006b0001001ac0024006b049b001ac129c006b0019001ac11dc006b03c9001ac0ad4006b02b3001ac06a4006b0437001ac0c3c006b0007001ac0e74006b045f001ac0ae4006b07c7001ac0eac006b0505001ac00ac006b0739001ac104c006b063d001ac0da4006b0707001ac0974006b03e9001ac0f8c006b062d001ac00bc006b0035001bc00b4006f00df001bc0574006f05b9001bc16ec006f0155001bc054c006f035d001bc0d4c0cc9) (ReplayFast.packedGroup 3 0x558021801560872005581198015607d60055800c801560e0e0055822a80156087a005581c28015606560055821d8015609760055821b8015606d2005583c1801560be2005582098015608ea00558391801560202005580788015602a6005580b38203a008700190021c1204008702b50021c0acc008700010021c06a4008707070021c0f24008700070021c11540087043d0021c1174008704670021c0e140087032b0021c10ec008704bb0021c1f1c0087000d0021c104c008708130021c11ac008700f50021c0f6c0087064d0021c1e74008701230021c1ba40087015d00a9400be0032002f814d800be0902002f815a800be0566002f8000800be0352002f8383800be0792002f8003800be08aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c7002bc0eac00af03eb002bc1e0400af0043002bc10e400af0233002bc14dc00af056d002bc015400af0565002bc14ec00af0553002bc070400af01d5022d401560f8e0055824080156056a00558159801560002005580d4801560792005580048015609360055825380156061e0055820d80156062200558200801560c3200558003801560f02) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4a7002bc0c3c00af041b002bc0c4400af0401002bc00bc00af0619002bc006400af0007002bc0ad400af039d002bc117c00af02b9002bc0acc00af01a9002bc0f2400af) (ReplayFast.packedGroup 0 0xaf0481002bc000400af0009002bc126c00af))))))
def a16 : List (Nat × Nat) := [(3,0x7803040dc020), (12,0xf005f81b80c2020), (21,0x8003fc1f20cf05f02d01660af), (23,0x4001f20f004001b80c2020), (26,0xd284001f20c105f02cc15e091), (27,0x34a0fd06082f41720b3), (28,0xd284001f20c105f02cc1600a0), (29,0x1ac4aa806702a013c096047), (30,0x1d08d625540a703940dc05e02a014009e00e), (33,0x780238100079037018405e020), (38,0x1e00cf05f02bc102020), (40,0xf007002000dc05e028013c04001f), (42,0x7c03c019e09104001b80c2020), (43,0x4001e00cf04001b80c2020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd81cc80036072e000d83838003607d6000d83c080036001a00598235801660aca0059807a8016600ae0059821c801660466005982b7801660aa60059813a8016603aa00598278801660a9200598279801660af2005982be8016606ce005981c380166040a04f6802bc120400af02b5002bc0acc00af0001002bc06a400af0707002bc0f2400af0007002bc115400af043d002bc002400af045d002bc119c00af0385002bc0cac00af043b002bc12ec00af039d002bc117c00af03db002bc1e4c00af079d002bc196c00af00ab002bc029c01ad000d8003800360f02000d83e38003607d6000d800c800360902000d815a800360566000d8000800360352000d8383800360792000d822a80036087a000d8004800360936000d825380036061e000d81c2800360656000d821d800360976000d81ce8003608be000d821b8003606d2000d83c1800360826000d80068015e086a0057821c8015e0466005782f88015e08ea005780788015e101a005783188015e0f0e079c8017c0064005f029b0017c1204005f00010017c0024005f049b0017c129c005f030f0017c106c005f03110017c1004005f03c90017c0ad4005f02b30017c06a4005f045d0017c119c005f03850017c0cac005f043b0017c12ec005f04370017c1f1c005f07070017c18dc005f04c90017c00bc00af0619002bc015c00b30477002cc1a1400b30663002cc014400b3080f002cc104c00b30119002cc0fd400b306f1002cc1fec0079) (ReplayFast.packedGroup 3 0x59822d801660a32005981fb8178200a300190028c0a6c00a304810028c0ad400a302b30028c000400a301a90028c1c1c00a303c90028c001c00a304550028c10f400a300090028c126c00a304a70028c0c3c00a3045d0028c119c00a303850028c0cac00a3043b0028c12ec00a304370028c1f1c00a304770028c1a1400a306630028c014400b30413002cc0fd400b306f1002cc11ac00b307fb002cc1e44103d000d8240800360c6e000d8000800360012000d824d80036094e000d8187800360836000d8188800360802000d826580036005e000d83e38003604ae000d825a80036047e000d800c80036000e000d815a80036073a000d822f800360572000d81e4800360566000d80d48003608ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd80288003607d6000d83c080036001a004382858010e0c320043802a8010e049e00438021801660aca0059821c801660466005982b7801660a7600598138801660382) (ReplayFast.packedGroup 0 0xd81d5800360536000d800c80036005e))))
def a17 : List (Nat × Nat) := [(6,0x1d043661a507f83c01d40e606002cc1580a804001b80c2020), (43,0x3c010006e02800bc040011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s18 := by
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
  exact h18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1069 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1069 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1069 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1069 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1069 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1069 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1069 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1069 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1069 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1069 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1069 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1069 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1069 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1069 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1069 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1069 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1069 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1069 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1069 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1069 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1069 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1069 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1069 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1069 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1069 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1069 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1069 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1069 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1069 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1069 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1069 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1069 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1069 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1069 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1069 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1069 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1069 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1069 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1069 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1069 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1069 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1069 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1069 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1069 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1069 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1069 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1069 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1069 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1069 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1069 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1069 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1069 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1069 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1069 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1069 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1069 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1069 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1069 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1069 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1069 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1069 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1069 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 46, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1069 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4014) : outRef i%2≠0 → outRef i/2<1069 ∧ newAt (outRef i/2)=i := by
  by_cases he0_31 : i<1984
  · by_cases he0_15 : i<960
    · by_cases he0_7 : i<448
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
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_11 : i<704
        · by_cases he7_9 : i<576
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
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
        · by_cases he11_13 : i<832
          · by_cases he11_12 : i<768
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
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
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
      · by_cases he23_27 : i<1728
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
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
  · by_cases he31_47 : i<3008
    · by_cases he31_39 : i<2496
      · by_cases he31_35 : i<2240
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
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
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
      · by_cases he39_43 : i<2752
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
    · by_cases he47_55 : i<3520
      · by_cases he47_51 : i<3264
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
            · have h := routePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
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
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
      · by_cases he55_59 : i<3776
        · by_cases he55_57 : i<3648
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
            · have h := routePg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
        · by_cases he59_61 : i<3904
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
            · have h := routePg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4014 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4014 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4014 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4014 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4014 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4014 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4014 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4014 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4014 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4014 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4014 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4014 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4014 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4014 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4014 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4014 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 45, newAt (1024+i.val)<4014 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1069) : newAt i<4014 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_8 : i<512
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
