import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3c586f4101840d18f840f19006d90ea46020e9071a0e9c5ff1c605c00e2c35f16483591b5435b16403210bbc58d17e8f133c4814d13e45b83c440c113c40c013984fa13c84ed3c40384040837b019431c0c4005403e005201440f603d4147050813c03b80ec02ec0b702c40b00118043 else 0x3d4cf2e3c6c84f199c666199467719e067a246065021106522118605183481a206460c2060927165859d1fb459b1facf933e08f2d3c6841e108883d109083f0eb43ac20583ab20548c220503640da03631fa436222a47e60becf1909bc26e09b4f1805441533dfcf753d64f4e3cfcf29) else (if page < 3 then 0x36c4d1f2e60d042cb4d023400b2c33f8af53560af4354cd5233ecaba33e4cf52ae4cf33484a6f29b8d1a29b4d1829b0d171424c553010c572bb0aeb3140ae9299cc0b2994a643000bfe2ff4a612b6ca4b2924fa53e84f853d547211c8cfa43e80f8422e4fa71b94f3a3ce0f9f3e0cf5e else 0x3a50d483518d4b39d8cca3a88ea33218e903b0ce722fb8e6b2face8939a0e5a392ce792bfcafe2bf4e8039f4ac539b8e44390ce5529e0a7729d8e5d3960e573958e473274ca43638ca63640ddb31e4d7231dce043570c5a317cd5a36dcc37350cc313778c123498c0c3044d2436c8d23)) else (if page < 6 then (if page < 5 then 0x248c91623d08db23488ca22f88b221d084b1ff47ef1f087521c987041ba8682196c60f17185a214dc42d0ec83930da832b09c415604600c83b74ede3c20e2c38b4ed53b58f073870ecf3bece1b3b38efa3c28e09382cec73830ec83be0ebf3bc8f063788de43ad4de53ad8eed35e0d7c else 0x18a0623188061d1868619185461417745db17605d717545d417485ce17305c715a4568158c561157455c156c55315485480f983e40f843de0f6c3d80f5c3d40f4c3cb0f103c10a6c29a0a4c2920a4428c0a2c2880a1828509e44fd36a868633c84e427109b926ac9a9263c93f24d492d) else (if page < 7 then 0x2bb4ae32b74ada2b5ca7229a0a572930a4a291ca2529385c424a892614d49132438507141850523148ad22a089b12fc1490dfc0bd02f031403980563f0cfbe23948e322748982090823208081d200c80220007fe1f4c7d21f387ca1f207111c307071c186ce1b306c61af46bc1ae4629 else 0x3354ce21bacd38357800f2acc34228ecc4e338c6b4062cb8127204722b2cddc37342e93580d633a18e843bd4d2934b0e643ba4eea319cc643a0cc663a08c653b10e813b08c193058e613060c173ac0e5f3ac4ce631d8c742ca0c54314cb253144c2e30b0c023004ab22ffcc262bdcaef))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x20b47db1b4c6a217982ab0ab08933ec00d92614f0236ac6831f68e463930bae10d87191c3c4371be844a0d20779282c9de36fc9e01820b16094ccd6306c00e0910dfb383c4151c545720d0c6ec3f0063228f8fc53124cad27ac80b2604eac3a6ced2280cdc1090417d08f46c72818027 else 0x12d84b512d04af12b44a812a888521e833c0090020005c5ab0de030c0c24122048c08d00f403525d88f624948f523e83bc0ef84bd12f039c0e74350229c88f2300fc11f247dc2030fbc2034fbd1c5cfbb1c58fba18446a118486a015bcfb715c45e43ed8fb23eccefe23ac8ec222c82c) else (if page < 11 then 0x13a0a992a60b0f04d81351a1ca412d98b652ec4e672ec8a9a2c64cce16ccd672eccd15388cb462fe0a912a1ccc2379cb093110c89147c51d3084d3538b8e8835acd892b347a5374cbfc308cc253088c703134e872b40ac928d0a3a28f4df82e98d50357cb261a104a70cb44ba12e04b7 else 0x14209fe33e8af828c8a520f6409722d06f0117069c128c8bf1184466116872b1cb421204a81f21b2055a187079e0db818a020409a0c0047711d812d046c07d11d034a174c69d2d30e022d1cbfa2dd0ad22a70d4e0c3cb453b44e223890c4631b0d652fd4bf931acd1431a4c4c2c54e42)) else (if page < 14 then (if page < 13 then 0x79896210cc8430fe043a072c1e220ec5811608e2105f845605dc90b336444e17cc4493c2417505fc987111042025fc447113060707d446007487312290995060499705b89b426944631bf064f113453a057c45711405f0374045f27609d90d74b580b989d427709d136f060a1b84a54 else 0xfd0aaa0004d512f703b611901da19cc19f154491f0720669060c547075c1d907581d81adc62119c8249114c25b155425c255c5b60b4c2d20610cdb2f00178362cbdd11d4c380ed4b5c05c8b5f2d74427327cb61057019c2d542be2c14a9d3b7c207160065715045391c9c7281508282) else (if page < 15 then 0x353cba82e9ca7e11ec43509c826a0ecc06805bc4430aec43c2d402ba113c448097c451148853817d047117dc45211882cc0b348493404b1e2ea8b0410fcb1a2aa488c21386622efcb9b2224a9e32401c404701db216846a1ad444536d81fc05a88732d683b709e0b6d0ee490524c4b63 else 0xfc929f4ca12c4046510c05e92ea45ea18b42e3))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3f74fdd2c386e03f74fdd0eb49120fac3aa114495b10b83e73f742851d8095e3f747241758b710ee45441a1c454151c6141160cae0a485df255883d3f7415a1218fdd3f74d5e11bc613115c95f104881c0fd04450f54fdd18382680ef83ef3f7446d0fc8456153c46a10c80001220475 else 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd072cfdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd178c80633ccfdd3f7481b3f74fdd3f74fdd3f74fdd3f74fdd1118fdd3f74fdd3f7461f117846b) else (if page < 3 then 0x3bd4cef3f74fdd3f747e81d84fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3430fdd3f74aa43f74fdd3f74fdd3f74fdd3f74fdd3628fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd2ddcfdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd else 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd188cfdd338cfdd3f74fdd3f74fdd3f74e4934c0fdd3f74fdd3f74fdd3f74fdd3f7441408d4fdd3f743f3104cfdd3f74fdd3f74fdd3f74fdd3f74fdd3608fdd245c63c)) else (if page < 6 then (if page < 5 then 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd else 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f744333f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd) else (if page < 7 then 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd else 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd else 0x3f74b233f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd) else (if page < 11 then 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd else 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74aa03f74fdd3f74fdd3f74fdd3f74fdd3f74d693f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd)) else (if page < 14 then (if page < 13 then 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd37b0fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd else 0x3f74fdd2ce0fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74cf43f74fdd3f74fdd3f74fdd3f74fdd3f74fdd) else (if page < 15 then 0x3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd else 0xfdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd3f74fdd))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x5042230407e03d01cc101f80bc03f0407e03700fc101f80dc05f0407e03b00fc101f80ec05f0407e03b01bfd02080f403bf408203d016c101e80b403bf408203d01dc101e80ec03b0407a03b016c101f80f4077f80ec06602bf407603300df902080e4033e4082039014c101c80a4033e408203901bc101c80dc03304072037014f2037019805f88104062011e204101880a78810406202d9784465a111da02d0128037680f405a025ec05e02d015ca4223a4052025004e901c80a404bc80a404a009e4052027012d2819405a025a503280a404b4a02d01480963e111b603b00f806fb00f806c017d807c03a01bae03700b801eb80dc03e017dc03e01900bde01f007801ef00f803c0173c02200f003de011007801e7804401e00bbc02200f005cd016807401b3405a011006da01d0088036680b401a00b9a01d006802e480a403200992029008802648064022009a4032011004c900c802400f48044012007,0xafb0ae50ab70a890a5b0a2d09ff09d109a309750947091908eb08bd088f08610834080707d907ab077d074f072106f306c60698066a063c0626061005e205b4058705710543051504e804bb048c045d042e041803ea03bd039003620334030702da02ad027f0252022401f701c9019b016e0140011200e400b60088005b002d0000) else (0xb884b6e211fb88446e00f004001c40dc06c0340142e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881b40d2031e206f03480c7881bc0da031e206f03681a7881bc0ce02fe206f033813f881bc0d602fe206f035813f881b409a02dfa07103680b7e81c40da04dfa06d0358137881b40d602de206d0358137e81c40da06be206902480a7c81c40d2029f20710348127881a40ce029e20690338126c214db08506c211fb084470817c09e01fc205f02b807f0817c0ae04fc205f02d807f0817c0b604ffa05d02680770817409a01dfa06102e8136e816c09a01dfa05d02d8137e81840ba05bc205d02d8137c8164092019f206102c806708164092019f206102c8126c815c092019f206102c815f081640ae049e205102780469e111de05f027803f7813c09600fbe04f025803e9a111ba04d0228036e813409600da485068213ba084be8212da084a68211f,0xaf00ada0ac40aae0a4a09e60982091e08f008c2089408660838080a07dc07ae07800752072406f606c8069a066c063e061005e205b405860570055a0544052e050004d204a404760448041a03ec03be039003620334030602d802aa027c024e022001f201c4019601800152012400f600e000b20084006e00580042002c00160000)) else (if page < 3 then (0x5f82e416e0b3bf05882bc14f620af055823fb41620ad052d882b414a08dbd05882b414bda0ad0558296b41560a5046d882b41560a5eb05782ac117d60bb05782aeec15e0ab045f582bc15a0abbb05782b4157d20b10548296c41520a5044dc82c41520a5e9054829c14b520a70528226c41520a7052f382dc15e0a7b7057829c10fce0a9053821f9c16e0a9053db82a414e087e705782a414f5e0a9053821edc15e0a9053d682a414a025bf050827c1374209f04d825f6c17609f04ded827c13608bbb04f826c117b609f04e826e7c13a09b045eb82dc12e087d705b827c12fae09f04b821edc13e097043eb82dc132097d704f826412f6e09f04c825e7c132097043e682b411a08bc9054822410f92099044821efa171be8586fa141be84b7e81ec0b603bfa07b03580eef2171bc8586f2141f20750348166ee175f207702b80deea127ba8496e2161b88506e212f,0xa770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601c001aa0194017e01500122010c00f600e000b2009c006e00580042002c00160000) else (0x7e83b41d60cdf90748324153d20e706482a7e41d20e7054fc83a41ce0c98083841a20a18083841b20d18083841ba0d1fd070837413bfa0dd06d8337f41c20dd06dfc83641ae0c9e1068833c123c20d106783274419e0cd048f0834419e0cdd10678334193a20cf065831fb419a0cb062e8833c19a0cbeb06d832c117d60cf065822f6c19e0cb045f5836c19e0cbeb06d8334197b20d10648227a41b20d1064ec832418e0c5d1064831c18ba20cf064831f9c1ae0c7043f3833c18e087d7067831c10fce0d7067831f9c1ae0c9063f3833c1920c7d7067832418fa20cd0648317fc17e0af04fff82fc16e09fff05f82dc15ffe0bf05d827ffc17e0bb057ff82fc1760b7fd05e82b413bfa0bd05d82b6f41760ad04eff83ec17e0bbfb05d82cc157760b3055826efc1760b304dde82ec1660abbf05e82ec167f20b905b8267e41720b7054dc82dc152099ff07b82fc16fee0b7059825fdc16e0b3053db82cc14e097bf05b82cc12f7e0b7059829fdc1720b7059dc82dc1660a7,0xbc30b940b650b360b070ad80aa80a780a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x3a40d3ce067e1030ef817f740bbb605bd902ceb815f440a39e04fcb025e481271c08f7e03fbb01ddc80e6dc06f62031af017d680b6ac05752029a7013cf807e7403b3601b9900ccb805e3c01f1a00d8b005c48026020ff07c8386020ff07e8386020ff07e83e7fc1f60f705fc041fe0f705fc041fe0f706fc041fe0fb06fc041fe0fb07bc041fa0f505ec041fa0f506ec041fa0f5076fe83ec1ea0bdfd07d83d41bbfa0fb07a83b6020ff07e83effc1f60db05dff83ec1d60bbff07d83ac1b7fe0fd07d82effc1fa0fb06dff83f41f60eb8083e41ea0d98083e41ea0e98083fc1f20f7ff07b835c16ffe0f707382dffc1ee0e706bff83e41ee0b7ff07c83dc1affe0f907b839ff41da0cd056fe83b41d60ad,0x88e08790864084f083a0825081007fb07e607d107bc07a70792077d07680753073e0729071406ff06ea06d506c006ab06960681066c06570642062d0618060305ee05be058e055e052f04ff04cf049f046f043f040f03df03b003810352032202f302c4029502660237020801d801a801780149011a00eb00bc008d005e002f0000) else (0x3e015c0780177002b80c002eae02a80bb3815c04e0176602b809802ec8057012005d740ae01d00bad815c0360177e02b00f802cf805601e0059c00ac03000b2b00aa02cce0560138059980ac02600b3201580480165d02b007402cb605600d80595c0ac01700b3f015007c0147c02a00f0028e00540180051500550146702a009c028cc0540130051900a802400a2e815003a0145b02a006c028ae05400b8051f809e03e007be013c07800f7002780c001e9e02a807b3813c04e00f66027809801ec804f012003d7409e01d007ad813c03600f57027805c01eac04f00b003d5009e014007bf012007c0087c02400f0010ce0480138021980900260043201200480085d0240074010b604800d80215c0900170042b012002c0085402400500109e0480078021ea0b305281d4066025d982cb66032d282934a024ff03ffe81f7ec0f7f2079f703bf781bfb40dbd606b,0xa720a430a1409f209c3099409650936090708d808a9087a0858082907fa07cb079c076d073e070f06e006b1068f06600631060205d305a405750546051704e804c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149010000ea00d400be00a80093007e00690054003f002a00150000)) else (if page < 7 then (0xab04d822eac11e08bcb046822eac11a08b9b046822f1c14e087c704b821e5c11e087c7044821e9c11208797044821e9410b16087de06b015fb03781af781b40d7bc0ce027ee06f033ef034819fa819404bb40ca025d2065012fb02f816fb817c0af7c0b2057ea055940477403a00df403a01bb2019004f2019004f201900bf80340173803c00fc08ddfac0d3bf80e003e0183e01c00780307e01f00abc006002afe03380f804ef806701e009dc00ce030013b380aa04efc06601f0099f00cc03c01338019806002667033009c04cfc06401f0091f00c803c01238019006002467032009c048cc0640130091f80ba03e00eb8017406001d6702e809c03acc05d0130075f80b603e00dbe016c07801b7002d80c0036cc05b013006d900b602400dae816c03a01b7e02b80f802e,0x960093e091c08fa08d808b6089408720850082e080c07ea07d507c0079f077e075d073c071b06fa06d906b806970676065506340620060d05ec05cc05ab058b056b054d052d051504fd04ce049f047d045b042c03fd03ce03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7f83bc1c80af0517f83bc1c80cf0515e010007903b01a00c204901c69415a0a9da066032c157c80d40660320088014006d604f025c1136a0afe01c00c7303381900c704365827813809bea0730390145a501ac780bc02000f806802c00ed604f026012e08fa204502181096004001840b605802800836817409c04d822b660bb05be9416b7007802000e206e036018405a011eb06582afec1d60abfb075832fb41d60cbfb07683af9c18e0a7f7073829fdc1ce0c7f7074839fac1cff60db04ded832c137f60db065ef836c137be0db065ee836c137f60dd06dee836c197be0dd06dfb835c12fae0c704bfb835c18fbe0d704bec835c12fee0d906bec835c18fb60d7a5051ee828413b7a0a104ed0827411bba09d04dde82741373a09b046d08274137b20a104cdc8284133b209904bdc826412f32097044d0826412f3a099cb055822f2c13608b,0xa3709fb09bf095b0938090908b408850853081707e807b907a3074c071006e1068a064e062b061505a405820560053e051c04fa04d804b604940472045d043b041903f703d503b30391036f034d032b030902e702c502a30281025f023d0228021301f101cf01ad018b016901470125010300e100bf009d007b0059004400220000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x34e833809d97c190048c460b601b62005a00d2fc02b00595a8aaa09000857e0480043621a6c0a95f8aab5501140840056c834a074d906941e9740b605a02ced81680b301957f0640123901900c5e40660317c01800b10570242d3050018008001f00ec0600290104041fe0ac030010407a03b8083fc17407c03c00ebc018008003c81c40dc05001f00c00520208083fc1c20a803e01040736982800c004000f806e0300168082d415fc1800ac01e8063000810007a83901c20de06802d0140084ff077038417c0b4051027c11c0848083fc1ea0e407082d3b81c80be05b82c015e0a20470212e00f004001c40dc06802800b7b01b80cd065031011955005e01f007c001fe0ee072037817c0b7051694138098b4056011002800d55009e011007fe03ec1d40dd05d7e83e81e80ec06e02f31186cc08203f00fd7f05d00eb1102a0051698038018e847030bc02000f207603781a80c204901c6ee358d7f05700bbdc1900c7043740381fd02f81780bb059026bfc1be09faf051027c11e084afe0cc0267e03d41c80b403a6d035bfc1be0cfff070837ed01380980427e03e01ea0e405a554017804401fa508802d80a0036018008002200eaa801f008803f4a0b6035019806dc20b4050827c109550014006,0xe820e5d0e380e130dee0dc90d970d720d4d0d350d030ce00cbd0c8e0c5f0c3a0c180bf60bba0b470af00aa60a1c09c50952090608f10880081007c6075606f206a90677061305f005b50583054704fe04bf049a0475045003c303ab03860357033f02f602d40298027302370222020001de01af0173014100d0009e006100250000) else (0xb681c80d4066032008ad207203501980c8022af81c80d4066032008a8a07203501980c80229981c80d4066032008a2e07203501980c80229281c80d4066032008aea07202d01580a92503901680ac054ba815006801c00c5d404400a00356404400a00349404400a0035c41d407a03701b00d604a0155c41b407a02f01700b604a00d5c41ac07602f01600ae04600b5041ac07602f01600ae04600b50413805c01e008003a01a00658413805c01e008003a01a00650413005801c00800320160045c410c046013005801c008003c4410c046013005801c008003f4303974238183a81c806a03274038b83a80d5d08e060e607201980c9c58dda0e40325d22d3828813c02200f5d0051027804401eba45a9051008ae8169c144022b5057f04e0072d30270039698130018ddc6c506b015b5883680b4054ddc6c506d016b761b1739833019004c02469c339832009197c19804cd3865fd3867306601334d19cf1182e8075978c47978c420ba01d672310df905a02b806802ebf60b401a62205a02b806802ec445f905a00d2fd1744150028bf45d3bf00a80145fa2e882b00597e0ba36a0ad7698affa407870237683800c1bbc1c0060d620d602b0153581a6c19c04e,0xe0c0dc20d780d2e0ce40c9a0c500c060bc90b8c0b4f0b1f0aef0abf0a5b09f70993092f08cb08670803079f073b072306d706a50659062705db059c056a0538050604e104bc048a04580426040e03cf039d03780360032e031602f102d902a7028f0250022b01ec01ba01880170014b0119010100e900d100bb0089006400320000)) else (if page < 11 then (0x24806401a00b0050025e806c032418c0c40447403401920c60620223b01780b005682a81199809c048023411400cac04e024011a08a0064c80e403a01b00d00678c0a604b0238110087ee05f02bc1540a60477702c015e0aa053023bc01c00d10660320121f00f007483981c80c8f0070034419c0c80487403601a00c90620223b01b80d00668328119c80b405602a014a0a2ea05d02b015608a0157803b41d40e406602b3c01c00d10670330121ec0ee074039c18c0a68003fc1ec0ee06f02fb7817c09f04d025811dec0be05c02dc14c096e805c02c01520a60446c02e014009904b0222000e106f03701b00a0f907b03d01d00d805c6e02f014009d04d0233e81780bb05902a8135800bf05d02d815c09ee605b02a014e0860135b02b81500a7043009be01800b905b02d0131f00f007483981c80a88083f01f00f00700303f01e00ed0750390199f80f007683a81c80acff05f82d01660afea05d02b815608aa203100c8048022fc03dc1cc0d605b6b02d813c09804bfc03641ac0c804c7c03801b20d604c7003641ac0c804c7e03801ba0da04e6d02e813c09c04dfe03801ba0da0667503681980cb0455d027813809b0456b02781300970436b03381900c70437303581900c70437e03ec1d40da05d70030014209e0486582e81580abda067032c157b409e04d8236e81680b30197203501980c805a02b0150045c80d4066032015006802200e0062f607203501980c8022ba81c80d4066032008ade07203501980c8022,0x113610ec10a3105a10110fc80f7f0f350eec0ea30e5a0e110dc80d7f0d360ced0ca40c5b0c120bc90b800b360aed0aa40a5b0a1209c8097f093608ed08a4085b081207c90780073606ed06a40668062c05ef05b30577053b04ff04c30487044b040f03d30397035b031f02e302a7026b023c020d01de01af014d00de0094004a0000) else (0x1ea0b605a02cc14a075012f202d01620af0528244109ec0ee07383181620a9052ff83b81d80eb06682ec117f60eb06f035819e08e0437f833c16e09f04d023810f5e03f017c0b4056027007a5006801c00c00520260045e010007903b01d00d0058bc02000f2076034016007140060020007c0380180082e807c03c01d40e406401a4980cc03601700a004e022bd03e80fc07c03d81a80b540060020007c03c0180082800c004000f807803801050018008001e00e0060020be02000fa07a03601700797c04001f40f407403600f25c06e01f00c005e02a0074b00d803c01800b405400c9701b807c030017809801d7603f01e00ee07203300dad007803481980c80480145b80fc06f035019809c02ea601b00b805002681280893a03d00f807803b015006a3c03e010007c0340160074400a0030010004401c008a401600a004902301100111e02f00f804001f00d005ac008003081780b805001058010006102f01600a0020a601b00a004d02501100191002800c0040011007003220050018008002200c00458010006102e01600a0020ac03600f005902b01200316c03e01b40d406402600b2e80f403c01d40e406401a6f036413e09a04c823bfc1fa0ee07082f8177fe0b704f827412c08ef606f03601ae0c604b77037819e0ca063023b2815409a0470230117d00d8068032418c088fa07703b01d60ca0554580ac03600f006002fbc0a004f826812c08e8003fc1f40f6077037bfc1f40f6077037817d0007f83e81dc0de05f7d02f81780bb055026bf01800bd05d02d0139f80c005e82e81680acbe05c02dc1640a604b7b02f81700b7059025bf01800bd05a02b0139ec0be05c02dc1640a6c005e82e81680ac04e7d03781b80db065026bb01a00cd0650310119d80dc06803341940c4,0x146d141713c1136b131512bf1269121211bb1164110d10b6105f10080fb10f5a0f030eac0e550dfe0da70d500cf90ca20c4b0bf40b9d0b460aef0a980a4109ea0993093c08e5088e083707e00789073206db06920649060005b7056e052504dc04930449040003b6036d032302da0291024801ff01b6016d012400db009200490000))) else (if page < 14 then (if page < 13 then (0x1a742e20ce04001b80c2054028008001de00c0057023c0e3a50a0030015c08001f00c005c02901074238183900e206f032013ec008003e81840b6050010007ed3050018008003e80f80600290106002000dc03e01b80c005e029010003b58858029c08003701840a8050027808001dac40c205f02a013f8185c01ea0f007202000ea0710370140060029e06170078039010007d03881b80a0030014e941fe0fd07c83b81c80de05f5a6078030010007103601a00a003e018008002200eb4c1a50a0030010007d03c815007c03301800838106941fe0f907703781800be05602000fa07101f00c005a020008803ba01c5c0d4066ff07e83901c20de06782f8145a50a0030010007903480f806002d0107030b803c010007903881b80a0030016ecc34a14006002000f203e01b00c005a020d906941fa0f9f006002000e206e02800c005e02d010004401d69828011006002000a003e018008002200ee820f503e01e00eb6982800f506002b810007501f00c005c02d0106ee362817c09e01fd281cf1196982800ff06002fc15c08001800b805a020f006002000fa071037014007c0300168083a11c0c34a08403881bc09e02da083c010007203881b80a003e01800bc0580280075a60a0030010007901f00ec060020f006002000e206e02800f806002f016808001d740ac03e810407b6980abd0434a10007f83ec1dc0e4070833c17e0b703e01e34a11005601c4092030010004401dd0434a0ff07b83b81c207c03c4400e204901800a404001100774107e01f3a083e00f1a50a0030016c0a804001f407c0300105d10d282d815004101cf4238183900e206f03200bf4a14007c0300174080035019807c03001680834a07203501980c802c0145a608f04400a003e01b80c004001f008803ad3050018008003e80f806e0300106942800fc06002d810003e01800b4041d08e061a504201c40de02f016c041fe0f807803b81c00de063830017c0b6a004041fe0c0054018007c03b01800834a0de05f02ec1440a004f8238109a506f02f81440a004f82381097804001e40ec06803080dc033a507d836c18e0be05b027c11d4c06601c40b804d02500b4023dc0de06783241440910470213fc1c20b705a028813e08e0427f82dc1680a204f824411c084d986941fa0fa07603701780b4e8470305a029410806a03300b6f008003c81d80d005802080dfb81d40de06d033c11c087,0x1b6d1aed1ab11a3319da19761903188617f917ba17201693162f158814ee140613d4137112f3127311e811b81121109410550fbb0f7c0f660ecc0e420ddc0d370cc40c2d0bf10bd90b320ac10a5b09f709d209ad092f08e3088a07f2079b070e069b061d05b7052c04ae043d03d90375031102ad024a01e70184012000ba00560000) else (0x3c01900a804802000ca050018008003f900a80538240113c0c1e00ea07201b405be00ed07203301580abd283b81c80be05782474a140060027810003e01800b404001ef0072038012008003701800bc04f0180083c01c80e004802000dc06002f013c0600200075d10780104063e00e40670278120080037017806002000f003b660a801d00d8051f00c805401c40d310078032015009001800a004000eb803c01980c805402000fa06e02800c3c01980c805602000f206e02800c00400110075c01f80f8078033010006e02800c005a028d983e01e00ce054024010006e01d00d80600200077c03c019c0ba054024010006e01d00c004000ed983c019c0ac04802000fa06e01d00d80600200077803381740ac04802000fa06e01d00c004000ed983f00f803a01b69415c05a02b00bbc015c041018e942800c005702a010003e018008003e00fd285001800ae054020007c0300170082b502b812001f007e5e0d282e808203d01456a067024003e00ff00386941f60ee07202f81740b705802bc15802addc6c50d282000fa061028013c060020008eee3628694100079030814009e0300100047110694220050018008002200e8003fc1fa0ee072037817c0a2d2837817c09f048da606002000f207503081780a0030016808002200ed284001fe0e405f02ec16e0afd283fc1c80be0578246c007d03081780b00500107f83781b00d706302dc133780b002000fc07903901840be0540280138092038014808003db308083fc1fa0f007703801bc0d1067830017c0b605882b414208eb4c11002800c0052020008803bb81c80be05802bc1520a50474001fe0e406f033c17c0a20476ee36281840be01fd283fc1c80e1057827fb81c80be05802bc15a0a50475a60880140060029010007402200eddc6c52aa04780bc03e010007c03a00eee07202dc1600af052827c11d69818008002800f806e02d010007c023e00ec072038019c0cd065032012008ce807203601920c60446cc34a0f807a83934a12e07202e80dc03e01800bc05200eb803d41e00e406402000ea0710370140060029d2839019c07103780bee88694058028d28154058028be02000fa06c02a80f2f808003e81b00be05b01e6220d280b0051a504800b0050010,0x19aa192d18f118a5185c18121794170a1673164115aa156d153114c0144213ab1320127b11e4113f10a8106b102e0fff0f740ef60eb70e6b0e2c0e170d8c0cff0c720c0c0ba80b6b0ac40a600a1609bf0969089d07c4075e06fb06970658060e05ab053804b8045503d50358030f02d2025401bc01720140011000c6006f003d0000)) else (if page < 15 then (0x6582b81580abd983fc1fa0f007703901c00cf064030017c0ac04f8243fc1e00ee072038019e0c005f02bc15809f0484041fe0fd07a83c01dc0e807203801bc0d106782f81420900460223f81e0020b5057f0a0030010003e01d80c0052020d2833815c09e007e702e813c03a007e942800c005d027810003e01800a404001eb4c16103401840bc05002480f8076037010007c00f6a022005002680c0052020008803ae804401e009e04801400520209404401e00ae02a014009c04d02480dc0600290100078023a50a003001740b604000f806002901072033c19a0ca063831017e0b105782b414a09a0474b00d803b01800b405401d008e22078030015c09004001b807c0300168082d3044012005001800bc05a020b4c12c08802400d80500268124076030016808001f74034a11004f02400a00300168082e00f004001b80a003001600ac050027d282b805c02c01474038b85c01e008003c81b80a0030016e5f2d305801a209104001840bc05402800838186c82e00f004001b80a0030016d841e00c004001b80a003e0168082d303c018008003281840bc05001f00c00415501e00c004001b80a002f0168080023ac4b4c55404001b80c2054028013c06002d0100047a01c5c0e206f027f2035c19e0c705782ac14b580ab050824011be00ec07203801b80ce066832816e0af056829c121e00ec07203801b80d106702dc15e0a704802335803c019c09004001b80c205e01800a4041d80e406e034419e0cd04654029c142090044eb12d301e40c205d02c8152e00f004001b80ca050b803c010006502800c34a0cf05f027c123e00cf060023f5881680ac054e807203601a20cf06482234a0de06782f814009fe2e170078030010006e03081780a004f01d00d806002d014008001da50b0033818009004001f00dc06a03481900c205e02800f007403601800a004000e0066942e20ce04802000dc06102a01400600200076702400e2061028da60b002000c205e0280134092020d28154074036d285001800ae04001e007c03001700b4041b20d282e8167e00e006882b8122080037018007c0280077802000dc05001f00c005e029010004401dac01e00ce04801474a0e105f027c11de00c0057027812008003700f806002000f6941c20be048023803c010d283b81c80be05802bc11d7107803b81c80be057827811c050026812408202000f6220d281973015807d03881b7b81c80de068033c14a08e,0x1bd71ba81af61a5f1986196418e418a7186b17e0173916c6166015a11523147f141b138e13281281120e1190115310d310460fd30f620ed50e550dae0d6f0d190cdd0c390ba20b150abf0a830a2a09e009960959092a08f808a20858077d066305cb058f051c04ec0461043103a7031d02de02a1021701c0016900b7009200560000) else (0x3819978c420ff07b83c01d40e707202000f207603881a00b005002080c005bfe0fd07803b81d00e407003781a20ce05f02cc15e0ab0508240118088d284001fe0ee07202cc13ffe0fd07b83ac19a0c405a02cc15e0ab0466b007c03c01c80e0067024010006f0320140060020f0072038019e0c0056027c120080037814007e0300140083fc1ea0f0072038019e0c806002f815809f04802000de06402a014006002e016ff83f41ea0f007703901c00de06783341800be0560284121b307f83c01c80e0067830017c0ac04f824010006f02800c005c02dfb07c83d81e00ee07383801bc0d1067832017c0b005702a413e09004700bb5883c01d60e4067833019608003781840a805002680c005a011,0x8760781069c064505bb051404560357029901c000ce0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<971 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4041 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000400000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008081049000000000000000000000000102420100010100020001200000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4042 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4042 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4042 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4042 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4042 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4042 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4042 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4042 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4042 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4042 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4042 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4042 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4042 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4042 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4042 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 11, refAt (960+i.val)<4042 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<971) : refAt i<4042 ∧ rawSeed i=rootMask (refAt i) := by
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
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<4042, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<971) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4042, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<971
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x663803f8198e0816066383318199e08a2066782f18199e00ca06d680e3c1ddc038f028500e3c1dec038f045d00e3c1224038f029300e3c0e84038f041d00e3c1cb4038f06a700e3c1c9c038f070100e3c0f6c038f056100e3c19a4038f022300e3c1664038f01c70333c11a40ccf07870333c15ac0ccf01c50333c169c0ccf0667034ac056c0d2b015d034ac1ca40d2b0391034ac0e9c0a510667820e8199e0e4e066781498199e0742066781b48199e07b6066782f78199e07d6066780fd8199e041a066781058199e082a066781e08199e03a6066782aa8199e07c6066781c38199e06d60667829f815420bdf03a102f7c0da40bdf01d102f7c07540bdf041502f7c0f8c0bdf03b102f7c04940ae105bd8235816f608d205bd81ed816f6052605bd8148816f60e2e05bd82ff816f60b2a05bd8107816f60782041480e3c1224038f029300e3c1ddc038f041d00e3c0a14038f072d00e3c1c04038f077d00e3c09a4038f01c500e3c077c038f05a700e3c09ac038d0357822680d5e009e0357836380d5e09120357814980d5e07420357814880d5e06960357832580d5e0d160357834080d5e0eaa0357826180d5e01ca0357807480d5e09160357831280d5e08de035781aa80d5e06ae05bd82058199a038f045f00e3c1ddc038f06c700e3c1224038f03db00e3c0fa4038f047900e3c1284038f064b00e3c134c038f029300e3c0e84038f036900e3c0a44038f034b00e3c00d4038f078500e3c1874038f00e500e3c03a4038f033b00e3c13e4038f042700e3c14c4038f033900e3c12b4038f04ab00e3c1294038f00e100e3c1264038f048f00e3c130c038f048b00e3c1d74038f047300e3c0244038f001302de4013e0d8e004f82448013e0096004f802781a0200fb0489003ec0f6c00fb0293003ec0e8400fb0561003ec099400fb0777003ec107400fb0285003ec113400fb06c7003ec0da400fb078b003ec1a3400fb02dd003ec106c00fb01c7003ec185400fb06a9003ec0a5c00fb0161003ec056400fb015f003ec058c00fb0469003ec15bc00fb007d02f7c10340bdf059702f7c08440bdf059902f7c16240bdf03d502f7c0fac0bdf05fb02f7c18440bdf041502f7c14540bdf01c302f7c05a407c505d1834a817460c2205d180dd810520b2f055702cbc165c0ba3020502e8c0f5407d5007d83a0801f604ae007d8244801f60522007d814b801f608d6007d81ac801f608d2007d8132801f6050a007d83bb801f60d8e007d81ed801f607d2007d823c801f60942007d8325801f609a6007d8149801f60742007d8334801f60d7a007d8111801f6045e007d8116801f60456007d83c6801f60b32007d8213801f6050e007d819d801f6090a007d8210801f60cf2007d8317801f608fe007d8173801f60556007d8172801f609fa007d82b1801f608be007d8190801f601c2007d8009801f600fa05d18258817460aca05d182bd81746072205d181d2814a209fb0567027ec156c09fb01b5022040b960a1e02e5828880b960782041e816ec1b1c05bb0489016ec192c05bb04d3016ec0a4c05bb0369016ec0fa405bb03db016ec0b7405cb049b0172c0be405cb04a50172c191405cb04ad0172c0cec05cb0427019c4071e091201c783bb8071e050a01c783c88071e0f1601c781ed8071e052601c781d08071e0ac201c781328071e083a01c782268071e0d8e01c781b48071e0c9601c7820d8071e0c2a01c783548071e02c201c780ac8071e02c601c782b78071e04ae01c783a08071e0bde01c7829d8071e051201c781088071e0b3201c781458071e033e01c781ea8071e0abe01c7821a8071e0a2201c7828a8071e07d601c7829b8071e06ce01c781d18071e04fa01c782fd8071e0a3201c781348071e038e02e582b180b96023602e58172813f605d604fd8173813f605de04fd8071813f60c7a04fd8381813f6016604fd8312813f60bba04fd809081cc202370489008dc0a4c023703a1008dc0fac0237027d008dc1b1c0237064b008dc134c02370369008dc13f402370427008dc0cec02370485008dc108402370645008dc1bec02370631008dc0aac02370321008dc01b4023700b3008dc004c023705dd008dc046c0bad04fd8244813f6052604fd8148813f6006a04fd8363813f607b604fd81f4813f608f204fd8250813f6095204fd81d0813f6069604fd8325813f6067204fd8240813f6095a04fd8255813f601c604fd8252813f60d9604fd8070813f609fa05d1824c817460ba20735824781cd601e60735826181cd601fe0735824581cd60bae07358009811ca038f055b00e3c071c088105ef83a0817be04ca05ef8142817be0eee05ef8363817be091205ef8149817be074205ef8148817be069605ef8325817be0cd205ef8111817be0b3205ef8143817be0f2605ef83ca817be0d1605ef8344817be0d0605ef8175817be05ce05ef8176817be098605ef8252817be01c605ef8073817be095a05ef8312817be067205ef81ac817be06aa05ef8398817be0cde05ef808a817be020a05ef82f781cd60e6a05c083cac0a1c0f2b025703cac1ddc0f2b06c703cac12240f2b03db03cac0fa40f2b047903cac12840f2b064b03cac134c0f2b029303cac0da40f2b029103cac00d40f2b078d03cac109c0f2b033b03cac12140f2b042103cac19140f2b062f03cac11fc0f2b02ab03cac168c0f2b045f03cac0c840f2b00e103cac004c0f2b007d03cac12c40f2b056503cac15ec0f2b039103cac0e940a51007d8363801f6019e007d8051801f601e6007d808a801f601fe007d82f6801f600fa05d682d1c10840b47062f02d1c12240b47029302d1c0e840b4703db02d1c1e540b47079702d1c0fac0b4703c902d1c082c0b4705a303ccc0e440a51079780ff81e5e02d6079781eb81e5e0ac60797823381e5e03da07978107810520f2b047f03cac12b40f2b028703cac1b1c0f2b048903cac0f6c0f2b03e903cac11e40f2b029303cac0e840f2b046103cac0c640f2b078f03cac033c0f2b00a303cac1e5407d5) (ReplayFast.packedGroup 3 0x6958059817720ccf04890333c0a4c0ccf02910333c00d40ccf044d0333c1b1c0ccf064b0333c134c0ccf03a10333c0da40ccf034b0333c0fa40ccf03db0333c18740ccf00e50333c03a40ccf033b0333c140c0ccf04270333c17a40ccf03390333c01b40ccf04ad0333c178c0ccf04a50333c01fc0ccf04990333c1d740ccf048f02614198e0912066381498198e0742066383bb8198e083a066383968198e0d4e066380e38198e0a76066381428198e089a066383638198e0c96066382698198e06d2066381488198e0696066381f48198e07b6066383c28198e0c3a0663819d8198e084e0663819c8198e095a066382528198e0932066382478198e0986066382458198e0eba066382378198e08e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c7803e8071e0d8e01c781d08071e07d201c781ed8071e052201c783bd8071e0d4e01c781ab8071e006a01c780e38198e0a76066381448198e0422066382cc8198e05160663833181a5608d20695823581a56069a0695833381a5609360695817e81a5606020695838c81a560f120695825281a5600da0695806f81a56023a069580ef81a56095e) (ReplayFast.packedGroup 1 0x71e091201c781498071e0eee01c7820e8071e050a01c783968071e0e0201c782268071e009e))))
def a0 : List (Nat × Nat) := [(39,0xf00480104062028), (62,0x1e00e4070030015809f04802000de05001f80c0050020), (141,0x7e03c01d40e407003381980ba04802000f4078037814009004101800b4054028), (227,0x1e00e4070033c1800be056027c1200800378140050020), (366,0x1e00ce05702b00de02e), (370,0x7d03381960be05e02c81580ab), (427,0x3c01800ae04802000de05001f00b0050020), (638,0xf007603801b80d1067032812008c), (715,0x10007f83e41dc0e406f02f81560a2), (721,0x70307f83f41f00f707803a01c80e0068033819a0b305782ac14208c04402000c2050027010406002d), (734,0x3641a507f83e81ee0cb05f02f01660aa), (744,0xd283ec1d00e707203601920be05b027c11c088), (759,0x1ee0eb067832c1920c6054829814a08e), (819,0xf0060024010007803a81bc0a003e01800bc05a020), (971,0x3fc1fa0f7075834019a0b405982bc15608c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1450003c1e34000f04270003c0cec000f04850003c1084000f06790003c18bc000f047f0003c12b4000f04a50003c1264000f048f0003c130c000f000700dac11a4036b022f00dac08b4036b022b00dac06d4038f045f00e3c0c84038f00e100e3c02d4038f04b100e3c1594038f057b00e3c0e94038f03910294402d60d8e00b58067802d6014600b58079802d6022a00b58082802d60bda00b582db802d600ba00b5805a810aa036b074100dac1b1c036b048900dac1a34036b02dd00dac06d4038f02e502b14001e0eee000781428001e083a000780648001e0d8e000782448001e0d1a0007816e8001e0366000781498001e0742000781b48001e08360007830a8001e07b6000782b08001e0d52000780b08001e02c6000780ac8001e0ade000780a28001e0d7a000781118001e0b32000781438001e0cd2000782268001e009e0007803e8001e03b60007814b8001e000e01c780cc8071e08be01c780e3814fe0aca053f81c8814a203b706c700edc122403b7029300edc0e8403b7029100edc0d2c03b7064b00edc1a2c03b7068900edc1a0c03b702eb00edc0b9c03b704c300edc129403b700e300edc039c03b704ad00edc189403b7033900edc19bc0e9501c782268071e0d8e01c782448071e0c9601c782698071e052601c781488071e006a01c783c68071e084e01c7819d8071e090a01c782108071e0cf201c783178071e063201c781908071e019e01c780518071e01c201c780798071e022a01c780818071e0c06065880ccc0a4c033303a100ccc0f6c0333020f00ccc082c0333046700ccc05ac07d5000782448001e0eee000780648001e0d8e000783468001e05ba000780d98001e050a0007820e8001e0cd2000783498001e052e000781498001e0742000781b48001e08360007830a8001e07b6000782b08001e0d52000780b08001e02c6000780ac8001e0ade000780a28001e0d7a000781118001e0b32000783a08001e089a000780278001e00fa000781488001e0696000783cb8001e07d6000781068001e0416000782338001e082a000780cc8001e033a000780f68001e0b0a000782aa8001e0866000781248001e070e000780ed8001e0a52000782b28001e036a000783458001e0d02000781758001e05da000781718001e05be000782618001e00ae000780518001e097a000782f58001e000e04d880dac1ddc036b06c700dac1224036b064b00dac134c036b029300dac0a44036b003500dac1e34036b042700dac0cec036b048500dac19e40b4501458244805160526014581d0805160d7a01458111805160e82014582b3805160ab6014583c980516036a0145814b8051608d20145811780516045a014581158051605ca04408064c11340193004f0064c01f4019307770064c1074019302850064c1b1c019304890064c192c019304d30064c0a4c019303690064c0fa4019303db0064c1cb4019307010064c071c019301b30064c06c4019301ad0064c0d5c019304670064c0a5c019304690064c11ac019300c900a2c187c028b040d00a2c0214028b010300a2c0474028b028900a2c199c028b049b00a2c0a84028b030100a2c1294028b006d00a2c037c028b04ad00a2c03cc028b033900a2c0d6c028b042700a2c0cec028b060500a2c0a04028b036500a2c0d8c028b053700a2c175c028b05dd00a2c0914028b001300a2c09dc028b0739025740326091200c983bb80326038e00c980d88032607b600c980d68032608ce00c9814b8032608d200c980d98032608ba00c9814980326083a00c98142803260e5a00c9838080326074200c982b08032606d200c9832b80326027600c982b580326038a00c982d380326025200c9806480516082a014580e88051603a6014581f58051607c6014580fd8051602a605588064c1224019307770064c0f6c019302930064c0e84019305610064c1cb40193041d0064c0a14019307010064c071c019301b10064c06cc0193045d0064c06b4019304670064c0a5c019306570064c11a40193013b0064c15ac019301c50064c169c019301290064c09ac0193046b0064c0d340193044d0064c013c0193007d0064c0d5c019306c70064c192c019304d30064c0da4019303a30064c09c40193053f0064c0fac019301fb0064c15640193015b0064c1ca4019302730064c0514019304ad0064c12bc019303390064c109c019304b90064c0cec019304850064c02ac019303e10064c1874019300c902f7c183c0541053f8138814fe0e5a053f83bb814fe083a053f8142814fe0912053f8149814fe0e02053f82b5814fe038a053f82d3814fe06ae053f8226814fe009e053f8363814fe0c96053f8269814fe0742053f81b4814fe03aa053f81f1814fe0266053f82d4814fe04e6053f80a2814fe095a053f8257814fe0672053f8213814fe0676053f8242814fe0c3a053f83c080a82028b06c700a2c1224028b03e900a2c0f6c028b04a500a2c05140a7f00e9024d405160912014581ed8051607d20145823c805160942014582548051608e20145825a8051605260145814880516006a01458226805160d8e014583258051609a6014581b480516069601458252805160d960145824d805160bc60145830e8051601ca0145806380516090e014581f081422025301c50094c0a4c025303a10094c0da4025303db0094c04fc025304150094c14bc025301d30094c07ec025303cb0094c0f8c025301250094c15c4025305510094c04a40a7d013f80e2804fe0742013f8105804fe074e013f81f5804fe0bde013f80ad804fe02ba0728809dc06c40277041d009dc1c04027703a1009dc0764027705a7009dc198c02770695009dc166c0277022d009dc08ac02770739009dc091402770145009dc1bec02770415009dc16140277013b009fc04fc0ae906fb81d081bee06d206fb80df81bee075e06fb81f181bee06ee059c80a2c05140df70741037dc16140df705a1037dc10540df701bd01f541a56042e0695810c81a5607d6069580de810520cc703c90331c0eb40a5d) (ReplayFast.packedGroup 3 0x40d00e3c165c038f021100e3c0854038f059900e3c1624038f03d500e3c0fac038f053700e3c17ec038f05d100e3c1844038f050f034b406d6083a01b58244806d60f2201b5829d806d6042201b582cc806d607aa01b580cf806d60a6e01b5821a806d60a2201b5827e8158a000f04890003c0a4c000f02910003c1134000f004f0003c01f4000f00c90003c076c000f00350003c0a14000f06c70003c1a34000f02dd0003c0da4000f03a10003c106c000f07770003c06cc000f03db0003c1584000f06a90003c0564000f056f0003c058c000f01610003c1074000f06150003c0fa4000f04790003c1284000f064b0003c134c000f034b0003c19a4000f06bd0003c088c000f05990003c0a1c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11b829d8046e0422011b81448046e0b32011b81458046e07aa011b80cf8046e07d6011b808d8071e0abe01c7828a8071e0bf601c781348071e06ce01c781d181462036b048900dac0a4c036b03a100dac0da4036b041d00dac1854036b074100dac0f6c036b056100dac058c036b015f00dac0564036b016100dac06d4038f029700e3c11a4038f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11b80d98046e0526011b81b48046e0742011b820d8046e07b6011b82b08046e0d52011b80ac8046e0ade011b80da8046e04ae011b820e8046e089a011b80278046e0f22) (ReplayFast.packedGroup 0 0x46e050a011b83638046e0912011b83468046e05ba))))))
def a1 : List (Nat × Nat) := [(3,0xfd07803901c00c0056027c1200800378140050020), (90,0x5a607802000f207603601840a004d0248104060020), (100,0xf0072038019e0c0056027c1200800378140050020), (141,0x7f83f01e00e407003381800b3056027c120080037814005a028), (148,0x6941fe0f807b83901a20cf06583241800b605802a413e08e), (157,0x1fe0fd07c03d41dc0e4067833417e0ac052827c12008e), (159,0x3fc1ee0e406b834419e0cb06482a414a08e), (162,0xff07e83c01dc0e807203801bc0d106702f815e0ac0558284120088), (204,0xd283fc1ee0e406b82cc15e0ab), (218,0x7f83f01e00ee072038019c0cd06002f81620ac055827c12008e), (237,0xf007003381800ac04001bc0a003e01800b0050020), (817,0x7c03dc18e0b6), (842,0x3fc1fa0fb072033c18e0a2), (893,0xde06b833c18e0a5050027c11c08d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x191839c806460b4e01918122806460306019181f5806460b42019181bc806460e86019182ba80646082a019181ca81612030703a100c1c0da4030701bd00c1c07040307041500c1c0f8c0307037702c2404b60912012d8149804b60e5a012d8209804b60e02012d81d0804b606d2012d81ed804b60d4e012d8334804b60446012d82cc804b6025a0183822e8060e0316018382b58060e03b2018380c1806460b4e0191814b806460c36019181e4806460846019181d68064608d2019182b48064606de019181ba80646082a01918116806460456019182a8806460b0a0191839c806460322019d81ca8103a0317041300c5c1c04031703a100c5c0da4031701c500c5c169c0317013f00c5c1054031701d100c5c074c031703eb00c5c0f8c031701fb00c5c0834031703cb00c5c04940317057100c5c15440317038b02964060e0912018381498060e0742018382098060e0e5a018383538060e0e02018380ec8060e03be018382d38060e0c36018381e48060e0846018380c18062e0316019d82b48067606de05508096c104c025b04890096c0a4c025b03a10096c1cb4025b06a70096c088c025b05990096c19a4025b07010096c0da4025b06a90096c0584025b01590096c057c025b01630096c15bc025b012d00cec15ac033b01c500cec1ca4033b05a700cec0e9c033b052900cec0e0c033b038d00cec15c407c5012d8396804b60ade012d8209804b60912012d8149804b60742012d8353804b60446012d82cc804b60cd2012d8380804b603b2012d80ef804b6025a019d82d3806760c36019d82118067606e6058e8096c104c025b02930096c0e84025b06a70096c088c025b05990096c0664025b04150096c1c04025b03db0096c0764025b01df0096c07b4025b05a70096c1614025b04610096c0f24025b019d0096c0dfc025b03eb0096c1474025b039503c74001e050a000782268001e009e000783bb8001e0d8e000782448001e0526000781d08001e06d2000781ed8001e000e012d8351804b60cfa012d8172804b60892012d80e1804b6025a01eb834680b72025b07770096c1074025b04890096c0f6c025b02930096c0e84025b03690096c1b1c025b06a30096c19f4025b060b0096c0a14025b04490096c06b4025b04670096c0a5c025b04690096c111c025b04030096c112c025b046b0096c0994025b02910096c0d2c025b03e90096c0784025b01e50096c046c025b061f0096c1034025b007f0096c0214025b02890096c199c025b049f0096c0a84025b02f30096c0bdc025b02f50096c123c025b00e10096c18dc025b04c303ad4046e083a011b81ed8046e0526011b81d08046e06d2011b83058046e0892011b80d68046e08ce011b814b8046e08d2011b82238046e0806011b82258046e03ca011b832b8046e0236012d82cd804b60cc6012d82d3804b6044e012d82a6804b603de012d80f5804b60876012d820a804b6025a02d382ce80b4e070203de8113c0e9c044f052b0113c1054044f03c102d74046e083a011b81d08046e06d2011b810b8046e044e011b810c8046e0d2a011b82a68046e082a011b83008046e0b4e011b81d48046e07c6011b81c081672000f044d0003c013c000f06c70003c1224000f064b0003c134c000f02930003c0e84000f02910003c0d2c000f0007008dc0964023703f9008dc1a2c02370689008dc1a0c02370681008dc0b5c023704c3008dc12940237048b008dc12b40237046f008dc0ce402370427008dc0cec0237011b0169c0b4c068b067901a2c19bc068b043701a2c1cc4068b010501a2c03ec068b05bf01a2c1704068b05c701a2c16ec068b034501a4c0d240855011b82448046e0526011b81d08046e06d2011b80038046e04b2011b80e18046e0eee011b820e8046e05ca011b820d8046e0c2a011b81428046e0d4e011b808d80d9e0a760367810880d9e0b32036780e38076a05cb04890172c096405cb06830172c129405cb04ad0172c0ce405cb04270172c0cec05cb03f90172c113405cb06c70172c192c05cb04d30172c0a4405cb02c90172c0d5c05cb00770172c18a405cb00730172c1bac05cb035902354076e091201db83938076e052601db83808076e07f201db81d08076e0d4201db80bc8076e02de01db80bb8076e0ade01db839c8076e0e6e01db82b58076e038a01db82d38076e07a601db81df8076e07d601db820a8076e02ae01db80fb8076e03d205d080e3c0e7c038f03b702924070e0eee01c381328070e03660356808dc122402370293008dc1ddc0237041d008dc0a140237072d008dc1c0402370007008dc096402370683008dc1294023704ad008dc0ce402370427008dc0cec023703f9008dc1b1c0237064b008dc134c023703a1008dc0a4402370727008dc1a9c02370669008dc088c02370599008dc046c0387046900e1c11ac0387035900e1c18a4038702c900e1c1a840387016f00e1c05dc0387056f00e1c1cdc038703cb00e1c14f40ef1011b82448046e07f2011b812c8046e050a011b82268046e0eee011b80648046e0592011b81ab8046e00ee011b803981baa019302970064c1224019302930064c0e840193072d0064c1a9c019302230064c1664019307010064c1a840193016f0064c1ab40193018b02b7401f6083a007d8244801f60526007d81d0801f60e5a007d8353801f60446007d82cc801f60cd2007d8380801f603b2007d80ef801f60406007d82d3801f60c36007d81e4801f60846007d81d6801f607d6007d82fa801f6082a007d82d0801f60772007d80b881ce2000f07770003c1074000f02850003c1134000f004f0003c1b1c000f04890003c0a4c000f03a10003c0da4000f03db0003c1584000f007d0003c0324000f068d0003c0b74000f01b30003c106c000f06a90003c0564000f015f0003c15bc000f01db0003c001c0237011b00e1c0a5c0387046900e1c10340387059700e1c08440387059900e1c1624038703d500e1c0fac038705fb00e1c18440387041500e1c1454038701c300e3c05a407c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16100cec058c033b041500cec15f4033b01d300cec14a4033b03e300cec0e340ae1019182448064607b60191829a80646052e019182348064603560191814980646082601918380806460742019180be8064603b2019182d3806460d2a019182cd80646045a019181158064202fb048900bec0f6c02fb029300bec0e8402fb056100bec1c0402fb045f00bec15ac02fb01c500bec169c02fb051100bec052c02fb056d00bec17ec02fb017d00cec0fac033b01d1020a4052e0742014b81b48052e029a014b80a58067607d6019d80ea80f8a02fb03a100bec0da402fb017d00cec0584033b016300cec17ec033b057d00cec0fac033b03a900cec0754033b057101f1406460e02019181d08064603b2) (ReplayFast.packedGroup 2 0x64607d2019181ed80646093e0191817f80646091e0191832c8064600fe0758809fc1224027f03db009fc0a4c027f03a1009fc1584027f0413009fc1c04027f0369009fc14d4027f01af009fc06ac027f0297009fc195c027f0191009fc198c027f05a7009fc0764027f0511009fc052c027f045f009fc15ac027f056d009fc04fc033b))))
def a2 : List (Nat × Nat) := [(3,0x1e00e4060027c1200800378140050020), (62,0x7f83f41e00ee072038019e0cd06002f815a09f), (100,0x3660ff07e83c01dc0e4070037819e0c005f02bc15a0a1), (141,0x1a507f83f41dc0e4070833c13e08e), (150,0x7f83f41e00ee072038019e0c005f02a413c090), (159,0x7f83f41e00ee072038019e0bf05782b012008e), (165,0x39019e0cb05782a414e0a5), (190,0x1ec0f007703901c00de067833017e0ba05782b012008e), (193,0xfa07383781b80cf065031c14a08d), (197,0x3fc1ee0ee072033c1920b0054829413c08e), (200,0x6cc34a0f806002b813c090040014007c03601800b805a020), (227,0xfc07d83801ba0a1), (237,0x3ec1f20f007703901c00de06e033c17c0af056827c12008e), (370,0x3c01c80c005702b41200800378140050020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3db00bfc0a4c02ff029100bfc0a64082d017d8020805f60912017d8149805f60e5a017d83bb805f60826017d8142805f60e02017d8003805f6089a017d8027805f60742017d8148805f60696017d81ed805f6014e017d8132805f60a6a017d80d7805f60356017d814b805f602fa017f8235805fe03b2017f80ef805fe06b2017f8230805fe02a6017f8345805fe0d02017f8159805fe05de017f816f805fe0986017f8310805fe0916017f8040805fe00fe017f8237805fe080e062280a9c113402a706c700a9c122402a7064b00a9c134c02a7029300a9c0da402a703e900a9c0f6c02a7061f00a9c01fc02a7008500a9c040c02a7011d00a9c1d6402a7048f00a9c126402a704a500a9c129c02a704ad00a9c019402a7033900a9c109c02a7033b00a9c108402a7063100a9c037c02a700f300a9c0d6c02a704cd00a9c181402a703c500a9c0d9402a7036300a9c14dc02a705d700a9c177402a7024500a9c09dc088100a782448029e07b600a781498029e074200a782b08029e082600a783808029e06d200a783548029e0b3200a780ac8029e0ade00a781ea8029e07d600a7829b8029e0bf600a780de8029e038200a780dc8029e082a00a781f18029e0ad600a781db8029e06f207388020c1224008302930020c1cb4008307770020c104c008302850020c1c04008300070020c11340083004f0020c0e84008303690020c0a440083034b0020c0a34008300410053c0964014f03f90053c0b94014f068b0053c1a0c014f06810053c0ac4014f04c30053c1294014f04ad0053c0ce4014f04270053c0cec014f04210053c029c02a706a700a9c19a402a7070900a9c024402a7022300a9c05e402a7016f00a9c15bc02a703cb00a9c0fac02a7053d00a9c168402a701d900a9c077402a701d100a9c075402a7045f00a9c15ac02a7041500a9c0f8c02a703a700a9c0db40af900a782458029e08de00a782038029e07b600a781328029e0a6a00a780d78029e035600a7814b8029e059600a781668029e08d200a782358029e0ca200a783208029e010200a7803f8188a012304130048c1a9c0123022302cc40106091200418149801060e5a004183bb80106082600418142801060e020041800380106089a00418027801060742004181ed801060ac2004180968010604ca0041809f8010608ba004181ab801060082009180c7802460472009180c5802460a8a009182b58024603b2009182d3802460cc6009181d6802460cae0091820a80246052e009180f680246033605848020c1ddc008302850020c1cb4008304890020c0f6c008302930020c0e84008305610020c04b40083013f0020c1174008304130020c1c04008300410048c169c012301d90048c1dfc0123056b0048c061c012301370048c1054012301250048c1514012301a10048c166c012300910053c11a4014f046b0053c05fc014f022f0053404de0742013781b4804de03a2013780e9804de07d6013781f1804de03f6013780a981562014f04890053c0f6c014f03e90053c11e4014f04a10053c12a4014f034d0053c11c4014f04b50053c0a4c014f072d0053c1ddc014f04130053c0a14014f07010053c169c014f01d90053c15ac014f02910053c00d4014f02650053c1134014f06c70053c192c014f04d30053c0da4014f034b0053c09c4014f01250053c1514014f01850053c151c014f061d0053c0394014f00e90053c199c014f03ed0053c121c014f04050053c1424014f00570053c093c014f05eb0053c141c014f00c70053c029c07c1012581d08049606d201258092804de029e013780a8804de07c6013780ea80faa024b03a10092c0da4024b0125009bc0f8c026f01d5009bc0fac026f01fb02ac40496024a0137809b815c202ff046b00bfc11a402ff029300bfc0e8402ff03db00bfc0a4402ff017f02ff402460eee00918142802460826009182cd8024604760091813480246091200918149802460e5a00918380802460b4e009180ec8024608be009181358024605220091801a8024608ba00918132802460d8e009181ed8024607d20091823c802460942009183258024609a6009181d08024606d2009181a580246052e009183498024602fe009182a280246032e009182198024604ee009180c2802460c3a009180728024601d20091819d8024609f200918213802460a620091819c80246095a0091825580246094a00918070802460b9a0091824c8024601220191824781d62030b029300c2c0e84030b029100c2c0d2c030b03e900c2c0f6c030b049f00c2c0a84030b02b500c2c0bc4030b048f00c2c130c0d31017f80c2805fe02fe0191820a8064603a2019181f58064603f6055880c3c0f440ab9017f80c3805fe02fe019180c2806460b52019180e680646039605508020c1ddc008302850020c1cb4008304890020c0f6c008302930020c0e84008305610020c04b40083013f0020c0a34008304130020c1c04008301dd0020c0714008306950020c15ac0083059b0020c08ec0083019d0020c1054008302750020c07b4008305850020c01040323046900c8c08ac0323073900c8c09140323037700c8c0e540ae900418126801060912004181498010605220041801a8010604ca00418226801060eee00418147801060d8e004181a5801060c96004181f480106052a0041814b801060336004182a28010604be004180c88010601ca00418074801060c4e0041827b801060a0a00418044801060ae6004182f28010600ca004180208172a033b077700cec08ec033b048900cec0a4c033b03a100cec1a54033b072d00cec104c033b028500cec1c04033b01dd00cec0994033b06c700cec192c033b04d300cec0da4033b03e900cec0f6c033b01bd00cec06fc033b03eb00cec0f8c033b028100cec07fc033b05a100cec17e4033b037900cec1514033b073900cec097c033b022d00cec11a4033b019100cec1874033b00e900cec0cec033b062700cec109c033b007f00cec0ce4033b075900cec12b4033b048f00cec12940931) (ReplayFast.packedGroup 3 0x1b98353806e60a7601b98142806e60b3201b980be806e608ba01b981ed806e60ac201b98380806e6000e01b98226806e6009e01b98148806e608c201b982b5806e603b201b982d3806e6032201b980cb806e608ce01b9814b806e608d601b980ce806e606b201b980a980d5a033b019b00cec0ad4033b0077015b4066e00f6019b803a80bca032f022100cbc087c032f041500cbc06f407d501918149806460742019180c9806460322019780de8065e075e019780ae8065e07d6019782c68065e02fe0197810f81c5a0323019300c8c10540323021d00c8c0fac032301f900c8c0f340323055100c8c0fcc0aa5015d80c980576074a015d81d7805760a96015d80ae8154a02ff029700bfc0a5402ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29300dcc0e840373056100dcc01040373072d00dcc1ddc0373041300dcc0a140373070100dcc1a9c0373059900dcc14ec037301b900e1c0714038701df00e1c07f4038705a700e1c117c038703d300e1c0efc038703eb00e1c10540387055900e1c07a40387015b02be406e6008201b98244806e6052601b981d0806e60eee01b98209806e60e5a) (ReplayFast.packedGroup 0 0x373048900dcc0f6c0373))))
def a3 : List (Nat × Nat) := [(32,0x7e83c01c80e006783001200800378140050020), (72,0xff07e83d81dc0e406782f814408e), (83,0xff07e03d81e00ee072038019e0be05782b012008e), (146,0x7b03b81c80d7067832c1920c605b82a414a08e), (155,0x1ec0ee072036c19e0cb06483181520a5), (169,0x7e03c01c80cd06503101800ba05b02b013c09004001bc0c805001f00c005a020), (174,0xf907b03d01ae0c705f02dc1520a5), (190,0x1ec0f0072038019e0c005782b01200800378140050020), (191,0x1b30d283f01ea0e4), (194,0xd2830016c0ae04f024010005001f00b805a020), (195,0x1e00ed07203301960ac), (200,0x34a0ff07e03ec1f20f6072033c18e0be05b82c015209e), (203,0x3fc1f60e4067831c1760a2), (205,0xba057010407e01f), (206,0x1740b6057027808203f), (220,0x1ec0f0072038019e0c005f02b01200800378140050020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d50097c15e4025f04150097c0f8c025f02450097c04cc025f05770097c0e6c025f039502ce4049e0912012781498049e0742012781fe8049e0826012780ee8049e038a0127834a8049e08c2012782b58049e0b36012781018049e045a012782208049e02e2012780c18049e0b4203ea8020c1224008303db0020c0a4c008303a10020c15840083072d0020c104c008303fd0020c1c04008303690020c1a9c008300910020c16640083053b0020c0104024f05130093c05f4024f045d0093c049c025f05a70097c0764025f03d30097c0efc025f056b0097c0fac025f05390097c147c025f06010097c1054025f03f70097c1454025f01f70097c1564025f037b0097c07a4025f02530097c15e4025f05a90097c068c025f040f0097c04bc0a81012782448049e0526012782098049e0742012781fe8049e0e02012781b48049e03ba012780e28049e032e012782b58049e037e0127820a8049e043a012781db8049e0786012781f58049e0382012781f18049e024e01cd82d28073602e6073880dfc0e84037f036900dfc0e8c037f01bf00e6c1454039b03e300e6c0f54039b03cf00e6c049c039b05a500e6c15e4039b03970291405f60912017d8149805f60742017d81fe805f60826017d82cc805f60122017d81ed805f60ac2017d8380805f60e12017d80bc805f602de017d80bb805f602ea017d82b7805f602fa01cd80db807360b4e01cd80ec8073607a601cd81df8073608be01cd82b5807360a4201cd81f5807360a3e01cd820a8073603ee01cd81c08073603d201cd82a4807360b5201cd82be807360712043a80dbc094c036f037500dbc0f340a85017d8244805f60526017d8209805f60742017d81fe805f60e02017d81b4805f602ae017d80aa805f607d6017d81f1805f6043e017d810e805f607a6017d82fb805f60b4e017d82d2805f6036e017d8291805f60ad6017d81cc81ce2008304890020c0a4c008303a10020c0ff40083072d0020c0244008304130020c1a9c0083053b0020c1664008303db0020c1584008307010020c0da4008306150020c071c008301db0020c010402fb017d00e6c169c039b01d900e6c0f4c039b03bf00e6c15ac039b03eb00e6c1804039b01f700e6c1564039b025302a0405f60912017d8149805f60742017d81b4805f60826017d830a805f6038e017d81fe805f60e02017d80e2805f60c22017d80cb805f60ad6017d820a805f60a2a017d80df805f6079e017d81f1805f6024e07388020c1224008302930020c0e84008303fd0020c104c0083072d0020c1a9c0083053b0020c0da4008306150020c071c008301db0020c1174008307010020c010402fb05a700bec076402fb03d300bec0efc02fb051f00bec105402fb038100bec04d40aa90041824480106052600418396801060826004181d08010607fa004183808010606d2004180ee80106038a004180cb8010608c2004182b5801060082017d820a805f60786017d82fa805f607c6017d8093805f60882017d80b981692008302930020c0e84008303690020c0f6c008303a30020c06fc008303af0020c1454008303e30020c16ac008303d50020c0f3c008301270020c164c0af100258396800960eee0025820980096000e0025822680096009e00258244800960526002581d0800960522002581a5800960082002580be800960372002583538009604ca002580c78009602a6002580128073604b201cd81fc807360d1601cd834080736056201cd816d80736059601cd8261807360c5a01cd824580736010201cd803f8073608de01cd82038188a02a7044d00a9c013c02a7048900a9c0a4c02a703a100a9c0a4402a7034b00a9c0d5c02a701cb00a9c187c02a7018500a9c123c02a7007f00a9c130c0eb9002580be800960eee00258244800960526002581d080096082600258396800960082002580dc800960d4e002580c78009604ca0025814380096050a0025838080096000e0025822680096009e00258148800960696002583258009607d2002581ed800960a6a002580d580096052e002582348009608d60025820680096069a002581ac80096040a002581038009607d60025820a8009604ea002580e8800960b4e0025813380096038a00258230800960ad6002580a9800960d1600258175800960566002581778009605be002582bf8009605c600258261800960c420025827780096013a0025805f80096004a04de80dcc08440a75017d8020805f6000e017d8142805f6089a017d8027805f60eee017d8244805f60526017d81d0805f60522017d81a5805f602fa01b9812c806e607f201b98172806e60d1601b98340806e605ae01b98158806e605b601b98261806e6091601b98237806e6080e01b980dc8073604ca01cd80d7807360c5a01cd816580736010201cd803f8188a0373048900dcc09640373068300dcc1294037304ad00dcc0ce40373029300dcc0e840373029100dcc0d2c0373068b00dcc130c0373068900dcc0fe40373072d00dcc1ddc0373041300dcc1c040373044d00dcc013c0373070900dcc16640373016f00dcc15bc037301b900e6c169c039b03d300e6c0efc039b03eb00e6c12e4039b015700e6c19dc039b02cb00e6c031c039b00790310406e6091201b98340806e6052601b981d0806e6052201b981a5806e60d1601b98261806e6091601b98237806e6080e01b98344806e60c9601b981f4806e6038a01b981e6806e606ea01b9837f806e60dce01b9828b806e60afe01b98061806e604e201b9833b813ba02fb004100bec001c02fb044d00bec013c02fb077700bec122402fb017d00dcc06e4039b026500e6c0d5c039b01cb00e6c123c039b075900e6c01fc039b05e300e6c187c039b006d00e6c0194039b01a9018a4072e0d8e01cb82448072e0c9601cb82698072e052601cb81b48072e07d201cb81ed8072e093201cb824f8072e094a01cb830e8072e095a01cb819d8072e084e033880e1c1b1c0387048900e1c0a440387007f00e1c03ec038705e300e1c010c01e5) (ReplayFast.packedGroup 3 0x46700bec0a5c02fb065700bec0a3402fb03e900bec11e402fb04a100bec12a402fb046b00bec0d3402fb047100bec12d402fb04cb00bec11a402fb026f00bec1b1c02fb064b00bec134c02fb029300bec0e8402fb036900bec0a4402fb034b00bec08bc02fb022b00bec04bc02fb03eb00bec09f402fb013300bec09d402fb03a300bec0f0402fb01d300bec0f8c02fb053300bec15e402fb024500bec15dc02fb038500bec093c02fb039b00bec14a402fb059d00bec0dac02fb072900bec09fc02fb00f300bec0d8402fb04d100bec133c02fb050900bec101402fb050700bec121c02fb065100bec042c0c25013381fb804ce0a3e013381bd815e2025f03a10097c0da4025f03d70097c0744025f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17d81fe805f60e02017d8093805f60b4e017d80ec805f602fa018382cd8060e042e018381128060e04520183810c804ca02fb01d900bec15ac02fb048900bec0f6c02fb) (ReplayFast.packedGroup 0 0x17d8244805f607b6017d8233805f6052e017d8234805f60526017d8209805f60742))))
def a4 : List (Nat × Nat) := [(18,0x3c01c80e006783001200800378140050020), (32,0x1fe0f607803901c00cf06002f8150090), (147,0x7f83f41ec0f507803901c00d1067831c15a090), (151,0xec075837819e0cc06582f01600ad052827c12008e), (153,0x7603a81b40cc06582f01600ad), (169,0xfc078030016c0ae04f024010006f02800f8050020), (190,0x1780b803fc1fa0f607803901c00cf05d02d81600ae056827c12008e04001bc0c8030), (219,0x6382d81500a7), (220,0x4041fe0fc07b83c01c00c0), (225,0x2220f006002000d005001f00c005a020), (229,0x5f907802b80de02d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65100b9c034402e705ed00b9c09cc02e7009f00b9c120c02e7020b00b9c14f402e704cd00b9c15f402e7035f00b9c09040be1012380938048e0912012381ed8048e0526012381d08048e0e5a012383bb8048e0826012381fe8048e0e02012381378048e004a0123812a8048e0ac2012383638048e089a012380268048e0522012380198048e0696012383538048e0462012381088048e0372012380648048e025e0123822e8048e0306012382478048e0986012382638048e0ed20123803f8048e02e20123830d8048e0b4e012380ec8048e0ad601238091805ce07d601738105805ce082a017381e0805ce076a017380ce805ce034a017382ca805ce083e017380b98069e08ca01a783038069e086601a7814c811aa033b044d00cec06740ec9012382448048e0526012383968048e0eee012382098048e0742012381fe8048e0e02012382d38048e03b20123822f8048e0d4e012381088048e0462012381ed8048e04aa012382b08048e0d8e012382268048e009a012381b48048e078a012381008048e07ae012380e88048e03aa0123829e8048e0a5e012381f18048e074e012382be8048e024601a782078069e097a01a780d38070600b201c182bc807060bd601c18286807060b2a019a80b8c122402e3029300b8c104c02e303a100b8c0ff402e3070100b8c083402e3020f00b8c05f402e303eb00b8c105402e305a700b8c080402e305a100b8c071402e3017100e0c11840383056b00e0c07b40881012f8244804be0526012f81d0804be0826012f8353804be0422012f8118804be07b6012f82b0804be07fa012f8380804be0e12012f80bc804be02de012f82b7804be04a6012f81e5804be07d6012f829e804be0b42012f80ec804be02fa012f82b5804be0a86012f8297804be06da012f81d381ca2019304890064c0a4c019303a10064c104c0193072d0064c1a9c019301b90064c0844019303db0064c1584019303fd0064c1c04019303690064c18540193007d0064c15ac019301c50064c169c019300c90097c1174025f017d0097c04bc038303eb00e0c0f1c0383020b00e0c1054038303c100e0c074c0383055500e0c0f8c0383038700e0c0dac038305290394404be078a012f8100804be03a2012f80ea804be025e01c1829780706034a01c180d380706076201c181ef8155202fb020d00bec083c02fb03eb00bec0744082900c9824480326052600c981d080326082600c98396803260d4e00c980dc80326042200c981ed803260ac200c981fe803260e0200c98384803260192017d80b7805f602ee017d8234805f60ade017d839b805f60796017d829e81de2024f06c70093c1134024f04890093c0a4c024f072d0093c1ddc024f04130093c0e84024f03fd0093c1c04024f026f0093c0094024f004d0093c0a44024f00330093c0954024f034b0093c0f6c024f03e90093c1274024f04950093c1314024f048d0093c11e4024f04a10093c12a4024f064b0093c134c024f00410093c0994024f017d0093c049c0383018300e0c123c038304c300e0c131c0383076900e0c122c0383063b00e0c1b340383002f00e0c01fc0383046f00e0c11c4038305eb00e0c19ec038304b500e0c01640383062900e0c10ac0383033b00e0c121c038306a5034e4049e02fa012783bb8049e0912012781498049e0e5a012782098049e0742012781fe8049e0e02012781378049e004a0127812a8049e0082012781328049e0d8e012782268049e009a012781f48049e07b60127829a8049e035e012780d58049e052e012783b28049e08d6012780638049e00fe012780418049e02060127808e8049e069a012783b48049e091e012783158049e0932012782528049e094e012782568049e0672012782138049e0676012782428049e084201278093807060c6201c1803480706037e01c182d38070603b201c1825780706016601c1806e807060b6e01c182e080706069e01c1834281caa037f04ad00dfc0ce4037f042700dfc0cec037f01ab00dfc06bc037f048900dfc0f6c037f029300dfc0e84037f025500dfc1584037f029100dfc00cc037f041300dfc0ff4037f070100dfc09bc037f06c700dfc192c037f04d300dfc0774037f01c500dfc06dc037f046100dfc15ac037f047d00dfc034c037f00f300dfc0a0c037f036100dfc1344037f016700dfc1684037f056d00dfc0874037f017700dfc1d8c037f073900dfc0e640a45012782138049e0676012782108049e090a012782448049e08d6012781a68049e08d2012781ed8049e0526012781d08049e04aa012782b08049e0522012780198049e0eee012782098049e07fa012783808049e04de012783638049e0c96012782698049e051a0127832b8049e024e01bf8328806fe0b4e01bf8068806fe03b201bf8079806fe08be01bf82b5806fe06c201bf8268806fe078a01bf80e8806fe0a7a01bf8266806fe097201bf81af806fe07c201bf82f8806fe04e601bf8120815f202fb077700bec122402fb029300bec1cb402fb041300bec0e8402fb03fd00bec1c0402fb026f00bec009402fb025500bec010402fb026500bec0f6c02fb056100bec1b1c02fb044d00bec013402fb029100bec00cc02fb034b00bec0fa402fb01b300bec06c402fb01ad00bec117402fb076500bec044402fb00c700bec01fc02fb008300bec040c02fb011d00bec05f4037f018300dfc123c037f04c300dfc122c037f046f00dfc11cc037f06ab00dfc102c037f049b00dfc0bf4037f030100dfc0bc4037f02f300dfc1294037f005300dfc01a4037f01a300dfc11f4037f01df00dfc0bdc037f00b300dfc0374037f05b700dfc1704037f034f00dfc1a140da901a382448068e052601a381488068e006601a383638068e069601a383258068e01a601a380048068e01e601a382dc8068e0be201a381b08068e067e01a381af8068e067a03f480c1c1b1c0307048900c1c192c030704d300c1c0fa4030703db00c1c12640307049f00c1c12940307062900c1c12b40307033b00c1c109c0671) (ReplayFast.packedGroup 4 0xb9c122402e7029300b9c0e8402e7029100b9c0d2c02e7003300b9c060c02e7048f00b9c130c02e7048b00b9c11bc02e7077700b9c063c02e7023700b9c099402e706c700b9c113402e7004d00b9c1cb402e7041300b9c0ff402e7070100b9c09bc02e703e900b9c0f6c02e701ad00b9c1e4402e7076500b9c0a5c02e7011100b9c01fc02e7008300b9c040c02e7046900b9c1aac02e7040b00b9c126c02e702fd00b9c0bc402e704a500b9c014c02e704ad00b9c068c02e7033900b9c11f402e701c500b9c077c02e705a700b9c117c02e7017300d2c1034034b020500d2c081c034b03eb00d2c07440829019d8093806760eee019d809180676031e019d8132806760d8e019d8226806760912019d8149806760e5a019d8209806760742019d81fe806760e02019d813780676004a019d80268067604aa019d81f48067607b6019d80d9806760a6a019d80d580676052e019d83b28067608d2019d80888067600fe019d8041806760206019d83b480676091e019d8315806760932019d825280676095a019d80df806760672019d82d380676084e019d80ec80676090a019d822f806760ad6019d80b980676081a019d810280676040e019d81f58067603a2041480b9c109c02e7033b00b9c108402e7048900b9c11ac02e7034d00b9c11a402e7028700b9c0a4c02e7029100b9c00cc02e7025500b9c1b1c02e7064b00b9c134c02e7028d00b9c195c02e7))
def a5 : List (Nat × Nat) := [(100,0x3fc1ee0f0072038019e0c005f02a013e090), (145,0x1e00e4070033c1800be04802000de020), (147,0x1ec0f0072038019e0c004802000de020), (151,0x3fc1ee0f0072038019e0be05782a012008e), (184,0x7f83f41f40f707803901c00cf05b82b412008e), (185,0x1ee0f0072038019e0c005f82b813e08003780a4040011), (190,0x3fc1ee0e4067832c16e0a2), (193,0xbf20f007202b80de064), (206,0x1e00e4070033c1800af04802000de020), (209,0x2e012808803c010006f0280124070030014808002200f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f82eb8023e0ab2008f805b8023e011e01cd805780736002601cd80078073604ce01cd83958073608e601cd823a80736080201cd81f880736014201cd8001817120103007f0040c0204039b029300e6c0e84039b029100e6c0d2c039b04c300e6c131c039b048b00e6c11bc039b047300e6c101c039b0623020440706089a01c182f1807060c3e01c1831e80bba037f03a100dfc0ff4037f041300dfc085c037f069500dfc0fac037f05a700dfc0534037f05fb00dfc14440ad901a781328069e091201a781498069e0e5a01a783bb8069e082601a781d08069e07fa01a783808069e004a01a780f28069e03c201a781378069e04da01a782268069e0d8e01a781488069e069601a781288069e000e01a780d98069e036201a780d68069e006601a780268069e030601a783b28069e091e01a7803f8069e010601a782618069e091601a7831d8069e08de01a782398069e0d5601a782058069e05e201a7817b8069e0ece02f48008c0094002304890008c0a4c0023072d0008c1ddc002304130008c0e84002303fd0008c1c040023026f0008c1134002302910008c0d2c002303db0008c1c3c002306a70008c1664002304470008c11a40023001100d3c00cc034f00db00d3c060c034f048f00d3c131c034f01a500c44036e0d8e00db83bb8036e091200db81498036e074200db82098036e0e5a00db83538036e047e00db81fe8036e0e0200db80f28036e04aa00db83748036e07b600db82b08036e089a00db80268036e088e00db82348036e052e00db80f98036e03ea00db83878036e0cbe00db80f08036e04f600db81378036e07d200db83848036e02de00db82b78036e04a600db80c08036e08ce00db810f8036e07d600db813e8036e01b601a780c48069e091e01a783158069e093201a782f58069e094a01a780418069e020601a782578069e08fa01a782f88069e01e601a780048069e01ba02ae80c4c1b1c0313044d00c4c01340313025500c4c1ddc0313048900c4c0a4c031303a100c4c0a440313034b00c4c130c0313076900c4c01fc0313067500c4c114c0bd500db83638036e009a00db82448036e07d200db81ed8036e01b601898247806260932018982528062608620189825780626007e047c806dc1b1c01b7004d006dc122401b70293006dc0e8401b70291006dc0d2c01b704c7006dc1da401b70079006dc03ec01b70405006dc0c3401b70307006dc036c01e50181812a806060eee01818244806060526018181d08060607fa018183968060607b6018182b0806060e12018180b7806060ade0181837e8060604a60181836380606089a0181802680606052e01818209806060d4e018183808060604de018181b48060607d2018181ee806060312018180c08069e0a9e01a782078069e049e01a780028069e091e01a7824c8069e094a01a782538069e095a01a782578069e08fa01a7819c8069e084e01a7801f8069e067601a782188069e084201a7830c8069e0c6201a780818069e01ba00f2801fc1b1c007f02c7001fc1c1c007f00dd0079400160d8e00058026800160912000581498001607420005814880016069600058261800160ed2000582458001608560005801f8001608e60005802c80016000a05f08008c1224002307770008c0f6c002300250008c0a4c002303a10008c104c0023072d0008c1a9c002304470008c11a4002303fd0008c1c04002301f10008c07d40023023f0008c1c3c0023065f0008c0794002301e10008c09ec0023026f0008c1134002302910008c013c002300890008c051c0023001100d3c0674034f03dd00d3c054c034f01a500d3c0ad4034f0077015b4069607d201a581ed80696086201a5803d8126a033b044d00cec013c033b077700cec1224033b006b00cec05cc033b035700cec178c033b01cb00cec01fc033b048f03ac405ce03360173815a805ce00e602b88008c1224002302930008c1cb4002307770008c104c002303a10008c0ff4002307010008c09bc0023044d0008c013c002300890008c0a5c002307090008c05640023001100b9c067c0add0089814a80226089a00898363802260912008981ed8022607d20089824e802260526008981d0802260522008981a580226092e0089816a80226085a008983748022605a20089816d8022605620089816c8022609860089806e8022608620089833280226020600f28008c1224002307770008c0a4c002303a10008c0ff40023072d0008c1c240023028b0008c104c002306a70008c1c040023026f0008c1134002306c70008c0f6c002303e90008c1274002302910008c051c002301590008c16440023056f0008c095c002303d50008c157c0023037f0008c0de4002305490008c00440113006b0044c178c0113007f0044c02140113008900b9c040c02e7017300cec123c033b049100cec1264033b04a500cec12bc033b047d00cec0384033b05d700cec03cc033b001300cec033c055901738149805ce074201738148805ce069601738261805ce098e017383ac805ce097e01738170805ce005205ca8035c18f400d70459018a400460d8e00118244800460526001181d0800460522001181a580046024e0011826180046098e001180918004609160011825f8004600ea001180238004608e60011817080046061e00118035800460022017380708175a024f06c70093c1224024f03db0093c0fa4024f049d0093c123c024f04910093c1264024f04a50093c10c4024f04af0093c11f4024f02c50093c0384024f07070093c033c01e5012381498048e0742012381488048e0696012383ac8048e098e0123803a80b82004b04890012c0a4c004b072d0012c1ddc004b04130012c0e84004b03fd0012c1c04004b026f0012c1134004b06c70012c0a44004b034b0012c0094024700330091c0134024701270091c048c02e7026500b9c063c02e7019d00b9c060c02e7048f00b9c130c02e7048b00b9c11cc02e7017300d2c1da4034b007f00d2c17ac034b067b00d2c014c034b00e500d2c03a40809) (ReplayFast.packedGroup 3 0x8b81ed8022e004a008b80088022e0a6a008b814b8022e08d2008b82238022e0b36008b81458022e0522008b82358022e06b2008b81a68022e0356008b80d78022e034e008b81328022e0e5a008b83808022e03ca008b80f08022e04de008b82268022e0d8e008b81a58022e07d2008b824e8022e092a008b82628022e091a008b83258022e09a6008b81b48022e028e008b80df8022e0382008b80458023e010a008f80818023e023a008f80408023e091e008f82488023e0932008f82528023e094e008f82568023e095e008f823e8023e00ca008f819c8023e01c2008f82138023e01e6008f819d8023e04fe008f81ad8023e0842008f83028023e099a008f83188023e06ca008f80a68023e0bba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7010045c09bc011703db0045c0fa40117049d0045c0a440117034b0045c192c011705350045c06bc011701ab0045c0a5c0117046b0045c0d640117008b0047c125c011f05610047c0b2c011f02cd0047c130c011f00810047c0964011f06210047c1904011f057f0047c041c0bd1008b83bb8022e0912008b81498022e0742008b81fe8022e0826) (ReplayFast.packedGroup 1 0x117044d0045c013c011700110045c069c011702650045c1224011702930045c1cb4011707770045c104c011703a10045c0ff40117))))
def a6 : List (Nat × Nat) := [(2,0x17401e009e04801a00a0041014809804001c), (8,0x1ec0f0072033c1800be04802000de020), (18,0xf0072038019e0c004802000de020), (31,0xfc07803b81c80be057827811c080034014009a04902080c004001e), (53,0x8083fc1f80ba056018008203d), (64,0xba01a50a082d813c09002800f8060020), (68,0x3660fc07c03c01980c806002a013c08002800c0050020), (69,0x3d81e00e4067830015e09004001bc050020), (109,0x7d83c01c80e1067830017c0af0480200052020), (145,0x2e806942200ba056027812005002080fc060020), (147,0x17443660f807803b81c80cc06402f815e0ac04f023810005002080fc060020), (185,0xba057027808203f), (192,0xd983f01e00e406c033c1980c806002f816e0af05002781200800340180052020), (196,0x2e804041e00e1060027812008002800f8052020), (206,0x4041f80f006002e815c0ac04f024010006f0300140050020), (210,0x3661a5057010407e01f), (211,0x1e00e4067830017e09f04802000de020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2870004c1224001302930004c1cb4001307770004c104c001303a10004c0ff4001307010004c0094001301e50004c07840013026f0004c1134001306c70004c0a440013034b0004c0f6c001303e90004c1274001304950004c13140013048d0004c192c001304d30004c0da4001306a30004c023c001302550004c00cc0013004d0004c1584001300050004c09940013018f0004c08e4001305350004c06ac001302970004c1d940013046b0004c0444001300830004c040c001300810004c0d340013048f0004c18ac001304990004c12940013047b0004c129c001304ad0004c12bc0013047d0004c0ce4001300d30004c109c001300f30004c0cec001302830004c0d84001300dd0004c1084001304d10004c18d4001303c50004c059c001305a10004c0754001306030004c1334001301d10004c02a40013035f0004c12e4001305f10004c0024007f0473001fc11d4007f029b001fc0fc4007f046d001fc00b4007f024f001fc019c007f00b1001fc003409b9000582448001607b6000581498001607420005812a800160ac20005836380016089a00058026800160eee00058351800160e5a000582098001607fa000583808001603ca000580f08001604f6000581378001607d20005832f800160d4e000583848001601b60005822380016047e000580fa8001603e6000580b78001602ea00058234800160dd2000582b780016052e000580c08001604a6000580db8001608ce000582d3800160b2a000581f680016049e00058002800fe091e003f8315800fe0932003f8252800fe095a003f8257800fe08fa003f819c800fe007e019982138066608620199819d806660bd601998210806660206019983188066601ba00f28047c1224011f07770047c0094011f06a30047c0044011f02930047c1cb4011f04130047c0e84011f03fd0047c1c04011f01e50047c0784011f026f0047c1134011f06c70047c192c011f04d30047c0fa4011f03db0047c0a44011f004f0047c023c0333026500ccc063c0333053500ccc06ac0333029700ccc11a40333046b00ccc0d640333016100ccc123c0333068b00ccc1264033304a500ccc129c033304ad00ccc12bc0333047d00ccc01940333033900ccc0384033305e300ccc109c0333010300ccc0cec033300f300ccc10840333035b00ccc033c033304cd00ccc08140c5d01618226805860526016181d0805860522016181a580586098601618040805860bc60161836580586095a0161819c80586084e0161819d80586084201618093805860ca20161831e8058607f2062c8093c17ac024f044d0093c1904024f005701814023e089a008f80278023e0912008f83bb8023e004a008f83518023e0022008f81498023e0e5a008f82098023e0742008f81fe8023e0e02008f80f28023e03c2008f813d8023e04de008f83638023e07b6008f81f48023e093a008f81b48023e0522008f832f8023e0d4e008f83848023e088e008f811f8023e08d2008f814b8023e0112008f80a38023e02c2008f80ac8023e0ade008f812b8023e0332008f80238023e011e012783318049e08ce012780b48049e07c6012782b88049e0a5a012781258049e00de012782478049e09220127824c8049e0c3e012782528049e0206012782568049e095e0127823e8049e0672012780708049e084e012780798049e0676012780678049e0c5e04208037c113400df02930037c0e8400df02910037c0d2c00df04c30037c020400df042b0037c178c00df061f0037c01bc05dd008f82268023e009e008f83bb8023e0d8e008f82448023e0c96008f82698023e07b6008f81f48023e093a008f81498023e0742008f81b48023e041a008f81ee8023e07d6008f80358023e0502008f82f18023e00fe008f80818023e0116008f82478023e0922008f824c8023e094a008f82568023e095e008f819c8023e01c2008f82138023e01e6008f819d8023e06b606048045c1b1c011704890045c0a4c011703a10045c0a440117034b0045c130c011704c70045c1d640117048b0045c1a04011702e30045c11bc01170407031b4011e009e004783638011e0912004781498011e0742004781488011e0696004780938011e0986004782638011e0916004782188011e00f20047803a8011e08e6004783418011e0dae004783ac8011e00da0047806f8011e008e008b82eb8022e0026008b81878022e07ba03068008c0094002304890008c0a4c0023072d0008c1ddc002304130008c0e84002303fd0008c1c040023026f0008c1134002306c70008c0f6c002303e90008c11e4002304a10008c12a4002302910008c0d2c002300110045c0994011701a70045c022c011f00330047c0134011f008f00dfc060c037f048f00dfc130c037f076900dfc0624037f063b00dfc01fc037f059b00dfc11c4037f067500dfc19ec037f05eb00dfc0684037f04b500dfc0394037f00e900dfc016c037f054500dfc132c037f063903304023e0d8e008f82268023e0116008f80268023e0912008f81498023e0522008f80198023e0022008f80d38023e04ca008f83968023e0eee008f82098023e0742008f81fe8023e0e02008f80128023e03ca008f80f08023e04de008f83258023e09a6008f81f48023e07b6008f829a8023e035e008f80d58023e052e008f83b28023e08d2008f80818023e0102008f82238023e091e008f82cd8023e0932008f82528023e095a008f82578023e08fa008f819c8023e01a6008f82138023e01e6008f819d8023e06c2008f806e8023e0842008f82688023e042e06308045c0044011701a70045c0994011704890045c0a4c0117072d0045c1ddc011704130045c0e84011703fd0045c1c040117026f0045c1134011706c70045c0a440117034b0045c192c011703e90045c013c0117008b0047c0d5c011f00350047c072c011f048f0047c130c011f07590047c01fc011f01c30047c178c011f04510047c1974011f035b0047c0194011f07190047c0394011f06670047c13dc011f046b0047c15cc0529) (ReplayFast.packedGroup 3 0x8f81498023e0742008f81fe8023e06d2008f81ed8023e034e0448801fc1134007f0009001fc1b4c007f0011001fc1224007f0293001fc1cb4007f0777001fc104c007f03a1001fc0ff4007f0701001fc09bc007f06c7001fc0a44007f034b001fc001c007f003f0047c0994011f018f0047c0d5c011f01cb0047c0614011f048f0047c0394011f00e90047c130c011f00810047c11440809003f8004800fe0912003f8149800fe0e5a003f83bb800fe0826003f81d0800fe07fa003f8380800fe04de003f8172800fe000e003f8012800fe04f6003f8226800fe07b6003f832f800fe0d4e003f8223800fe033a003f8234800fe07ba003f80a9800fe034a003f815a800fe00ee02b68004c00440013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f80198023e0306008f82478023e011e00a983b4802a600fe00a980548036e0d4e00db81328036e031e00db833d8036e0bd600db80728036e01d200db802981012015304890054c0a4c015303a10054c0a440153034b0054c131c0153044d0054c1ddc015303db0054c111c015301890054c069408d1008f80128023e0e5a008f83bb8023e0912) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x98149800260e5a000983bb800260826000981d08002607fa000983808002604de00098226800260d8e0009814880026004a00098008800260012003f8369800fe007e) (ReplayFast.packedGroup 0 0x260912))))))
def a7 : List (Nat × Nat) := [(2,0x3c01c80e1067830017c0af0480200052020), (4,0x78039019e0c004802000de020), (35,0x1b307e03e01e00ee07203301900be05782b013c09004702000a004101f80a8050020), (55,0xba01a507e030016c0ac04f024010005001f00c0040018), (69,0x17402200f006402b013c09002800c0050020), (147,0xb4c14006002e816c08003c80f8060020), (176,0x174034a0f506002e816c09e04802000ea05001f00c0050020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb82268002e07d2000b832b8002e02a6000b8005800ae0932002b8252800ae08f6002b8256800ae08fa002b819c800ae084e002b819d800ae090a002b8210800ae0c5e002b802b800ae0146002b82f5800ae0222002b8063800ae07f6002b82df800ae07c2002b81a881caa001704890005c0a4c0017072d0005c1ddc001704130005c0e84001703fd0005c1c040017026f0005c0024001701e70005c0da40017060d0005c078c0017008f0005c1ad4001702650005c06bc001701ab0005c0f6c001705350005c0a5c0017046b0005c195c001701530005c0a44001703590005c0d340017044d0005c1b1c001703e90005c11e4001704a10005c192c001704d30005c0d2c0017048f0005c131c001700110005c031c001701030005c03cc001702830005c0d840017000b0015c0c6c005704b10015c12cc005703390015c0384005704270015c11dc0057033b0015c1344005702170015c059c005705a10015c0744005704b90015c02ac005700bb02e04002e0d8e000b80818002e01e6000b81b08002e0506000b80418002e018e000b80888002e0912000b81498002e0742000b81488002e0696000b82478002e0986000b82458002e08de000b81ed8002e07d2000b823c8002e0942000b82548002e08e2000b83bb8002e07fa000b83258002e09a6000b81b48002e0312000b80708002e08ee000b81fc8002e0926000b80cc8002e00b6000b80ce8002e09a2000b81e28002e042e000b80b38002e0b42000b80ea8002e03a2000b82668002e08da000b81af8002e06ba000b82f88002e07f6000b8005800ae090a002b8189800ae097a002b8215800ae096e002b8015802c6070a00b18033802c6016201a7800681372033b04b500cec0cec033b048700cec1a940e390199819a806660c5e0199838e8066608420199819d81a920313032300c4c12ac0313032500c4c028c0313033900c4c16fc031303e100c4c02fc0e55001181498004607420011814880046069600118247800460986001183b28004600220189824980626028e047680a9c1b1c02a7048900a9c0fa402a703db00a9c009402a7015300c4c1264031304a500c4c12b40313047d00c4c0ce4031300cf00c4c109c0313062f00c4c10840675015382448054e0522015381498054e0d8e015383748054e028e015381ed8054e07d20153823c8054e0942015382548054e069a015382388054e0742015381a58054e091e0153823b8054e0986015382638054e0022015380638054e02a60189818d8062609620189818e80626067201898087806260b7e018981f080626017e072a80a9c033c02a7033500a9c18bc02a7071d00a9c108402a7033b03524023e0912008f81498023e0e5a008f83bb8023e0826008f81d08023e07fa008f83808023e0012008f80f18023e06d2008f83068023e03ce008f81378023e04da008f82268023e0d8e008f81ed8023e07d2008f823c8023e0942008f82548023e0c96008f82698023e0522008f81a58023e04a2008f83048023e0e5e008f81328023e0366008f80d68023e0da6008f82338023e052e008f82348023e08d6008f81a68023e06b2008f82388023e0306008f825a8023e091e008f82658023e0986008f80478054e08ee015381fc8054e0926015383b28054e0222015380638054e0206015380a980626081a018981448062602ea018980698062601e6018981b080626030201898074806260c5201898281806260676018982f480626084e0189806e80626067204aa80c0c0bdc030300dd0180405d60d8e01758244805d607b6017581f4805d608f201758250805d60c9601758269805d609620175817a805d6067201758314805d60676042680a9c122402a7029100a9c11ac02a7035900a9c060c02a7047700a9c0fe402a7049300a9c0a4c02a703a100a9c0d2c02a7048f00a9c130c02a703db00a9c0fa402a7047900a9c128402a704a900a9c0d3402a7047100a9c12d402a704cb00a9c1b4c02a706c700a9c0a3402a7065700a9c1ba402a700f300a9c00fc02a7005b00a9c054c02eb00e900bac0d7402eb02fd00bac0fec05e9015381b08054e0912015381ed8054e07d20153823c8054e0942015382548054e08e20153825a8054e0eee015381478054e0d8e015383258054e09a6015381488054e06960153827f8054e0a02015382d98054e0b9e015383148054e0676015382438054e084e0153819c8054e09620153835781c72007f02ff001fc03a4007d008f82448023e07b6008f81f48023e08f2008f82508023e0952008f82338023e052e008f82358023e069a008f82388023e096a008f81488023e06b2008f82268023e0da6008f83bb8023e051e008f83638023e0c96008f82698023e0526008f81b48023e0696008f80088023e018e008f80818023e023a008f80478054e01b6015380708054e01e6015381ad8054e019e015380548054e0cae015380a9805d606c601758302805d60a060175827d805d6090e017582f4805d60e3a01758059805d606a6017582db805d6013a05f280a9c1b1c02a700e100a9c122402a703db00a9c0fa402a7047900a9c128402a704a900a9c0d3402a7047100a9c12d402a7029100a9c0d6402a7064b00a9c134c02a7029300a9c0da402a7034b00a9c054c02eb061d00bac039402eb048700bac140c02eb05e900bac01b402eb00b302ee4054e05fa015381798054e0602015380328054e016605dc8093c1b1c024f04890093c0bc4024f00e502024036e0d8e00db82448036e07b600db81f48036e08f200db82508036e0c9600db82698036e052600db81b48036e095600db817b8036e067200db830e8036e067604268054c0d6c015300cf001f4023e0d8e008f82448023e07b6008f81f48023e08f2008f82508023e0c96008f82698023e0526008f81b48023e0962008f817a8023e0672008f830e8023e06760426801fc0bfc007f062f001fc03940cc10025819280096019e03168008c0f6c002304670008c0a5c0023061f0008c1144002301270008c195c0615) (ReplayFast.packedGroup 3 0x381ad8000e01a6000382498000e028e0003823b8000e0c0a000382668000e06ca000381b18000e029a000381028000e00da000382eb8000e0bba000382b68000e0ab2000380078000e002a000380598000e0e86000382008000e097e000382158000e090a000381848000e0976000380138000e070a0003802a8000e00060083805081362005703230015c12ac005703270015c19dc005703390015c1cac0057009d0015c02fc0d65000b82448002e0eee000b81ed8002e0012000b835a8002e0a6a000b814b8002e08d6000b81a68002e0356000b80d78002e04ca000b80478002e0526000b83968002e0826000b81d08002e07fa000b83808002e03c6000b81b48002e0c1a000b80f38002e04de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7770001c104c000703fd0001c1c040007026f0001c1b1c0007002b0001c0674000704210001c18c4000700030007c037401e5000382448000e0526000381d08000e0522000381a58000e091e000382618000e0916000382378000e023a000380428000e0eee000381fe8000e0d8e000383258000e09a6000381b48000e07b60003813f8000e01d6) (ReplayFast.packedGroup 1 0x1c040c000700c70001c1224000702930001c0e84000702910001c0d2c0007048f0001c130c000703db0001c0fa4000704790001c1284000704a90001c11c40007))))
def a8 : List (Nat × Nat) := [(1,0xbf014107e03e41e00e4070033c1980b605802bc11c08003781900a804902080c004001f), (5,0x1fa0f0072033c1800af04001bc060020), (8,0xbf01a50a003001740b604000f8060020), (18,0x1f00cc06401c40d204c), (21,0x33985801f80e006602000a8050026012404001f), (31,0xe2e0f805701e00e206f), (71,0x78039019e0c004f82000de020), (84,0x1c5c1f00ae03881bc0d2049), (109,0x1e00cc05701bc09802d), (147,0x1e00b605701bc0cc036), (169,0x7c03c01c00cc06403001740b604f02000ea06902800f8060020), (186,0x3c01c80c805701bc0c8048), (192,0x1f80cc05701c40da02e), (196,0x33985801f00e006602000a8050026012404001f), (204,0x36296982c00f807002000f0050026812404001f), (206,0x1c08d8a5a60b00380100050026812404001f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8382548020e0526008381d08020e0522008381a58020e0052008382618020e0c76008382388020e0d8e008383258020e09a600838041802ae014200ab80ce802ae0c5200ab817e802ae0e3a00ab805f802ae017606d48050c1b1c014304890050c0f6c014303e90050c11e4014304a10050c192c014304d30050c12ac014302f70050c0ce4014306290050c0cec084d008583638021601c200da8041c060c010704890041c0f6c010703e90041c11e4010704a10041c12a4010702930041c0e84010702910041c0d2c010700290041c130c0107063b0041c11c40107048b0041c11bc0107044d0041c1b4c010706c70041c192c010704d30041c0314010700c70041c0414010705e30041c17ac010700f30041c010c010704770041c002c010703f90041c19ec0107045b0041c0164010706d10041c18a4010703130041c10ac0107033b0041c1a940d390079812f801e6089a00798396801e6091200798149801e60eee00798209801e60742007981fe801e60e0200798004801e603ce007980f1801e6011e00798001801e6001a007981ed801e607d20079823c801e6094200798254801e60522007981a5801e6005200798261801e60c7600798238801e6096a00798263801e60da600798137801e60d8e00798325801e604fe007981aa801e606b600798069801e6019e007980c1801e6099600798005801e6092600798054801e601b600798104801e6010600798063801e60bc60079838c801e600f2008580368021601ca008581ee802160a06008582f4811aa010704890041c0f6c010703e90041c11e4010704a10041c12a4010702930041c0e84010702910041c0d2c010700290041c130c0107063b0041c11c4010707770041c0ff4010706c70041c192c010704d30041c0da40107019d0041c1874010704cd0041c126c010702fd0041c0544010704a50041c1c74010705590041c12b4010700bf0041c06f401070483019c401e6089a00798369801e60d8e00798244801e60522007981a5801e60c96007981f4801e60bc60079838c801e600ca00798016801e601ca0079832b801e609ee007982b980a52005b006d0016c0194062900298244800a6052600298148800a6091e002980e5800a603060029801981a2a001b000d0014c009c005302b50014c01dc056d0027803c8009e00f602f08006c05cc001b02650006c1224001b02930006c1ddc001b04130006c0e84001b03fd0006c1c04001b026f0006c0a44001b034b0006c0f74001b04690006c11ac001b03590006c060c001b048f0006c130c001b04c70006c01ec001b02fd0006c0bdc001b000d0013c009c0053071d0014c02fc005300bb036a4009e0912002781ed8009e07d20027824d8009e094a002782568009e0672002782138009e0676002782108009e05ee002783698009e0526002782098009e0742002781fe8009e0e02002781378009e0d8e002783258009e09a6002780898009e020a002780798009e06c2002780c08009e01c20027806e8009e0122002783aa8009e0ca2002781438009e00b604288006c1224001b03db0006c0fa4001b049b0006c1294001b04ad0006c0ce4001b04270006c0cec001b02910006c0f74001b046b0006c0d64001b04790006c1284001b04a90006c098c001b025f0006c1c6c001b04710006c12d4001b04cb0006c0a4c001b03a10006c0ff4001b04130006c1b1c001b064b0006c134c001b027f0006c0d6c001b00a90006c034c001b04cd0006c0824001b02c90006c0544001b05990006c065c0ab1000380478000e0912000381498000e0e5a000383bb8000e0826000381d08000e07fa000383808000e0012000380f18000e06d2000383068000e03ce000381378000e089a000383638000e0522000381a58000e0c96000381f48000e07b60003835a8000e04ca0003829a8000e035e000380d58000e052e000382358000e069a000381ac8000e0006000d802580036009a000d83778003601de000d8076800360afe000d8341800360986000d826380036020e000d82528003608f6000d825380036095a000d82578003608fa000d819c80036084e000d824280036002a000d82f48003600d2000d8059800360046000d806380036001a0027802a81782004705b70011c19dc0047009d0395400360856000d801480036097a000d81c2800360166000d82458003608de000d808f8003609b6000d82ee80036001a0023808c8008e0802002383958008e017e076c800ac1134002b0057000ac028c002b000f000ac044c002b00c5000ac031c002b03fb000ac1784002b010b000ac019c002b072b000ac10ac002b002d000ac02ec002b002302e14003e0e3a000f81f08003e017e072a8005c11dc001703f902494000e0912000381488000e0eee000381ed8000e00120003835a8000e0a6a0003814b8000e08d6000381ac8000e069a000380d58000e04ca000381498000e0e5a000382098000e0742000381fe8000e0e02000380f18000e06d2000383068000e03ce000381378000e089a000383638000e0696000383258000e07d2000380058000e0006000f824c8003e094a000f82538003e095a000f82578003e08fa000f819c8003e084e000f819d8003e090a000f82108003e0c62000f806e8003e00d2000f80598003e0bc6000f80638003e0206000f808e8003e0b6e000f82e08003e01e6000f82ee8003e013a000f83428003e06b6000f81b181422000704890001c1ddc000703db0001c0024000706b50001c14d4000702970001c11a40007000b0001c1034000702910001c11ac000703590001c0d34000701ab0001c06bc000702650001c0a4c000703690001c17f40007008f0001c1cb4000704130001c0e84000703fd0001c1c04000701e30001c1834000701e70001c09bc0007044d0001c0fa4000704790001c12840007034b0001c123c000700110001c131c000700c70001c000c001f031b0007c12c4001f031f0007c12cc001f06770007c02cc001f03390007c16dc001f05c10007c0d3c0e55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5f81ed8017e07d2005f823c8017e0942005f82548017e0522005f81a58017e0052005f82618017e0c76005f82388017e098e005f83698017e04de005f83638017e0c96005f82698017e00f2005f802f8020e0352008381ee8020e08d2008382358020e06b2008380508020e010600ab8088802ae018e00ab8081802ae033a00ab8079802ae084200ab8314802ae010a00ab806e802ae0c6200ab8328802ae05fa00ab83aa802ae012200ab8051802ae00b600ab8143817b2010704890041c0a44010703590041c060c010702930041c0e840107034b0041c00a4010704c30041c1134010706d30041c1b1c0107064b0041c0fa4010705eb0041c020c0157000b0055c19ec015706750055c016c015700e50055c03a40157050302f44020e0912008381488020e06b2008381ed8020e07d20083823c8020e0942008382548020e0526008381d08020e0696008380148020e09860083831d8020e08e2008382268020e0da6008383638020e0c96008382698020e01c2008383278020e01e6008383148020e020a019c802fc122400bf0293002fc0e8400bf0291002fc0d2c00bf0029002fc130c00bf048b002fc11bc00bf044d002fc1b4c00bf0083002fc00d400bf0359002fc00cc00bf0705002fc1cc400bf046b002fc1d5400bf04a7002fc03f400bf0103002fc0a5400bf043f002fc178c00bf05eb002fc017c015700670055c17240157034102154020e0912008381ed8020e07d20083823c8020e0942) (ReplayFast.packedGroup 1 0x17e089a005f83968017e0912005f81498017e0eee005f82098017e0742005f81fe8017e0e02005f80048017e03ce005f80f18017e011e005f80018017e001a))))
def a9 : List (Nat × Nat) := [(1,0x78039019e0c005782000de020), (5,0x2fc0694058028), (6,0x1e00e4070033c1980ae04f023810006f024810407e020), (7,0x35896982c008003081600a8050026812404001f), (10,0x358969818008003c81a00c2054028013409203e01d80dc04001f), (17,0x1ac42c008003e81840b8054028012404001f), (19,0xb6057010407e01f), (20,0x5d1078039015c06f), (22,0xfc05d010407a02d), (47,0xf0072033c1800b704001bc092020), (66,0x1e00cc05701bc0da02d), (80,0x3c01c80cc05701bc0c804c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5800a803160bd200c5806e80316016600c5807c80316020a00228058c1224016306c70058c012c0163004d0058c1a0c016304a50058c12b4016303390058c0a44016303590058c0fa40163057f0058c041c0163034d0058c0d2c0163064b0058c03c4016300cb0058c033c016304f30058c17a4016301170058c01a4016300b30058c008c0163011f02ee402ae091200ab8148802ae08d600ab81ac802ae069a00ab8234802ae04d200ab8001802ae052600ab8396802ae0eee00ab8209802ae074200ab81fe802ae0e0200ab8137802ae0d8e00ab81ed802ae07d200ab823c802ae094200ab81a5802ae0c9600ab8044802ae011e00ab8063802ae020600ab807b802ae01ea00ab8347802ae019600ab80a9802ae0d1600ab82bf802ae09e600ab832b802ae098e00ab806b800aa011f02910047c0d64011f044d0047c0a4c011f03a10047c0d2c011f064b0047c0fa4011f03db0047c17ac011f00110047c1d94011f04990047c1a2c011f057f0047c11ec011f04c30047c041c011f06210047c015c0bd100898244802260522008981ac802260d8e008981a5802260c96008981f4802260c8e008980358022602060089807b8022601ea0089806c80226019600898067802260a0605e88035c113400d703e90035c0f6c00d705e30035c004400d700650035c129c0931005f82268017e0d8e005f802f801ae009a004e802fc017c00d704890035c1ddc00d702690035c003400d702930035c1cb400d704130035c0e8400d703fd0035c1c0400d7056b0035c1a8c00d700470035c000c00d7026f0035c1b1c00d7006b0044c0224011f01030047c0204011f00f50047c034c0d15008983bb80226091200898149802260742008981fe8022600ce0089800280226035607648033c17ac00cf05e30033c113400cf02930033c0e8400cf02910033c0d2c00cf068b0033c1a0c00cf04c30033c129400cf047b0033c12b400cf06210033c015400cf03390033c10ac00cf04270033c019c0113033b0044c129c011304210044c06ac011305ad0318401ae00be006b8244801ae0eee006b8134801ae001a006b8149801ae0e5a006b8209801ae0742006b81fe801ae0e02006b82b5801ae0d46006b8023801ae0006006b8137801ae0d8e006b81f4801ae07b6006b8035802260206008980408022601ee008982478022601c20089824c80226095e04a48035c104c00d7044d0035c0a4c00d703a10035c0fa400d703db0035c178c00d7061f0035c019400d7065f0035c06ac00d700110035c129c0931005f82448017e0eee005f81348017e001a005f81498017e0e5a005f82098017e0742005f81fe8017e0e02005f82b58017e0d46005f813d8017e008e005f80018017e04de005f82268017e06d2005f81ed8017e0522005f80d78017e088a005f83538017e0cbe005f80028017e04ba005f82238017e047e005f82348017e0112005f81ee8017e028e005f80358017e0bc6005f803f8017e0206005f80458017e0dc2068a8023c0034008f02690023c1224008f02930023c1cb4008f07770023c104c008f03a10023c0ff4008f07010023c09bc008f044d0023c0f6c008f02910023c0994008f06f70023c1a9c008f07090023c15ac008f023d0023c111c008f023f0023c0974008f06a30023c0014008f04690023c0224008f01470023c0564008f0047002fc095c0add000d8244800360526000d8396800360eee000d8209800360742000d81fe800360e02000d8226800360d8e000d80f180036001a005f80268013a001b04890006c1ddc001b03db0006c0024001b05350006c0a5c001b046b0006c11a4001b01ab0006c06bc001b01b30006c0994001b02930006c1cb4001b04130006c0e84001b03fd0006c1c04001b01e30006c09a4001b00030006c09bc001b06c70006c003400bf0051002fc1d9400bf01030347401460d1601608006c1224001b02910006c1ddc001b03db0006c0024001b05350006c0a5c001b046b0006c0d64001b03e90006c11e4001b04a10006c12a4001b034d0006c11c4001b04b50006c132c001b01af0006c0994001b02930006c1cb4001b04130006c0e84001b03fd0006c1c04001b01e10006c078c001b00030006c09bc001b06c70006c0d2c001b064b0006c0964001b06470006c04fc001b02af0006c0cdc001b061f0006c18c4001b01030006c1d4c001b04430006c0f64001b05e90006c032c001b00d9028140026091200098149800260e5a00098209800260742000981fe800260e02000980f08002603c60009814880026001a000980a3800260ef600088006c1224001b02930006c1cb4001b04130006c0e84001b03fd0006c1c04001b01e10006c078c001b012f00204002609120009814980026074200098209800260e5a000983538002607fa000983808002603c2000980f18002607b6000982b080026025a000980dc8029a0007072d0001c1ddc000704890001c0a4c000703a10001c0ff4000704130001c0da4000700090001c1834000700030006c003400a3047d0028c05d400a304a50382400360912000d8149800360742000d8148800360696000d8001800360052000d8261800360916000d823780036011e000d826380036089a000d8369800360e5a000d83bb800360826000d81fe800360e02000d80048003603c6000d80f38003604de000d80068014600be0051803c8014601560051801a8014606b200518019801460e6200518235801460eaa0051807e8014602060051814a80146087e005182f1801460bd600518028802c600aa00b182e4802c6068e042a8055c1224015703db0055c0fa4015704790055c1284015704a90055c0a4c015703a10055c0a440157034b0055c00a4015704c30055c18ec015704710055c1134015706d30055c1b1c0157064b0055c134c015701830055c0284015700830055c031c0157019d0055c18a4015702fd0055c1c74015700bf0055c02ec0da9008382268020e0bd6008382288020e00a6000a803cc1b1c00f302f1003cc03a4024d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x30002c1c04000b026f0002c0a44000b01e50002c1a8c000b00050023c08fc008f04630023c0a9c008f02bb0023c0b3c008f031d0023c11bc008f01470023c101c0dc5000d8001800360912000d8149800360e5a000d83bb800360826000d81d08003607fa000d83808003604de000d8226800360d8e000d8148800360696000d83258003607d2000d81ed80036001a004780238017e00be00ab80f3802ae0d6a00ab80d9802ae0a6a00ab80d7802ae035600ab814b802ae08d600ab81a6802ae06b200ab8055802c6009600b18026802c60dde00b18341802c60afe00b18261802c6098e00b18252802c608f600b18253802c6020e00b18256802c6095e00b1819c802c6084e00b18242802c60162) (ReplayFast.packedGroup 2 0x2609120009814980026074200098209800260e5a000983538002607fa000981ed800260ac2000983bd80026025a000980dc8029a000b04890002c1ddc000b02930002c0e84000b03fd0002c1cb4000b07090002c0974000b00090002c104c000b06a70002c0034000b))))
def a10 : List (Nat × Nat) := [(1,0x3c01c80cf06002000de020), (2,0x1e00e4070833c1800be0578240100020), (4,0x1fe0f0072038019e0c005f02bc158090), (6,0x78039019e0c00578200092020), (40,0x6941ea0c005d02d813c09004001d40a003e01800b0050020), (51,0x34a14007f83b81c20c005b02bc10003e01800b0050020), (53,0x34a14006002e816c08001f00c005a020), (60,0xf005b02b80de036), (65,0xbf05a60d2850018008001f00dc060020), (68,0xf006002e816c08003a81b80a004901f00c005a020), (71,0x6942800c005d02d810007501f00c0058020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x470038c001400e300030038c122400e302930038c1cb400e307770038c104c00e303a10038c0ff400e307010038c09bc00e303db0038c096400e3004d0038c04b40ac100698244801a6052600698396801a60826006981d0801a607fa00698380801a6038a006982d3801a602fa00698020801a6026e0069809281052009704890025c0a4c009703a10025c1ddc009704130025c1cb4009706a70025c011c0097044d0025c0014009706d30025c000c009703fd0025c1c040097026f0025c1b1c009702910025c0d2c0097064b0025c15ac0097004b0034c076400d301b90034c169c00d300410034c166400d302550034c051c00d301970034c013400d307550034c1a0400d3068b0034c0b8400d302ef0034c130c00d300690038c122c00e305e30038c11bc00e3040b032140136089a004d8369801360d8e004d8323801360ebe004d831880136094a004d821080136095a004d819d80136084e03388023c0014008f072d0023c1ddc008f04130023c1134008f04890023c0a4c008f03a10023c0f6c008f02650023c1a9c008f00470026c1c3c009b04470026c05cc009b005f0026c0f7408d1004781328011e000a0047822e8011e089a004783bb8011e008e004d8026801c600be00718028801c601920040802fc009c00bf02b5002fc01dc056d0051839680146082600518244801460526005181d08014607fa0051838080146038a005182d3801460d4e005180288017e0372005f829d8017e0b32005f809b8017e03fa005f81e98017e082a005f81f58017e03d2005f82ac8017e02b605d08028c104c00a302930028c0e8400a303fd0028c1c0400a301c50028c169c00a306690028c04a40121004d8023801360912004d8149801360742004d83bb801360826004d83968013604ca004d835380136000a004d80018013607fa004d83808013604de004d8226801360ad6004d80ec801360b4e004d830d801360422004d82cc80136032e004d802680146001a005181798014600e202f08023c0994008f04890023c0a4c008f072d0023c1ddc008f04130023c0e84008f03fd0023c1c04008f00470028c071400a305a70028c05f400a300410028c04dc00a30125020a4011e0912004781498011e0742004783bb8011e0826004783968011e04ca004783538011e000a004781fe8011e0e02004781ed8011e0ad6004780ec8011e0b4e0047802380146009a005180cb801460b32005180dc8014602e20051802580146025a05608026c1224009b02930026c0e84009b04130026c1cb4009b02650026c1a9c009b044d0026c0a44009b01730026c012c009b01b90026c0104009b02550026c051c009b07550026c01cc05c1004b82448012e0526004b81d08012e06d2004b83968012e0826004b830a8012e07fa004b83808012e0ad6004b803e8012e0efa004b83c3811a2008f072d0023c1ddc008f04130023c1224008f02930023c0e84008f03fd0023c1c04008f056b0023c0764008f05a70023c0994008f06a70023c0014008f044d0023c0f6c008f02590023c1584008f00470025c05cc0097012d0025c065c009701b902cc4011e04b2004783968011e0eee004782098011e0912004781498011e0742004781fe8011e0e02004782b58011e03b2004782d38011e04ca004783538011e06d20047830a8011e008e004b81ee8012e032e004b82348012e0b32004b83c3806e2008f02650023c1224008f02930023c0e84008f03690023c1cb4008f07770023c104c008f06150023c0f6c008f02590023c1584008f03fd0023c1c04008f056b0023c0764008f05a70023c1a9c008f00050023c1174008f00030023c09bc008f000d0023c011c009704690025c1c5c009707870025c06e40097053b0025c1664009707830025c064c009705890025c16340097014f0025c04d40a2d004782448011e07b6004781498011e0742004782b08011e0e5a004782098011e07fa004783808011e0ad6004780ec8011e0b4e004783538011e08ba004783be8011e02fe004780dc8011e0a76004782cc8011e02ba004783c18011e082a0047810e80faa001b044d0006c01cc001b02a50006c10bc001b046f03a4400160e5a000583bb80016091200058149800160742000581fe80016082600058226800160d8e000581b480016001a000580028011e0c1a0047823e8011e094a004780238012e0096004d802681a0a008f000d0023c1224008f03db0023c0fa4008f04790023c1284008f072d0023c1ddc008f04130023c0a4c008f03a10023c0da4008f03fd0023c0014008f060d0023c12c4008f03390023c109c008f033b0023c1ad4008f05350023c0a5c008f046b0023c11a4008f047d0023c1294008f04990023c06ac008f01af0023c0994008f00030023c1c04008f026f0023c1b1c008f00110023c040c008f074f0023c1a3c0d050005800680016091200058149800160e5a000583bb800160826000581d08001607fa000583808001604de000582268001607d2000581ed80016000a004781328011e0366004780d78011e0356004780278011e001200478023801460932005180f28014608fa04a48027c1b1c009f004d00274011e0912004783bb8011e07b6004780028011e0a6a0047814b8011e08d6004782348011e0356004780d78011e0366004781328011e0006004781498011e0e5a004782098011e0742004781fe8011e0e02004781378011e0d8e004781f48011e00120047824c8011e094a004782568011e0672004782138011e0676004780238014600a2005f80478017e0206066c8023c1224008f03db0023c0fa4008f02930023c1cb4008f07770023c104c008f03a10023c0ff4008f07010023c09bc008f00050023c0994008f01b30023c06bc008f01ab0023c0024008f04990023c1294008f04ad0023c0ce4008f04270023c0cec008f04210023c000c008f06c70023c0964008f06470023c04fc0c610009824780026010200108002c1cb4000b07770002c1224000b00050004c0024008f03f90023c04bc0081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d8348819ea00ef06c7003bc122400ef0293003bc0a4400ef0255003bc051c00ef0755003bc1a0400ef02e3003bc18dc00ef0049003bc03ec00ef05d9003bc1d5c0ba900738226801ce0da600738363801ce09120073812c801ce0ebe0073831f801ce094e00738150801ce05ea00738032801ce0c6e0073803f8178a00d300050034c117400d3072d0034c1ddc00d304130034c122400d302930034c0e8400d303db0034c1a9c00d300690039c012c00e70073003bc158400ef0041003bc06e400ef023100b8401ce0e5a00738209801ce091200738149801ce0742007381fe801ce0e0200738034801ce0ad6007380ec801ce0b4e00738353801ce025a007380dc801ce0a76007380c88166200e3) (ReplayFast.packedGroup 2 0x14f03fd0053c104c014f06950053c08ec0b35007d8244801f60526007d8396801f60eee007d8209801f60742007d81fe801f60e02007d8137801f60006007d8002801f6089a007d8369801f6008e007d8039801f600ee007d807d801f60202007d8081801f60dce))))
def a11 : List (Nat × Nat) := [(2,0x3c01c80cf06002bc100020), (4,0x2fc06941800ba05b027812008002800f8060020), (6,0x3c01800ba04802000dc05001f80bc05a020), (35,0x78039019e0c0048020007e020), (37,0x3c01c80e006783201800be04f8240100020), (38,0x3f01e00c0057024010006e02800f805a020), (39,0x780240082031), (40,0x7f83c01c80e006783241800be05b02c015209f), (47,0xb6057027808203f), (52,0x1e00e4070033c1800be05b8240100020), (56,0x3c01c80e0067830017c09e048020005a020), (57,0xf006403001740ae04802000dc05001f00b404000e), (59,0xf006402b815209004001b80a003e01800b004000e), (62,0x5c41e00e406783201800ba048020004000e), (83,0x7f83f41f20f6072033c18e0a2)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x777000bc104c002f03a1000bc0ff4002f0701000bc09bc002f0291000bc0d2c002f03db000bc0fa4002f049d000bc1254002f04c5000bc1234002f0069000bc0104002f00170025c077c0097004b002bc06b400af070d002bc006c00af06cd002bc015c00df00c70037c012400df06730037c1c4c0545005782448015e0526005783968015e0eee005782098015e0742005781fe8015e0e02005781378015e0006005780028015e008e005780348015e0082005780258015e035a0057800d8015e03420057800b8015e08ba005782268015e0da6005781488015e04aa005780a38015e0316005780288015e0d160057816f8015e0b36005782f58015e00ae006f802a801be05da006f811d801ba009704890025c0a4c0097072d0025c1ddc009704130025c0e84009703fd0025c1c04009700170025c077c009700690025c011c0097044d0025c0014009706d30025c000c0097026f0025c1b1c009703db0025c0fa4009704790025c1284009702910025c0d2c0097064b0025c119c009702970025c11a40097046b0025c0d640097004b0038c023c00e301030038c03dc00e300f50038c014400e3066d0038c033400e304550038c0cec00e304270038c0ce400e304ab0038c035c00e300dd0038c140c0bd100518363801460912005181498014607420051814880146069600518325801460eaa00518340801460d160051832180146098600518205801460916046e8025c1134009706d30025c1b1c009704890025c1d7c0097006b0025c1294009701030025c12bc009700e1007b4005e00d2001780238005e089a001780028005e0da6001780018005e0912001781498005e0e5a001783bb8005e0826001781d08005e07fa001783808005e04de001781488005e0696001781ed8005e07d20017824e8005e092a001782628005e091a0017800b8012e0e1a004b83668012e0036004b803b8012e009600518024801460ce60051838980a8a0097044d0025c1b4c009706c70025c1224009702a10025c0bd4009707550025c1b3c0097007f03194006e0912001b81498006e0742001b81488006e0696001b81ed8006e07d2001b824e8006e092a001b82628006e091a001b82268006e0da6001b83868006e0d9a001b83638006e0c7e0184800bc1224002f0293000bc1cb4002f0777000bc104c002f03a1000bc0ff4002f0701000bc15ac002f0041000bc01a4002f0047000bc1134002f0005000bc1b4c002f0003000bc09bc002f06c7000bc0f6c002f0291000bc06b4002f0467000bc0a5c002f0469000bc11ac002f0359000bc005c00370561000dc09640037008f000dc040c003700f7000dc03d40037068f000dc1ba4003702cf000dc195c0155001782448005e0522001782358005e06b2001780238005e089a001780028005e0da6001780018005e0526001783968005e0eee001782098005e0742001781fe8005e0e02001781378005e0696001781f48005e04aa001780a38005e0096001780268005e00ee001783aa8005e0d02001782bf8005e002e001b800d8139a009704690025c0a4c009703a10025c0ff400970657009d4010600d20041802380106000a0041822e80106089a004183698010600060041824480106052600418396801060eee00418209801060742004181fe801060e0200418137801060d8e00418148801060696004181ed8010607d20041824e80106092a0041826280106091a00418353801060096004180ef8010600a2004183868010600e2004183668010601620041802080316018e00c5810880316009200c5822a803160ce6030a8058c1224016302930058c0e84016302910058c0d2c016303db0058c0fa40163049d0058c1254016304c50058c1234016300050058c011c0163044d0058c1b4c016300030058c1ddc0163045d0058c01a40163004b0058c01440163070d0058c1b34016300710058c1cb4016304130058c0ff4016307010058c09bc016306c70058c192c016302550058c051c0163012d0058c1d540163068b0058c190c016302df0058c0bbc016304c303104014600a200b1806480102009704890025c0a4c009703a10025c1ddc009704130025c1cb4009706a70025c01a4009700470025c1134009700050025c1b4c009700030025c0ff4009707010025c09bc009702910025c0d2c009703db0025c0fa40097049d0025c1254009704c50025c12340097056b0025c012c016301d90058c1c34016300710058c169c016306cd0058c01dc0163061b0058c0844008100698023801a6089a00698002801a60da600698001801a6091200698149801a60e5a006983bb801a60826006981d0801a607fa00698380801a604de00698148801a60696006981ed801a607d20069824e801a6092a00698262801a6091a00698034802c6036200b180c7802c6035200b18386802c60d9a00b1805880316038a00c580ef803160b4e00c58062803560ac200d5812c80356018e00d58024803560e2600d583488035608e600d5815280356010e07748024c1b1c009304890024c0a4c009303a10024c0a440093034b0024c192c0093029d0024c1a2c009306430024c130c009306530024c012401ab00fb006ac176401ab075702ea4031e052600c781d08031e052200c781a58031e07b600c781f48031e093a00c7824a8031e098a00c781508031e05ee00c783aa8031e0d9e00c7803f81daa018b01250062c04dc082900b18244802c6052600b181d0802c6052200b181a5802c607b600b181f4802c6093a00b1824a802c6098a00b18246802c6000a00b18023802c6089a00b18369802c6000600b183bb802c600d200b180d8802c60e1a00b18366802c6035200b180c7802c60e5a00b18209802c607fa00b18380802c604de00b18363802c60ad600b180ec802c60b4e00b18039802c600ee00b1837f802c600fa00b1807b802c601ea00b18374802c6014e00b18055802c605ea00b18153802c60e2602ce8055c1b1c015704890055c192c015700cb0055c034c015706250055c035405b5) (ReplayFast.packedGroup 3 0x3db0020c0fa40083049d0020c1254008304c50020c1234008303690020c182c0083070d0020c1b34008300410025c01dc009700c70025c0124009707130025c1154009702a70025c0ab4009700d30025c08fc009702090025c03d4009705570025c06a400f900418244801060526004181d0801060522004181a58010607b6004181f480106093a0041824a80106098a0041824680106000a0041802380106089a004183698010600060041800b801060e5a004181b4801060eee00418305801060e1a00418366801060826004181fe801060e02004180f28010604de004180268010600e6004180d48197a002f0047000bc1134002f0005000bc1b4c002f0003000bc1224002f0293000bc1cb4002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b808d8012e0892004b80d68012e009a004b82338012e052e004b82348012e08d6004b80478012e0206004b834780142008304890020c0a4c0083072d0020c1ddc008304130020c0e84008303fd0020c1c04008300170020c0794008301e10020c011c0083044d0020c0014008306d30020c000c0083026f0020c1b1c008302910020c0d2c0083) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b83bb8012e0826004b81d08012e07fa004b83808012e002e004b80f28012e008e004b82268012e000a004b83698012e0006004b81378012e0d8e004b81b48012e07b6) (ReplayFast.packedGroup 0 0x4b80208012e0912004b81498012e0e5a))))))
def a12 : List (Nat × Nat) := [(11,0x7803901c00cf0600240100020), (13,0x78030016c0ae04f024010006e02800f805a020), (32,0x78039019e0c005b8240100020), (36,0x1e00c0054024010006e02800f806002f01600a004000e), (37,0x78039019e0c004f8240100020), (40,0x5041e00ae04802000dc05001f00c0058028), (85,0x7e03c015006d034819009202c), (99,0x34a0cc06002b8150090040014007c03001700b004000e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x690037c041400df01010037c040c00df006d0037c019400df02550037c1b440d21006d8149801b60742006d8148801b60696006d8263801b60ede068a8034c1ddc00d304890034c0a4c00d303a10034c104c00d3072d0034c0ff400d307010034c000c00d300050034c005c00d301e70034c0da400d3060d0034c078c00d303db0034c182400d3001b0034c007c00d300470034c1a9c00d301a90034c09bc00d300210034c113400d306d30034c1b1c00d302910034c1ccc00d300f70034c03d400d3004b0034c034c00d3003b0034c118c00d302bb0034c17ac00d3046f0034c021c00d3043f03484011e04de004780108011e089a004783698011e0eee004782448011e052200478023801a600ae00698082801a6020200698081801a60bd600698032801a604aa0069801b801a60da205d48032c09bc00cb04890032c0a4c00cb03a10032c0a4400cb034b0032c1a2400cb068b0032c1a0c00cb04c30032c129400cb048b0032c12b400cb047d0032c12bc00cb046f0032c0ce400cb043f0032c1c54001f000f0032c1c7400cb009d0032c02ec0e55005783638015e0e660057807b8015e01ea005780258015e04aa005780698015e0dca005783748015e0476031e8025c1b1c009704890025c192c009706830025c12940097047d0025c12bc009700cb0025c035c0c49004783bb8011e0d8e004782448011e07b6004781f48011e093a0047824a8011e0526004781d08011e0522004781a58011e0576004782648011e098e004783458011e08aa004780698011e058a0047807a8011e0476004780818011e0cea02c68010c1134004306d30010c1b1c004304890010c0bd4004307550010c034c0043067b0010c040c01e9001f800d8007e0e5a001f83bb8007e0912001f81498007e0742001f81b48007e07b6001f800b8007e0c12001f82098007e07fa001f83808007e03c6001f83068007e03ce001f82268007e000a001f83698007e0006001f81378007e0d8e001f81488007e0696001f81f48007e0e9a001f83238007e0092001f800f8008609360021824f8008605ee0021802380086091e002180708008609860021807b8008602060648800fc1b1c003f0647000fc1224003f0293000fc0a44003f0035000fc0964003f044d000fc0e84003f034b000fc0f6c003f03e9000fc1274003f0495000fc1314003f064b000fc18fc003f043f000fc0084003f001f0025c11bc009704eb0025c122c009704190025c130c009700e10025c123c009700f70025c1264009701030025c178c009705eb0025c01940097044f0025c129c0097005d0025c0f74009705e90235401260d8e0049824480126057a0049837a8012601c200498081803da008f06d30023c1224008f02930023c1ddc008f04130023c0e84008f03fd0023c1c04008f026f0023c1b1c008f03db0023c0fa4008f04790023c1284008f04a90023c0a44008f034b0023c127c008f02fb0023c0bf4008f02b50023c0bdc008f02f50023c0c04008f048f0023c11c4008f00e10023c19a4008f00910023c130c008f01990023c0a1c0169001b83968006e0eee001b82448006e0526001b81d08006e06d2001b81ed8006e002e001b83048006e04be001b82098006e07fa001b83808006e03c6001b83068006e03ce001b82268006e000a001b83698006e0006001b81378006e0d8e001b81f48006e093a001b824a8006e0522001b81a58006e04ca001b80b98006e0d4e001b81318006e07ba001b838d8006e08d2001b82358006e0036004780208011e008e0049803d8012605760049826480126098e0049816180126057a004981588012601a600498247801260d1e0049824c80126022a0049808280126094a004982568012606720049821380126067600498210801260092004b80dc8012e0a76004b81638012e0b32004b810a8012e0166004b80cb8012e0442004b82db8012e082a004b80528012e0d6204bc8024c0ff40093028d0024c0244009306510024c0a1c009300a30024c016c0bd9004781378011e0d8e004782448011e0526004781d08011e0522004781a58011e07d2004781ed8011e09360047824f8011e05fa0047815a8011e0eaa004782528011e091e004783478011e0986004780828011e0ea20047805f8011e017606d48020c0a4c008302910020c0954008301470020c1d540083007b01594006e04ca001b82448006e0526001b83968006e0eee001b82098006e0742001b81fe8006e0e02001b800b8006e03c6001b81b48006e0c1a001b80f38006e089a001b80028006e0da6001b80018006e04de001b83638006e0522001b81a58006e07d2001b81ed8006e00360041803d8010609360041824f8010605fa0041817b8010605ea0041825280106091e0041807080106095a004182618010601ee0041819c80106020a00418007801060ea20041804e80106017606d4800dc122400370293000dc0e8400370777000dc104c0037072d000dc1a9c003703fd000dc1c0400370017000dc078c00370369000dc1834003701e7000dc113400370005000dc1b4c00370003000dc09bc003706c7000dc0f6c003703e9000dc127400370495000dc0a440037034b000dc0aec003704c9000dc131c003702c3000dc0af40037048f000dc038400370499000dc03dc003704a5000dc0484003704ad000dc0ce400370427000dc0cec00370421000dc006c008301b90020c0b1c008305990020c02cc0083006d0020c0a2c0bb9001b82448006e0526001b83bb8006e0826001b81d08006e07fa001b83808006e04de001b81468006e0122001b83288006e050e00b4800bc1134002f0005000bc1b4c002f0003000bc1224002f0293000bc1cb4002f0777000bc104c002f03a1000bc0ff4002f0701000bc09bc002f0291000bc0d2c002f03db000bc0fa4002f049d000bc1254002f04c5000bc1234002f0047000bc005c003701e1000dc079400370041000dc012c0037070d000dc006c009306cd0024c01dc009300c70024c012400af0673002bc1c4c0545) (ReplayFast.packedGroup 3 0x291002ac0d2c00ab03db002ac0fa400ab049d002ac125400ab04c5002ac122c00ab0419002ac130c00ab00e1002ac123c00ab00f7002ac126400ab0103002ac11ec00ab05e3002ac17ac00ab00550227401a6035a072e8023c1b1c008f04890023c0f6c008f03e90023c11e4008f04a10023c119c008f006b0023c0a5c008f01030023c11ac008f00f70023c0224008f00e102594007e04ca001f835d8017a00370489000dc0a4c0037072d000dc1ddc00370413000dc0e84003703fd000dc1c0400370017000dc078c00370369000dc1834003701e7000dc113400370005000dc1b4c00370003000dc09bc003703db000dc18240037001b000fc007c008f00210023c011c00d306a70034c06a400d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a10023c0a44008f034b0023c0fa4008f03db0023c1d34008f00470024c01a400930049002ac015400e3046f0038c01bc00e3049b0038c127c00e302fb0038c0bf400e302f70038c0bd400e304a50038c123c00e304ad0038c130c00e3000f019c401be0d8e006f821f818fa00ab0259002ac113400ab06c7002ac122400ab0293002ac0e8400ab) (ReplayFast.packedGroup 0 0x23c1224008f044d0023c1ddc008f04130023c007c008f06d30023c0a4c008f))))
def a13 : List (Nat × Nat) := [(7,0x1ac4b4c16004001840a8050026812404001f), (11,0x3c01c80cf0600240100020), (13,0x3c01c80cf06002dc100020), (15,0x6941bc0b6057024408203f), (16,0x3c01900c005702000dc05001f00b8058020), (32,0x69415c0a904f010407e02c), (35,0x1e00e006783301900c005b02b8122080037014005a020), (37,0x78033019006d0348190058028), (43,0x5c02020ff0780330190080037014006002c), (50,0xb003c01c00d1066032015c09104001b807c02f01600a004001f), (52,0x34a0ff06782ec13e091), (54,0x6942800c005d027810003e01800b004001e), (55,0x2aa03c0180080037014007c03001780b404001f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bf0038c11fc00e302ab0038c030c00e304ad0038c12940d7d00558244801560eee0055835b8015607b6005581498015607420055812c801560ac2005580a48015607fe0055814880156006a0055822680156009e00558001801560d8e0055801b8015601e6005581418015601c20055806f8015600aa00718318801c60e8a032e802ac1ddc00ab0489002ac0f6c00ab06b7002ac0f7400ab0469002ac111c00ab0293002ac0e8400ab03ff002ac1b1c00ab0223002ac00bc00ab0599002ac09f400ab00e7002ac083c00ab03eb002ac0c8400ab0415002ac05ac00ab01cf02d0400de0eee00378244800de07b6003781ee800de08d200378223800de089a00378027800de000600378149800de07420037813f800de06b600378017800de0372003782cc800de043e00378110800de07d60037820a800de037605588017c1ddc005f04890017c192c005f04d30017c19a4005f02230017c1e34005f05990017c109c005f020d0017c13340675002b83bb800ae0912002b81ed800ae0d6e002b81ee800ae08d2002b8223800ae0526002b8148800ae006a002b81f4800ae08f2002b8250800ae0952002b8238800ae096a002b8265800ae0742002b81a5800ae093a002b824a800ae098a002b8246800ae0006002b8018800ae000e002b800b800ae0d92002b812c800ae0ac2002b80a4800ae089a002b8027800ae0d8e002b8230800ae0ace002b8024800ae00aa002b8061800ae005e002b803f800ae01f6002b801b800ae046a002b8038800ae01e6002b8141800ae01c2002b8021800ae0bbe002b8130800ae0aa6002b81d5800ae082a002b81d9800ae0776002b82c0800ae00560073832b8062200e307770038c122400e306b70038c08cc00e302350038c09e400e303db0038c0f7400e304690038c111c00e302930038c0e8400e305610038c052400e303ff0038c1b1c00e303690038c09fc00e300cf0038c011c00e300690038c14ec00e301930038c154c00e302490038c0dc400e303ab0038c146c00e303e70038c0f8c00e303850038c093400e3037d0038c162c0b2900698244801a608d600698234801a60d8e00698146801a60cae00698328801a60e8a032c8023c0524008f03a10023c0da4008f04450023c15bc008f015f0023c05ac008f01690023c154c008f03eb0023c0f8c008f037302ac400de000600378226800de009e00378244800de052600378148800de006200378003800de00aa0037807d800de0092003781ee800de08d2003783bb800de0d6e0037801a800de07b6003781f4800de08f200378250800de095200378238800de096a00378265800de002e003781d0800de07fe0037812c800de0ac200378363800de008e0037801b803ca00ab0049002ac122400ab0293002ac0e8400ab0291002ac0d2c00ab03db002ac0fa400ab049d002ac125400ab04c5002ac123400ab0017002ac1b2400ab0031002ac096400ab06c7002ac192c00ab04d3002ac0da400ab008b002ac18dc00ab048f002ac0aac00ab0499002ac191400ab04a5002ac0cec00ab04ad002ac109c0671004780248011e0eee004782448011e07b6004782238011e0ace004782308011e0526004781488011e006a004781f48011e08f2004782508011e0952004782388011e096a004782658011e0742004781a58011e093a0047824a8011e098a004782468011e0d92004783638011e01c2004780228011e01be0047802380156055200558193801560b760055833480156018601888024c1b1c009304890024c0f6c009303e90024c11e4009304a10024c192c009304d30024c0a4c009303690024c0c64009304b10024c1914009303390024c0cec084d004783638011e0912004781498011e0742004781418011e01be0047802380126065e0049831881d12008f02230023c08b4008f05990023c1604008f020d0023c083c008f03eb0023c073c082900378244800de07b60037835b800de07ba00378234800de088e00378235800de029200378149800de0742003781ff800de0d8e0037813f800de019e0037801b8011e03720047829d8011e0b32004780c98011e043e004781108011e0aa6004781f58011e082a004781d781562006f06c7001bc1224006f028d001bc19a4006f0651001bc1d140659001f80a48007e0742001f81ff8007e06d2001f82228007e0ade001f80af8007e02d6001f81f58007e041a001f82cc8007e033e0588800dc1b1c00370489000dc192c003704d3000dc0f6c003703e9000dc11e400370293000dc0da400370311000dc128c00370645000dc12b40037033b000dc109c0671001783638005e0912001783258005e09a6001781498005e0742001781b48005e0522001781a58005e07d2001781ed8005e057e001782638005e0c8a001782478005e06760017824c8005e084e001782528005e067204ac8002c1b1c000b04890002c0a44000b034b0002c192c000b03e90002c0c44000b05730002c038c000b00e7027b4000e089a000383bb8000e0912000381498000e0742000381b48000e0522000382098000e07fa000383968000e0e02000381378000e0006000580028005e0da60017800b8006e03ce001b83068006e03c6001b800d8007e003e00378023800de004200378024800de00d20037802a800de020a00378080800de0206003782f5800de00a600378032800de04aa0037801b801c60da205d48029c0a4c00a703a10029c0a4400a7034b0029c131c00a702b70029c014c0d1500558363801560e660055807b8015601ea005580258015601a60055823180156060a0055815d8015608de0055821f819ca009304890024c0a4c0093072d0024c1ddc009304130024c0e84009303fd0024c1c040093026f0024c000c009300050024c005c009301e70024c0da40093060d0024c078c0093001b0024c011c0093044d0024c007c009306d30024c1b1c009303db0024c0a44009304670024c0a5c009304690024c11ac009303590024c023c009301030024c03dc009300f50024c1a3c0095) (ReplayFast.packedGroup 3 0x49902474011e0eee004782448011e0d6e004781198011e046a0047813c8011e07b6004781ee8011e08d2004782238011e0526004781d08011e0522004781a58011e07d20047824e8011e092a004782628011e091a004780018011e0062004780038011e002e004783648011e04b2004782b08011e0292004781ff8011e089a004780278011e04fe00478023801c600e20073829d801ce0326007382a9801ce0756007381f9801ce07ca0073820a801ce0aa2007381c2801ce077a007380bd801ce0b1605948038c122400e3046b0038c0a4c00e302910038c00d400e306c70038c192c00e304d30038c0da400e306570038c01a400e3078d0038c043c00e304270038c0cec00e304850038c191400e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34b0038c0f6c00e303e90038c127400e304950038c131400e3048d0038c000c00e300310038c001c00e300170038c1b2400e300350038c113400e3004f0038c1b1c00e3064b0038c134c00e303690038c195c00e300690038c1e3400e304270038c0cec00e304850038c191400e3047f0038c0aac00e304ad0038c1ae400e304a50038c130c00e3) (ReplayFast.packedGroup 0 0x38c122400e3046b0038c0a4c00e303a10038c0a4400e3))))
def a14 : List (Nat × Nat) := [(1,0x1e00e40678300100020), (2,0x78033817406f03200e806c033), (11,0x1e00ce04f01bc05a01e), (13,0x1e00ce05d01bc07402d), (15,0x1fe0e406f02f81760b705782a414a08e), (21,0x3c01c80c806002f81760b7057824010006f02a014005a020), (23,0x2020fd07803b81c80e006f033817c0b704802000de0660320140060020), (27,0x2020f007703901bc0c906002f81760b7053024010006f03481900a0020), (35,0x38b83c01c80df06002f81760b7057824010006f034814005a020), (36,0x1e00ce06401bc09002d), (41,0x69416c09e02080e405801e), (42,0x7170b803c01c80de064830017c0bb05b82bc120080037814005a020), (52,0x1c5c3640fd07803380f006f), (56,0xe2e1b207e83c01c80e0060024010006f02f014005a020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13807f8004e02060013807d8004e00aa001381ed8004e04b2001382b08004e0292001382268004e009e0013812f8004e0006001381f48004e093a0013824a8004e0522001381a58004e00ee001380168004e0bbe001380308004e002600358351800d6088e0035811f800d60eb200358234800d6091e0035814a800d609320035801a80176094e005d821880176058a005d814d801760992005d802e801f60ec2042a8009c1ddc002700030009c01dc002700610009c010c002701030009c11340027004f0009c00b4002705df0009c0984002704890009c0a4c002703a10009c0ffc002702650009c10f4002700550009c0f6c002702590009c1584002701490009c097c002701b90009c14ec002705990009c162400270013003ec1c5c00fb003502854018604b2006183638018601c20061806f8021a006b0265001ac095c006b0061001ac15bc006b06d7001ac091c0db5001382448004e04c2001381ed8004e0526001381d08004e04b2001382b08004e0292001381328004e0b120013838b8004e02fe001382a98004e0492001381458004e0512001382c88004e089a001380168004e01fe001380908004e07fe0013812d8004e05220013801a8004e0062001380278004e04be001381478004e06d2001381a58004e0c96001381f48004e0bae001383628004e048a001380b18004e0a96001381398004e0752001381c68004e082a001382078004e0a4e0013813a8004e077e001381db8004e07860013810e8004e049e001382a48004e07d60013829b8004e0a260013813e8004e0ab20013827e8004e0262001381338004e0392001382c18004e07c6001381218004e0026007d8343801f60bb6007d82ee801f60b62007d8086801f60212007d8281801f609e2007d8276801f609d6007d82e9801f60bce007d8272801f609c2007d81a1801f609ae007d8046801f6012603208009c0964002700870009c004c055d007783bb801de091200778149801de0742007781ff801de04ca0077821e801de00860077807d801de020a0077812c801de089a00778027801de0006007781f4801de07b60077811e801de04460077811d801de0b3200778107801de008a007783ac801de091e0077824c801de094a00778253801de095a0077803a801de06720077823f801de058200778161801de058a00778241801de0cde0077804f816fa008b04890022c0a4c008b03a10022c0ffc008b043d0022c088c008b05990022c0834008b03eb0022c0f6c008b05610022c0524008b03690022c106c008b00770022c15bc008b01ff037c4010e00aa004382448010e0526004381488010e006a004380188010e04ca004382268010e009e0043812f8010e0006004383bb8010e0d8e004381ed8010e07d20043823c8010e0942004382548010e0742004381a58010e0c960043807b8010e01be004380218011604c60045835b8011607ba0045838d8011608d200458235801160e9e0045823880116088e0045819d80116096a00458213801160996004582438011606720045824080116095a0045825280116093200458247801160986004582458011608de0045823980116086e00458360801160e4a004582f48011601720045805e813c2008706c70021c01540087044d0021c013c008700f70021c037c008704890021c0a44008700450021c010c00fb00e1003ec036400fb00f5003ec0a4c00fb0035003ec00c400fb0259003ec097c00fb0003003ec1ddc00fb03a1003ec0d2c00fb03db003ec0fa400fb049d003ec125400fb04c5003ec123400fb0087003ec01f4011302790044c1044011300730044c01d4011306c90044c0a94011303130044c16ec011300c303914021e0912008781ed8021e0526008781d08021e0ac2008780a48021e07fe008781328021e089a008781b48021e062a008781938021e00ea008781638021e0d460087820d8021e088a008780da815ba00fb0777003ec122400fb0293003ec0e8400fb03ff003ec099400fb043d003ec1b1c00fb0055003ec113400fb004f003ec03dc00fb00df003ec0a4400fb0045003ec010c00fb00d9003ec0a0c00fb00f5003ec00d400fb0031003ec096400fb025f003ec000c00fb034b003ec0f6c00fb03e9003ec127400fb0495003ec131400fb048d003ec19a400fb023d003ec01dc00fb007d0043c01d4010f06c90043c0c44010f02a50043c0c4c010f05bb0043c0304010f00c30391401f60d8e007d8244801f607b6007d81f4801f608f2007d8250801f60952007d815f801f60582007d814d801f60586007d8162801f608e2007d8360801f60cb6033a803bc0a4c00ef03a1003bc0ffc00ef043d003bc088c00ef0599003bc083c00ef0415003bc083400ef03eb003bc0f6c00ef0561003bc052400ef0369003bc106c00ef0445003bc15bc00ef015f003bc05b400ef03e3003bc04c400ef0555003bc16ac00ef058f003bc0ee400ef0587003bc181c0e2d007383bb801ce083a0073813c801ce0912007381ed801ce07d20073824e801ce092a00738149801ce074200738148801ce06960073815f801ce053600738376801ce09920073821b801ce0916046e8038c1b1c00e304890038c0f6c00e303e90038c11e400e304a10038c12a400e3031f0038c18c400e303330038c032c00e304710038c198400e304cb025a401560912005581498015605220055801a8015600620055813280156089a005580278015604be00558001801560d8e005581ed8015607d20055823c80156094200558254801560c96005582698015606d20055800380156002e0055803a801560e360055823880156096a005582658015600360055801580156008e0055807d801560eb2005582478015609320055825280156095a0055819c8015608fe00558213801560c8a033a8023c1ddc008f04890023c0f6c008f06b70023c0f74008f04690023c111c008f044d0023c013c008f00030023c1b1c008f00550023c09e4008f00470038c03cc00e300df0038c01c400e706310039c1d14065d) (ReplayFast.packedGroup 3 0x1381488004e0696001381ed8004e07d20013824e8004e092a001382628004e091a0013802a8004e0086001380098007e04f2001f82088007e00e6001f803a8007e0d92001f838d8007e0e42001f837880caa002700430009c0154002704890009c0a4c002703a10009c1ddc002703ff0009c0f6c002702590009c1584002702650009c11340027004f0009c097c002700030009c0fa4002704790009c1284002704a90009c0da40027043d0009c004c003f0263000fc0f74003f001f001ac1c6c006b0469001ac091c006b041b001ac11c4006b0447001ac1c84006b0485001ac0b0c006b032b001ac19340de5001383bb8004e0912001381498004e0742001381ff8004e04ca0013821e8004e0086))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1382468004e07fe00138009800d60e3e00358388800d6084e0035819d800d6090a00358210800d6082200358351800d6087a00358223800d6047a00358234800d60c62003581ee800d6003e0035803a800d60d920035800d81b62003f02bf000fc026c0535001382268004e009e0013812f8004e0006001383bb8004e0912001381498004e0742) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1381328004e089a001380278004e0006001383bb8004e0d8e001382448004e0526001381d08004e0522001381a58004e07b6001381f48004e093a0013824a8004e098a) (ReplayFast.packedGroup 0 0x4e04b2))))))
def a15 : List (Nat × Nat) := [(9,0x1e00e406002dc15e09004000fc05a020), (15,0x19c09e04801c40a201e), (34,0x7f83f41e00e406f030017c0ba05b82bc15809f), (35,0x38b85c01e00e4064830017c0bb05b82bc120080037814005a020), (56,0x7e03c01c80c803e01a80d2064), (57,0x1e00e406f833812008003700c004001e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89807d8022600ee008981fc8022602060089812f8022600060089803e80226048e00898043802260e360089839080c4a010f044d0043c0f6c010f03e90043c1274010f04950043c0a4c010f03a10043c0a44010f034b0043c01d4010f00590043c0a6c010f04c90043c1a7c0561007d8244801f6089a007d8027801f6001a007d807d801f600ee007d81fc801f60206007d8149801f60742007d83bb801f607fe007d8132801f60006007d8148801f60696007d81ed801f607d2007d824e801f6092a007d8262801f606d2007d8222801f602f2007d80b7801f602ee007d82b7801f602ae007d80aa801f607d6007d81f1801f600f6007d81e9801f6043a007d82d2801f60a46007d81cc801f6049e007d839f801f600b2007d8166801f6054a007d8187801f60ee2076a802cc113400b303db002cc0fa400b3049d002cc125400b30293002cc0e8400b30291002cc0d2c00b30075002cc018c00b304c9002cc0ac400b305df002cc01640855007781ed801de07d20077824e801de092201228009c1ddc002704890009c0a4c002703a10009c0ffc002702650009c10f40027000d0009c11340027004f0009c000c002706c70009c0da4002706a30009c106c002706150009c1a6c00270013003bc0fe400ef0179003bc05bc00ef0177003bc15bc00ef0157003bc055400ef0737003bc0fac00ef03e3003bc01ec00ef0223003bc071c00ef03d3003bc1cf400ef073f003bc169400ef045f003bc0e4c00ef043b003bc01dc00fb0391003ec03d400fb0057003ec09fc0ac900778244801de0eee00778351801de002600778001801de0526007781b4801de07420077820d801de07fe0077834d801de02f200778132801de0c2a0077821e801de02de007782b7801de02ae007781f5801de02aa007781f1801de00f600778111801de038e007781e9801de0e7e007781fc801de089a00778027801de0522007781a5801de07b6007781f4801de093a0077824a801de098a0077807d801de00ee007d8031801f6061e007d8166801f60622007d8152801f6085e007d83b5801f608de0436803dc166400f705a1003dc083c00f701d7020a401de020600778226801de009e007782ef801de02420077807d801de091200778149801de0742007781b4801de0eee007781ff801de08360077834d801de02de007782b7801de02aa007781f1801de0486007780ab801de07d6007780bb801de02f2007781fc801de0c2a00778351801de087a00778001801de05220077829d801de037200778144801de0b3200778145801de038e007781e9801de043a0077839f801de0b4a0077820a801de0726007780a1801de087600778125801de0722007782d4801de07de00778134801de00c20077803b801ee0086007b8390801ee0b8e007b801c80b5200ef06c7003bc122400ef03db003bc0fa400ef0479003bc128400ef04a9003bc0cc400ef0485003bc0cac00ef06f3003bc0cdc00ef0323003bc11c400ef04b7003bc03740d090043820a8010e04e2004380908010e020a004383638010e0912004381ed8010e07d20043823c8010e0942004382548010e0522004381a58010e00860077800e801de065200778240801de065e00778190801de097200778056801de01ba007783428170200c306c70030c122400c302930030c0e8400c302910030c0d2c00c303db0030c0fa400c3049d0030c125400c304c50030c11cc00c302af0030c0aa400c304c10030c02dc00c300dd02ee4010e09d20043821c8010e0b6a03e08009c1224002702930009c0da4002703a10009c106c002707770009c0ffc0027069b0009c1a8c0027000d0009c09940027044d0009c013c002700030009c1b1c002703db0009c0fa40027049d0009c0a440027034b0009c1584002702e90009c0bac002704910009c0a7c002704770009c0b9c002700450009c0524002704c30009c1264002702ef0009c15bc0027048b0009c1294002701b50009c11bc002704ad0009c1c0c002704370009c19fc01ed000d800180036089a000d83bb800360d8e000d8244800360526000d81d08003606d2000d81ed800360026000d833e80036001a0043838f8010e0e22004382138010e090a004383058010e003e0043803d8010e05f20043804d80a82001b00030006c0964001b00130006c0174001b06c70006c19f4001b04890006c0f6c001b02930006c0e84001b05610006c0994001b07770006c0034008703dd0021c010c00c3041d002a4010e0912004383b98010a00bb06c7002ec122400bb068d016e4010e089a004380278010e0912004381f48010e07b6004380218017600f6005d824d80176093e005d825280176091e005d8256801760eb2005d819c8017601f6005d8213801760e9e033a802ac0a4c00ab03a1002ac0da400ab0617002ac015400bb0415002ec083c00bb0135002ec16ac00bb005d0030c0e3c0875005581108015200bb03a1002ec0da400bb0555002ec154c00bb013d002ec053c07c500558149801560742005581b4801560c2e005581ed801560282005582aa8015602560055820780156073a005581cf801560b2a005583bf81612006b0489001ac0f74006b0469001ac0a4c006b03a1001ac10f4006b0031001ac086c006b022f001ac1664006b020f001ac00d40829004382268010e009e004383638010e056a0043832a80a6a006b0141001ac1554006b018d020f400c6091200318149800c607420031821e800c607ba00318234800c607b600318206800c60372003180c9800c60426003182cc800c6043e00318110800c607d60031820a800c602a2003182ac800c6075e05528006c1b1c001b00130006c19f4001b04890006c0a4c001b02910006c00c4001b044d0006c013c001b00030006c1ddc001b03a10006c0da4001b034b0006c0fa4001b03db0006c05cc001b00070006c182c001b000d001ac0bf4006b02f9001ac126c006b049f001ac0bec006b0425001ac0a84006b04a5001ac123c006b046f001ac12b4006b04c3001ac1d1c0671) (ReplayFast.packedGroup 3 0x99001ec19ac007b0671001ec08fc090d003b8226800ee07b6003b81f4800ee093a003b824a800ee0526003b81d0800ee0522003b81a5800ee00ea003b8031800ee057e003b814d800ee0992003b8158800ee0916003b801d800f6007a008b82378022e0bbe008b821b8022e00fe05c68044c0acc011300750170401de0026007783bb801de091200778149801de0742007781ff801de04ca0077821e801de001a00778226801de009e0077812f801de0006007781ed801de01f600778081801de00ee008981fc802260112008b82238022e047e008b82348022e0116008d803a8023600c6008d8162802360562008d802d8177a01170771036f4022609120089822680226009e00898006802260026))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x44d0009c013c0027025f0009c000c002706c70009c0f6c002703e90009c11e4002704a10009c12a400270013001dc01dc007700f5001dc0224007703f9001dc00ec007b02cd001ec1c6c007b0311001ec129c007b02a5001ec128c007b0771001ec0344007b0471001ec12b4007b06dd001ec1afc007b0457001ec12d4007b0339001ec030c007b) (ReplayFast.packedGroup 1 0x2707770009c1224002702930009c0e84002703ff0009c09940027043d0009c00340027))))
def a16 : List (Nat × Nat) := [(6,0xf0072030016e09004000fc05a020), (9,0xf007203781800ba05b82bc120080037014007e020), (24,0x7f83f01e00ee07203801bc0c005f02ec16e0a9), (26,0xff07803b81c80e006f030017c0bb05b82a413e08e), (33,0x2e20fc07803681b00ce06602000f0061028012007802000c004401e00a), (42,0x6941fe0de05f02ec16e0ae05602a413e08e), (44,0x6942800c0054027810003f01d80c004001c), (46,0x1e00e406702b815806f), (48,0x2f80fc078033013809004001e8078010), (61,0x1fe0fa07703b01d60de05f02dc15408b), (62,0xb883c01c80e006f03001740b7057827812008e040014007e020), (67,0x34a140088030015009e04802000a003f01d80c004000e), (68,0x1740ac04f010407e02c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x181488000606960001821e80006002600018000800760112001d81fc80076003a003b8398800ee0032003b802c800ee00ea003b8031800ee0536003b8264800ee0562003b801d8016e0072005b834f8016e047e005b803f8016e058a005b802d8177a00b306c7002cc122400b3064b002cc134c00b303db002cc0fa400b30479002cc0c4400b304a3002cc19e400b304ad002cc0cec00b30427019c400ee0eee003b8244800ee0526003b81d0800ee087a003b8363800ee07b6003b81f4800ee08f2003b8250800ee0952003b8325800ee09a6003b8160800ee057e003b8161800ee08e2003b8073800ee0cf2003b8017800ee0676003b836180b1a0073044d001cc0f6c007303e9001cc127400730495001cc0a4c007303a1001cc0a440073034b001cc01d400730059001cc1324007302b1001cc01fc0d55001983638006609120019814980066074200198148800660696001981ed8006607d20019824e80066092a0019826280066091a0019836480066057e0019814d8006601c60019800c800ea003b0489000ec1134003b000d000ec0004003b0089000ec0fe4003b0013000ec0994003b004f000ec000c003b06c7000ec0a4c003b03a1000ec0a44003b034b000ec0f6c003b03e9000ec1274003b0495000ec1314003b048d000ec192c003b0005000ec091c003b06c9000ec01f4003b070b000ec0afc003b02b1000ec0074007300e3001cc039c00730019001cc00cc07e9000580818001601f60005804380016094e0005835f80a92000300130000c1ddc000304890000c0a4c000303a10000c0ffc000302650000c10f40003044d0000c013c0003025f0000c000c000306c70000c0da4000302910000c0d2c0003064b0000c0f6c000302510000c001c000306a30000c106c000306150000c1a6c000302550000c00cc000305610000c05e40003016f0000c05dc0003056f0000c094c000301570000c0554000307370000c0fac000303e30000c0a04000302430000c01ec0003028b0000c088c000302310000c071c000303d30000c08740003053b0000c1cf40003073f0000c1694000304150000c0a240003045f0000c0934000301430000c04e4000302710000c10ec0003024b0000c0654000303910000c1634000305a90000c142c000302670000c0fbc000300050000c09a4000305650000c018c0003027f0000c00e4000300f30000c00f4000300e70000c13d4000303f50000c167c000300430000c000400ef003b003bc13540b8d004381578010e01ba02a8801ec0cbc007b00dd0190400ee0d8e003b8244800ee0522003b81a5800ee0c96003b8073800ee003a03f4801cc12240073043b001cc092c0073044d001cc013c007303db001cc0fa400730479001cc1284007304a9001cc0a44007300fb001cc040c00730121001cc177c00730061001cc00e4007705c7001dc010c00770331001dc12140077032b001dc0cdc00770323001dc11c4007704b7001dc025c00770095001dc02bc09c5) (ReplayFast.packedGroup 3 0x33b0019c1264006704270019c1294006703390256400760912001d8149800760742001d8148800760696001d81ed8007607d2001d824e80076092a001d826280076091a001d8364800760032001d801980ac2002707770009c1044002702790009c11340027004f0009c000c002704890009c0a4c002703a10009c0a440027034b0009c0f6c002703e90009c1274002704950009c13140027048d0009c01cc002700750009c1b24002702cd0009c1c6c002703110009c129c002702a50009c0c4c002706bf0009c1cec002700c30009c02640ce100018244800060526000181d0800060eee000181ff80006001a0001813280006089a00018027800060006000181ed8000607d20001824e80006092a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5810f801ea0003000d0000c11340003004f0000c097c000300030000c1ddc000306c70000c12240003064b0000c134c000302930000c0e84000302910000c0d2c000303e90000c0f6c000300010002c1074000b00890002c0fe4000b00130002c0074000b00050019c1cc4006700590019c01d4006702bf0019c131c006706790019c123c0067) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x58223800160526000581d08001607fe000581b48001608360005834d80016006a000582b08001602ca000580bc800160ade000580ab8001602aa000581f58001607c6) (ReplayFast.packedGroup 0 0x160d6e000581ee8001608d2))))))
def a17 : List (Nat × Nat) := [(0,0x3c01c80c005d02dc15e090040014007e020), (2,0xd283fc1e00e406f030017c0bb05b82d015e09f), (12,0x3c019c09e04801bc0c800f), (28,0x1a506002a013c08002800fc076030010007002200e), (30,0x1f80ce06601c40da04e), (33,0x1f80cc04801c40da010), (44,0x3c01c80ce05d01bc0c803a)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<973 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<973 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<973 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<973 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<973 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<973 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<973 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<973 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<973 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<973 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<973 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<973 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<973 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<973 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<973 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<973 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<973 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<973 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<973 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<973 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<973 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<973 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<973 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<973 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<973 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<973 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<973 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<973 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<973 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<973 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<973 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<973 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<973 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<973 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<973 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<973 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<973 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<973 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<973 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<973 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<973 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<973 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<973 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<973 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<973 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<973 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<973 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<973 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<973 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<973 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<973 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<973 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<973 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<973 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<973 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<973 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<973 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<973 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<973 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<973 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<973 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<973 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<973 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 29, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<973 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4061) : outRef i%2≠0 → outRef i/2<973 ∧ newAt (outRef i/2)=i := by
  by_cases he0_32 : i<2048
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
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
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
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
      · by_cases he40_44 : i<2816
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
            · have h := routePg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases he44_46 : i<2944
          · by_cases he44_45 : i<2880
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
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
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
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
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
      · by_cases he56_60 : i<3840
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
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
        · by_cases he60_62 : i<3968
          · by_cases he60_61 : i<3904
            · have h := routePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4061 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4061 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4061 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4061 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4061 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4061 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4061 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4061 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4061 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4061 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4061 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4061 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4061 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4061 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4061 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 13, newAt (960+i.val)<4061 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<973) : newAt i<4061 → wantedMask (newAt i)=get4 s18 i := by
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
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
