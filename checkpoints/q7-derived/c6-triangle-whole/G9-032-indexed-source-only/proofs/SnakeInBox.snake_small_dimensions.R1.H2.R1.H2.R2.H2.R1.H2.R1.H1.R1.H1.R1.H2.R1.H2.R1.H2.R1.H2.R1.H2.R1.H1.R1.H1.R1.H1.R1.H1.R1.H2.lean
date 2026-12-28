import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

namespace C6Carry
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
    let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x850d986c83631b12ff579a0a806c035c7d60d606a8f9c1a83e60698f9479a06d0490d806bc0901ae8d606ae3920288e4c09e04e1c5b06979636a1b0873c3a81d81220a1425412e073b0601a00cb033011c08821a02101680b60e503083f41680b0044021004e025 else 0x6e188cc4461103701c80e20562ef014cbb85db61a321988ac0b2398bec5f24ec22e8a2c51e42414532144b825e12e8f4449624f1e809289d224e1e7b2109e020d1cb08909482251138e5094249d0fb916c3e43c520db1098103800a285442921460860da4216367) else (if page < 3 then 0x1ef0f4c7b26181eb9858e62ceb6468e159d4ce366c322d878c2e6089a3c6103073690a0052664e32699319d226012c8950c2861336098499d020f34e08184006101019928c1820510219f43fc60e32433859aec896072fdcba41610b2858d91064b0781730c4c624 else 0x37a956cab45592ac155da4cd112a09bccec06f13ef14e4a7653d37214e8a7c6e6692b4419b450028b1b60e8e7b627b13e09ea4f727cb481a38d0f676b3919b2cb8647b1b982647634811f08ee47a23c9d7891a470345b4247fe427217194c8586513a733b1992c8e)) else (if page < 6 then (if page < 5 then 0x43fa0e06f893849d8afc5802c71620b045049964cba33d19c9904c7a33047a87a43c256d0ec1c20e187191e28ef07c23c11da8ec45f22f51780af45001d513c89b44d21910c286000e1c54e2c79238c9e4ce3479469634ada4ed2368f3449a0ecf0673b36d976c92 else 0x46face51b8b32598ac94c00601301ac3d11488958c2219620b062b0a7193969c455b26c54d0ad529694ad33e99a4cf2969536504284141d3004824a5a8f489644c228113c89aa2952a904d1f4a1347c0f851b2a5746c29494a23ba507a2a9150a075100e21106a22) else (if page < 7 then 0x5d59d2ce7a73c39d292d49ea49597293573e72e3861c40e1e70e5c0a6e936a9b85bd2d18db8b714c4262d30e9865952d996526be34b1a48d269574a8a54164e9544a9ad0d29cb214ab255529eb234a92d05680b205a799e4ce467533a19cd62cb145a11908c7cb30 else 0x8b0388136059403a0150088035c7ae41724b915c9ae517828003fe9ff0ff67fa5782bc55e4af43f42ecd70abc356cab6d5b0ada56e2dfcfa2ac75b92ea56eaba85dfadb16dab9b3c61e28f2c79a3cf9e74f3279e3d29e84f46b615da9d954fca833ad1d594e4a70))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1518a8053a29b0d686a83521a60d2867c33c19c0cd0658b14d2f696aeecf6abb73c82bd952449b5030d590148023ef9f60f847723b09d50e9273838d9bd0dce6da3649aa4d1c6553171868bd656c2aa14fca2e4962390fd47b439d1948bcc53227c12d88c041018f else 0x20bb6b9b5a3c06a5b528668d436d4b6a059eda66d28a11b48da3120b4e5b3c1cc69b367415cd356ce006da685862c21600af45752b895b8ada51826d936099e4cb22010f887043621a102480e40520190007fa3fa1fb8fd87663af1d68eac74e3a51d10e8073c2af) else (if page < 11 then 0x50892448e0cf06403181860bb05c82c807c02d0122005bb67ec6ed1f55b02d7f6eb3754f1ed7c6e99d31af0dd0397b5d5b9871d6e51c51b906dd6e31afdadadc233d3700c88dbe6b136e8b3ad5e6dc36dca64d5c6db36d49ced5925b3551b64db122b3545b60daf else 0x4ba25c56389734b92d9d6d062030e1874bb25d62eba3dd1ec994479a6444c4985453a57914295c10925e11b68d2465232118e8c245fa2ed0fa87b43a21c90dc86543121790d462d3161d44c5674f3a69cc06ec37539109e8dc46293701b78bcc6c00838a2420a269)) else (if page < 14 then (if page < 13 then 0x4f7b4c428200f2e5827065484811903c801c0a4119b5242dc85a15e216c9da0743d39f64f749fb4f8925c9244c802c241d0b0d876c33611b0480c45c2ab9a5c5fd580ae7540adbc6d136814bca6159fa98175ca3358fa8d563cba35d02e797429a54d12cf1348b3a else 0x421a73da9a9ce16435cdaacd536a83515a829d56b1b5adad2d666aeb5bcd78d713559b34d9eb6469eb4e96a26e937520c554200169834cc69c1760eb81e90680100bc87a485642f3960f717843845589db4d1a47423aa7b93e03784fd07009f6a3b52ea7f13f2a6f) else (if page < 15 then 0x2b5a3a03ba1401978b30c9eb9c485036d21e79515e8b15a8c80b1e086c478619b11a008007e72b091b7102a882e1049df047c1891bf878cc043bb238a11879053422b9e6c57c8224141f9908a24241806c8f4c1194211a19a90dcd69920993a08253229be4d0ad42 else (if page < 16 then 0xfd86d040e5f918504701005550adad582761f50ac9de82ac12706481f823c1252770570b3859b0b3a07caf03110da8c095401e232e155878e8181e31a9cafa13e0af15e48388e31800fb0aee42933191982d01f634601803f83db17907a154476715d20e4ac63d5 else 0x1bb858b2b81974cd06672c611803f415f233877c28e47b38284a4aec58e1819668cca6663310bf8fc8757190107505a1ee0f387bd07aa9f22c86d8ade817)))))
    (v >>> (13*(i%64))) &&& 8191
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
    let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x6ccb6646d8d996ccb665b32d993f33665b32d996ccb664c38d996ccb664e967eb6ccb665b327c63f53665b327e86ccb665b3223b6cc888db3244b6cc864c89a01804f8afdb32d99396b664fac7d85310b85b327f40eb3664ff612e0ab1f9c0002df1bd1138ab2716 else 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b3261e6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb6641947ec6ccb665b32d996ccb665b32d990e9b665b32d996ccb665b32d99) else (if page < 3 then 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99 else 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99)) else (if page < 6 then (if page < 5 then 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d993eab665b32d996ccb665b32d996ccb665b32d996ccb665b32d996cca6edb32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99 else 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb664c3ad996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99) else (if page < 7 then 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99 else 0x6ccb665b32d996ccb665b32d996ccb665b327d96ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99 else 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99) else (if page < 11 then 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99 else 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99)) else (if page < 14 then (if page < 13 then 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d993dd3665b32d996ccb665b32d996ccb665b32d99 else 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99) else (if page < 15 then 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb66519ed996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99 else (if page < 16 then 0x6ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99 else 0x1b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d996ccb665b32d99)))))
    (v >>> (13*(i%64))) &&& 8191
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x1880b404a00df406202d012ed01680ac04be80b4056025c405a02b012cac21b2b081ca815406a01d00b00560220056b01d80ac017ac05e02b005eb01d80bc057d80bc05600bd602d015802f580ec05a02bec05a02b005eb01780b4057780b405600bec05e02d015f103480c40532805401a00700300148098011a4052025004e901c80a404ba4062029012e20290128027901880a404bc80a404e025c4052027012fe037017809f380dc04e007ce037017809f7017809c00fb80a404e007dc05e029013c9422b25081d2819405a025a503280a404b04042019008c101080740230404201f008c1010807c0330404201f00ec7813c03e010007c03401600747813c05e01f008003e01600747013805c01e008003a01a00646c22b6c07601b005f601d00d802e3009802c00e004001900b0022b80dc02e007dc03e017003d701b806402fb806402e00788024006002000880380180088802400a002000880380180088802400a0030010004401c00c8802400a0030010004401c008b403a011006da011006802e1408a02500a803400e006002e480a402200992019008802648044012007c8044012007,0xd450d180ceb0cbd0c900c630c4d0c370bd30ba50b770b490b1c0aee0ac00a930a650a380a0b09dd0979094b091d08ef08c208950868083b080e07e007b207850758072b071506ff06d006a106730645061705e905bb055704f3048f0479044b041e03ba038c035f0331030402a0023c01d801740147011a00b60088005a002c0000) else (0x27813409600bd604f026812ed813c09a04be20690288126900c802c01400920460220022900c803401600a00490230022900c803401600a00490220022b813c08e007ce057024811e7812408e007ce04f024811eb813c092047a2846e8212fa0847e82111a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101f00e0060020fe03f01d80dff01d80dc05f0407a02d00efd01e80ec03bf407a03b016fa03b01680767612f9d02e807c03c01d80c805401a9d02e80f403e01e00ec05401a9d02e80f403e01d80c805401af204101c80a6080e4052019f203901b8067c80e406e029e406e02900cf902080e406f0407203700cc101c80dc05337097ff03b80fc06f3605b01d807c03801b809802ddc06e033013ee033013805fb80fc06e033e406e02700bf2037019805f901b80cc04ff80e406e033b301b80d4067c4082031008f102080c405f0406202f008f101880bc053c406202f016cbc23f2f088cb815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b815c06e01f00bc0540260076d016809401bb407a02d012fa02d0128037680c405a025,0xde20db40d860d580d2a0cc60c620bfe0bd00ba20b740b460b180b020aec0ad60ac00a5c09f8099409660939090b08dd08af0882086c080807a40740071206e406b60688065b062d05ff05d105bb058d052904fb04ce04a004730446041903ec03bd038f03610333030502d702c102ab024701e3017f011b00b70089005b002e0000)) else (if page < 3 then (0xb503a80f406e03601ac09402ae206902480a7c81c40d2029f20710348127881a40ce029e20690338127c81c40d2067b3853ece12fb303980ec06e034019c08c026b0853ec214db08526c212fb08476c2119b08446c00e004001840bc05c02c0142c00e004001840bc05c0280082c00e004001840bc0580280082040c205d02cd701b807c02e81680a804c00e6102e813403bf40c205d026fd02e816c09b840ba05b026d6c29f5a06d01e80bc05c02d8128035e40c205900ce102c8124033e40c2059024f902c815c093e40c205902be102c815c093570a7d581ac07602f01600ae04600b4081c40c2051e2061028804788144092011e206102881278814409a011e206102881378814409a049e205102780470814409e011e2061028813e8813c092011e205102781278814409e04da785369e149a784be9e111a7842e9c0ce03701780a004f025011a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003a9a12fe206d0288136980cc03601700a004d02500336817409a045d605b027812f5816c09a04b,0xca80c440c160be80bba0b8c0b5e0b300b1a0b040aa00a8a0a740a5e0a480a320a1c0a0609a2093e08da08ab0847081907eb07bd078f0779071506e706b9068b065d062f060105eb05870558052a04fc04ce04a004720444041603e803ba038c035e0330031a030402ee02d802c2025e01fa01960132011c00ee008a005c002e0000) else (0x2fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fafa171be8586f80fc04001f40f406c02e00f2040fa07502ec081f40ea06dfa07b0368176040fe07d03dfb035816c077fc0f605b01dff03d81ac077fc0f606b02dfd03d816c077fc0fa07b01dff03e81ec0b7790b8de42c3790a4de01f008003c81d80d005801c4081e40ea0398103c81d40b30207903a81a6040f207703aff03b815c06ffc0ee06701bf903b815c06fe40ee06701bff03c81dc06f710b5dc42cf710b0dc429f710a6dc42937109ddc425f71094dc42237004001c40dc06c03401400617007802000e206e03601a00a17007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e0340140061e208103881b7881b40d2031fe07103780bff81c40de04fb68576d80ec03e01b40d406402600b3881b409a02dfa07103680b7e81c40da04de206d03580b7881b40d604dfa07103681aed614fb58506d612f,0xcea0c860c220bbe0b5a0af60a920a7c0a660a0209d309a409760947091908eb08bd088f08610833080507ef07d907c3075f0730070106d206a306750647061905eb05bd05a70591057b0565054f05390523050d04f704e1047d041903b5035102ed0289025a022c01fe01d001ba0156012800fa00cc009e00700042002c00160000))) else (if page < 6 then (if page < 5 then (0x15e0a9053821f901680ac0540294144084e5054829404b4209f04c82468413e09d048df028013e09a04b023803dbc0a004f826812c08e00f6f02f814009f04d023803dbc0be050027c12c08e00f6f02f813e09a04b023803db80bc050027413408c00e5f82ec13e09bdb05d827c137b609f04d822eec13e09b045ed827c13a09bbb04f82741373e09d04d822f601700a004c8258110018d704f825c10fae09904b821f5c13e09904bcf826412e087b0050024411c08c0440043401400910470230110010d0058028012208e04400434419a091046d882b412208dcc056027011a08a04200333415a091046e6827412208dad04e824411b9a091046822eb412208d045ce824411a08bca055026811c08c045802b44192091044d402601200890430210011920a9048822724132091044d48264122089c904c822410f92091044821ea4122089043e3029812c08e044021c00d020790388186040fa071030c081f40f20718103f81e40c30207f03c81c6040fe07d030c081fc0fa071bf85f6fe179bf85c6fe16bbf859efe161bf856efe14fbf8536fe149bf84eefe12f,0xcdd0cae0c580c290bfa0bcb0b750b1f0ac90a730a1d09c709980969093a090b08dc08ad087e082807f907ca079b076c071606c0066a063b060c05b605870558052904fa04cb049c0446041703c1039203630334030502d602a70251022201f301c4019501660137010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x1b60cf065822fac1b60cf065e7833419608beb0678334197b60cf066832f841b20d1064f403401920c60620220091d00d806483181880880247403601a00c90620220091a20cf064831f9c19e0c7043eb833c18e087e706b833c18f9e0c9063821f5c19e0c9063f283341920c5fe06002fc1740b605700fbfc17e0af04fff82fc17609fbf05d82bc13ffe0bf05d82dff417a0bb04efe82f41760adff07d82fc177f40be05e02ec15409a01d7d02f01760b20550268075f60bb059826eec1660ab04ddf82ec16609bbf05d82cc1577e0bd05d82cf001720b605a02a0130038f806002e416c0b405400e3e01800b905b02d0130038f905c82a4133e00c005882b81580a80187882c415e091f105882bc1537c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805ddc0be05782a814c08e0175f82c415e0a7bf05882bc157d80bc05802b415408c0165e82b414a08dbd05882b414b5a0ab0528237a81740ac055828811402aeb05782ac117d60bb05782aeec15e0ab045f582bc15a0abbb05782b4157d00b805802a414c0880147482e41520a5b90548294113520a70528226c41520a7052d882bc1520a7e605b02a014e0a2043009b9c15e0a7043f382bc1520a7,0xea50e760e470e180de90dba0d8b0d350cdf0c890c5a0c2b0bfc0bcd0b9e0b6f0b400aea0abb0a8c0a5d0a2e09ff09d009a1094b08f508c6089708680839080a07b4075e070806d906830654062505cf0579052304cd04770448041903c303940365033602e002b102820253022401f5019f01700141011200e300b4005e002f0000)) else (if page < 7 then (0xfd07883b41d7f40ee07603ac1940aa0357c03c01d20e607203200d1f00f007483981c80a80347c03a41cc0e406402a00d1f20e906482a7e41e20e9054f4839c1920a9f9074839c193e20e907382a7e41e20e9073fb03b81d00e706302980cdc20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182020fd0708377f41c20dd04ef0837419a09de106e836c13bfa0e106e836f841ba0db066fd03781b80db06502680b50107c83841b3f20d90648267e41c20d904cf08364192099d906b8324133f20d906b8327e41c20d906bf083641ae0c9f606f03601ae0c604b015bc01c00d10670330190050f006883381980c80480143c01c00d10660320120050f10708344123e20d10648247841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066e88334192091e10688334193e20d10678247841a20cf048e8833c192091e1068833c193a20cf0668247c41a20cf066f0834419e0cdd10678334193e20ef068833fb81bc0d0067832818c04ede068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04eef067832c18fa20cf065831f841ba0d1066f603701a00cd0650310099d80dc068033418808c02668833c19a0cb,0xef80ec90e730e1d0dc70d710d420d130ce40cb50c860c570c010bab0b540afd0aa60a760a470a1809e909ba098b0935090508d608a708780849081a07eb07bc0766071006ba06640635060605d705a80579054a051b04ec04bd048e045f0430040103d203a303740345031602c0026a021401be01680139010a00db0085002f0000) else (0x11a00d8b005c480261c00f0107f03f01f00f00600202020fe07e03c01c00c00404041fc0f807803801800808083f01f00f007003001010107c83c41c30107e83c41c30107e83e41c30107f83c41c30107f83e41c30107f83f41c30107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1de0bfff07d83bc17f0107f83bc17f0107f83dc17f0007e83e81d80dc05e01f2020fd07a83b7f41f60f506ec041fe0fd07dff83ec1b60bbff07d83ac177fa0fb06d82eff41f60eb05dff83f41f60bbff07e83ec1b70007c83d81d00d805c01e3e41ea0d905cfc83d41d20d98083e41ea0e9f907b83d41b3f20f707a83a6020ff07c83dffc1ee0e706bff83e41ee0d7fd07c83d41cb0007883b81d80e805801c2000f107703a01a00b00387883441620718083c41620718083c41a2071f107683440e3e20ef05881c7c41de0d1038c041e20ef038f883bc1d2071f107783b40e3e20ef0768346020ff07883bfc01de0ea073033815c06ef1077833c15ffe0f107782bff01e00ed075039019806cfc07683a81c80cc05601b3f41e20ed056f883b41d60ad,0xde50dd00dbb0da60d910d3a0ce30c8c0c350c050bd50ba50b750b450b150ae50a8e0a3709e009890933090408d508a50875081e07ee07bf078f07600731070206d306a40675061e05ef05c0059005610532050204d304a40475041e03c7039803680338030902da02ab027b024c021d01ee01be01680139010a00b4005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x5b027806c01eae04f00b803d5809e016007aa013c02800f7e02400f8010f004801c0021c009003000433012004c008640240090010b604800d80215c0900170042b012002c0085402400500109e0480078021800850207d03641a5e006c8349f507a7d40e9f10787c40e1c10606cc165b3019694149a5012404103fe07ffb03dfc81e7dc0efde06fed036f581afa40d3ce067e1030ee81776c0b7b2059d702be881473c09f9a04dcb025e481271c08f7e03fbd01edd80eee407362031af017d580aea40534e027a1010cf807e7403b3601b9900ccb805e440231e00f,0x6df06b006810652062305f405c5059605670538050904da04ab047c044d042b040803e503cf03b903a3038d03770361034b0335031f030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x11602b0059798ba7790ba31402a0051748b7a223ba05bb111c440a20115bc2d3887ede16a6dd169e1e04f007ad41656d3164e1c04e0072ca1606c915fe1804c0062b515544235a0aab080240021550a7e20baa854182811400aa8052b103d3e295c0c08600352a102ff03000fc040fc06001f0081f00c003c0103c01800700207003000c0040c002a81033018004c020640300090040c005d0100075f00b603c00dbc016c07001b5b015406d800b602000dbc015c0700177002b80c002ec8057012005d800ae02000bad815c0360177c02b00f002cf005601c0059c00ac03000b2b00aa02ccc0560130059900ac02400b3001580400165b02b006c02cae05600b8059f00a803c00a3c01500700147002a00c0028a802a80a33015004c0146402a0090028c005401000516c0a801b00a2b015002c0147802780e001e,0x9d909b5099d09850961093c091708f308ce08b6089e087a0862084a0826080e07f607d207ad07950771074c0734071006eb06d306af069706680639060a05db05ac058a055b052c04fd04ce049f047d044e041f03f003c1039203630334030502d602b402850256022701f801c9019a016b013c011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x46813405a00f007003600ab202100cf202100cd601b005cb007802eb007802f600f005cb006802eb006802fc01a00b8e00f003c7004801fc0120079f81fc07ef2477f9f01f807cefc76b9e01f0078ed4755139f563a089c7ab1d0faa1d067007801c3a11cb44d7d08e5f3503a80d5cb8e32267e587199981cc066e30703132f16381cc80e4032702377cc00e00306ee36dcb40da02d6da363cac0d602b6c63588957581a764e067013b4e1a264c06601334419d72f1924483978c97200300081928c6a23bc94637c906358e817403ac6c62111be36311e34310c6c0b601b62230688d63405a00d30717e445f838bf7830bf31702b805d7e8bca22dbf45e7bf05e5,0x80707b0078f076f074f072e070e06ef06ce06ae0690066f064e0630060c05f405d005b80594056f054a0532051a04f604d104b90495047004580434040f03f703d303bb0397037f035b0343031f02fa02e202be02a60282026a0245022d020901e401cc01b40190016b0153013b011700f200ce00a9009100790055003000180000) else (0xf706b825f5c18e097f706b831f7c1ae097d906b825fdc1b20d7db06bf5036819c0cc065812ba819c0cc0658228095d40da066032c11404ae606b03381900c70237303581900c7043011b981ac0ce063821808dba09d046de827411bba09d04dce826c11b4209d04ded02e813809b045006b64172099d904c8226e41320979904b822684132097d605b026012e08600b4e82672c15608bcb04d822f2c11e08bab047822e6c11e08bab046822e6c11a08b8f046822f1c12e087a704b821f1c11e087a7047821e5c11e087a7044821e5c1120878f044821e2c10fec0d604bde06b025fb03781af681ac097ec0da06bde06d035ef034819f6819404ba40ca025d6065be05b00dfb02f816ef816c097ec0ba05bbe05d02ddf02b811ef81640afe807401b7404201d8403a00df403a01b,0x96c094a0928090608e408c208a0088b084207f907b00767071e06d506b30691066f064d062b05e205c0059e057c055a053804ef04da04b80496047404520430040e03ec03ca03a8038603640342032002fe02dc02ba02a50284026302420221020001df01be019d017c016801470126010500e400c300a200810061004000200000))) else (if page < 14 then (if page < 13 then (0x7883bc1c80af0517d03801b2a703380e406e02f01500a004f026812404400e810088014006a203100c805402601161808c016007002000d0054900c803401600a004a0228101091402a00d0038018a601ec0d805b028013c09a00ce406a033019004400a0034680b403a00e006c0156a0afe01c00c6222bf888f3815c09e048023c01dcc0b6057029c144086be05b028013e09a04c023810c01ee6067032018e086d980ec06f4806401e40d0057028013c0920089c80e5f80fb075036817407af807b83981ac0b603b7503981c80a2ba05b02d01660a2b605a02cc144032f881b4063a501ad380dc05e028013c094007be050027c1340960476b02d813009704379313ff7f13ef6b13cf57139d1022810c084da05d027013608ad282d7e01a4e8068033c1920c4048821c091d00d8068032418c0c4e006c81cbc0051e7432fd802b5d7e2b4f5832c157f60eb055fd83ac197de0eb055fd83bc1d7ce0c7053fb839c18fde0e7053f7839c18fee0ef073fb83a41cfde0e9073f5839fec1b609bdb065826fec1b60cbdf06d826f741b60cb,0xc7f0c430c200b880b580b0e0ab70a600a490a0c09a80953090908d708b20869082007b00774075106e006c906800637060805cc0590056d0557050004b7047b0463044b0433041b03ec03b0039a0384032102d802b5029f0287026f02570235021301f101cf01ad018b016901470125010300e100bf00aa00880066004400220000) else (0x3f41c20dd06c82d0109c20df04fe20111ef833c13f0007f83b817c0a004f823803dbbc4c383045f7e045b7904536e843f69843b00070837819a0c905064b120e9d127e89126e75124e2311bec712bec702d015b6d896e5402a7c03641ac0c804c0163e01c00d906b02600b1b40d6b24219ad0211ff06f833f801ba0da06602700b9f80dd06d033013805cb404e0260109f80f807a8390169c0039c681a5c1e1f0e0008eaa00bc02200fa082d815c07102080d804001f008d5409702b80dc03e01800bc01c00d004f082d014209f042554005001aaa14ac09e011007d5429584b80dc03e01b80c005e02a008f4238182d014a0a204201a80cc02d9901c80b4052828810802de84719035019a5c0ae038819c07c03701800bc055f507e83e7e01cc08003c81b80d0067030815c09e0380137c03dc1cc0d605b4d426603f81c40df3509980fe06f027cd42660b803c010007f038814009a0490185c01e008003f81c40d605002680c3bc1c80cf057828bfc1de0e4057828b971c0c1cc0e403c81c40d2025ff077839019e0a2d005802a414009f048821c0217804001e40ec0680308124071a505682a7681980cb055ff83c41de0e40517883bc1c80cf0516941ca0ad,0xe060dbd0d9b0d830d610cfd0ce50ccd0cb50c9d0c850c6d0c230c0b0bf30bdb0bc30bab0b930b6e0b560b3f0af60aad0a980a800a680a4609fd09b4098509490933091c090408ee08bc084b07cb078f076a072b06ab063805e005ae053d051a04830447040903cb033f02ce0292025601f001b4015100ed00ca009b005f00230000)) else (if page < 15 then (0x30016c0ae03f80ff5c17c0a2050027c12e08e046e7024010007f038818409e03e01800bc040011d8e11104001b80c205e028013c04000ed8c0ae017008bdc1ae0be050027c13401e9f04b40f4076037c17806102e813711088c34a0e5d283781b60be050027c11d4e06701b80bc0500278118017f0077039017c0b0057823bf81c00c004081c7781ac0a004f826813008e043007b781b209f04d026411c01eafe229111e402a013008904302131102a00519a0b4051028012208d0448210021a501680a66612605c01e00ef06f033c1940ad051028012208404001c40a20300148042d300700319c086037017809e04d024809802c00e004001e9006802c014009200f003f4238b83940d4066b4c55408801c40a0029010004401dbb8d63698ad014c088033012006c028013c09a04901800b401de20e405a02c414a0a204882136395a049c0f106b034413007603581840b004d02480e005e02d00c805a000fd07883b81c80d005802881080708601f20e105c028012c08800c55402780bc01f5501cc0ae05401d80dc068033813c08c03e01c00c005e02901355405702a00dc06802480f807003001780a404c0119201d00d80630310110048ef07382e01600a904400a3a11c640e206f017f2033018a084b802000e206e0360134092030014cf817c07e02000fe06c02e00f00775fc15c02e8003fc1fa0f4078837817c0bc05d81c7dc1ae0be05d028013e09c04b022803d4409f048823c109bc0be051028013e0960488213661a507e83e81d80dc05e02d00f9c80c80628212bf88b4446018a204f82741360970426802c01440a004f82441180840086941e2071a00440180080028010407c030010006402200ee106e836419a0b40426c703f817c09f88845a223e807039903801b2cf051027c11e084ff06f827ebc14409f0478212bf8330099b1c0fe06102fec7030817c09f88844621f,0x159e156214ff146813e813b6136012ee12bc1265120111aa116e10fe10a81083103a10150fa50f820e8e0e690dd20d7b0d3c0cc90cb10bfd0b9a0ab20a3409cf099d08cf082807d0077a073b070c069b062906040586050904cd046a03f903ca0398034f02df02bc022401db01a90184016c0148010c00ea00ae0089005700250000) else (if page < 16 then (0x1dc0de06002380a204e0200047901a00b405782941440a0048823810801098049c24c12403b814408e04201c40a2011d283841a00cd06482c41520a20488238108048d8e5a613e05802020ff07883800c205e0280082d3155022009002800c004001b008803ad305801c00c004001780a004001000340137e08083c41c20c0037017808003ef0067030015c06e02f014008003e0076220e003fc1de0cfd28440180090028010006002000762211600c405e011e8471931115504581a509702b80dc03e01800bc01d0007883b81a00c90580288108070aa812e05701b809603e01b80c005e00eb4c55408802400a0049018008002200ed8e5a612608181dc0de057027812008f03881b807c02f016807c02200bb4c554024804401a009aa852b097047815c09e03700dc066030017808003e01100755408f82b812006e02800f806002f010004401dd08e326c70bf03f810007f037017807c0379703c01800ae02000f801d320694180040c005b8103a11c5cd8e5540a7039419c06e02f014009e00ed283c41dc0e405f02d015e0a20470213ea0c004081fc0c2040d8e5a613e09e03ea1780b005681c008003f81840a004f0268124052021d005a02c015a0a2050024411c0840086c72d305801c008003081780a00490104041fe0f507883901696980c2021008f8838419e0b4051024411c084038813ba11c64d8e17107f02000fe06e028013c07d70078034418009104001fc0dc05002000c0053a00b405782b41440a0048823810970078030015a0a004f824410007f028010005e0299304900ff072033c14408e04201c40a3c20de06803001680a004081fc0e2040d8e5a62aa087823c09e02f00f804000ed8e12f07f02000fe06e02f014009e03e0075c01e00ea068830017c08003f81ec0dc06c0358102660fa85c02d40f007083441800b404881b80d2050027810005e02dd005482941400910470232350b003f81c00c0038814009a04001045820a048823407602f015fd418008103881840817007802000e206e034014005bdc0de068033c14409b047021009d8006f027810005fd08e326c72aa053819c06e02f014009e00ef00600100062011e8471903881bc09f698aa8110048014006002900e804401c008ff06002d013e05102781000238884c82230d280a76381840be01fa403841b20c004c817c0a004001480472518343800b4fe07803bc19c0ae0377082f816809f04d025810801ef107202d01620af0528288109800b603f81c008003fb803c010007103701b00a0029,0x1cd11c6e1be41b581ac01a2619a6191918a8182b17ec177b173c1695162415a41524143c13f0132f1295120811b11180115e10c410460ffc0f140e970e170dcd0d9b0d1e0c910bf90b890ae40a6509e8096808db0836075c07060687062f05e50581051104d50448040c03cd034002dd029e026c01ee01bc0173011000ad00640000) else (0x70336395503801a5067030012006e02f014009e040018008001dfe0ee070830015c09002077030015c0900270103fc1e20ee06782ec16c0b3051027c10807102777034019e0be05b028813e0840277883b81c20cf05a028813e0840277803b81800ae0480102cc07603701a00ce04f02480dc05fe00c005d02b80fa04f026810007c011f006002b80fe050027810001d888b4c56811604bc1e00cc04801c40dc06c027813409202f8083fc1e00c0057013c080021008f4238c95502cc12e03c81d80e204f01800bc05a02b013003ba11c642e00f004001f40f207103701400610007083781a00c905a0280108060e847192aa05c02981100780330120071037014009a04901800b402200eff07703781800be05d82040e2061020600278081b1cb4c16007002000c205e0280134041800b50207883b81bc0cf064828811c0840277703781a00cf066828811c08402777037819e0c9051024411c08402771911a83f81c00c003881780a004d02000f80410007e83b01b80bf05d82cc0f9e00ef07683901980ac03643814c07e83841ba0cc036014009a04a010dc02d410007f83c01dc0de0600280122060028013c09a04902000ec06002de405a02c415e0a50510244109f50a404001e00e106f03201800a0028011808003d01d80b4023f50a605202000f007083781980c0050017c0a004a02000e4052011a603300e205c028013409402d008f2033c1960c705382881090107f83d41c80e105a74238c9b1cc445a62aa08b043c1a505702780dc06101f00c005fa00c905a02c01440a00488238108010f1077830012208e0288138081c80d005a02c014a0a2050024411c084,0x12ff123111db119210fb108b101b0fd20f610ee40e810dc00d4f0c8e0c010b900aa80a2b0a090989096708f708870817077d071906c30637054404e10415033c02cb0275022b015d00e0007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1062 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask : Nat → Nat := fun i : Nat => if i<3548 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x80000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000002000000000000000000000000000000000000000000000000000004001000000000001000000004000400180010001000100004000
noncomputable def wantedMask : Nat → Nat := fun i : Nat => (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3549 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3549 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3549 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3549 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3549 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3549 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3549 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3549 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3549 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3549 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3549 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3549 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3549 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3549 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3549 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3549 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 38, refAt (1024+i.val)<3549 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1062) : refAt i<3549 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<3549, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1062) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3549, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1062
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b0174c105c05d306c10174c195c05d307110174c155405d3055b0174c18f405d3063b0174c155c05d3054f0174c0ebc05d3055d0174c0ba407c706d101f1c1a1c07c703ad01f1c17d407c702ab01f1c1a4407c7041101f1c0a2407c7037901f1c0a1407c705b1017840ba6084a02e9820680ba6086602e982f980ba604ce02e9817f80ba60db602e9834f80ba604da02e9831c80ba6027e02e9830780ba60ba202e982d780ba60da602f08023c20a4008f02dd0023c1154008f062b0023c118c008f08250023c1c24008f03e90023c1304008f05690023c1b04008f06570023c18ec008f05570023c153c008f06bb0023c13cc008f06fb0023c1454008f051d0023c148c008f05270023c18a4008f05290023c14b4008f05310023c1d34008f053f0023c1164008f06330023c1f4c008f05450023c152c008f06e70023c147c008f05170023c1dc4008f076b0023c113c008f070b0023c1124008f04170023c1f44008f04b10023c19c4008f04cb0023c1994008f06250023c136c008f04d50023c1344008f06170023c0f8c008f03af0023c0f64008f04470023c1d2c008f06d10023c1954008f02e90023c0b9c008f06210023c1334008f05470023c0aac008f004703bdc0a240509074b820681d2e0be6074b83b781d2e0c12074b813681d2e0ba2074b82dd8190a0c2f0449030bc0fc40c2f03c9030bc0f640c2f05fb030bc185c0d3d06378206818de04e206378137818de0ede063782e4818de0e3e0636812bc103404af0271012bc09bc04af076f012bc097c04af0263012bc1b4404af06c5012bc095c0c710569822c815a60c6605698261815a6105205698385815a6104a056983e8815a608aa05698315815a60f4605698415815a608c2056983278114a063304c1018cc11540633062b018cc1aec063304f3018cc148c063306e7018cc20940633078b018cc142406330501018cc13ec063304f5018cc13b4063304bf018cc1b5c063306fb018cc14540633051d018cc149c06330629018cc14a40633052d018cc14c406330533018cc1b8c063307c5018cc209c063304bb018cc0c640a5503e9838580fa6081a03e9835980fa60dee03e9813880fa604de03e981f4815a60e3e0569822c815a60d8a05698319815a604aa056983b781b42021b04550086c18ac021b06bb0086c13cc021b05230086c1b9c021b051f0086c145c021b06650086c1894021b06cd0086c1364021b08250086c1e2c021b05090086c1404021b04fb0086c13d4021b04ed0086c1f44021b04bf0086c1b5c021b06fb0086c1454021b051d0086c149c021b06290086c14a4021b052d0086c14c4021b05330086c136c021b07130086c12a4021b06b90086c1fa4021b083f0086c211c021b042b0086c1e74021b010d02b4c13240ad3077f02b4c1c540ad3019d02b4c13040ad307c102b4c049c0ad3084b02b4c18cc0ad3045702b4c1da40ef5019d825f806760dae019d822a806760c56019d835d8067609e6019d837d806760a2a019d828e806760a46019d8293806760c52019d8294806760a5a019d8298806760a66019d8264806760e2a019d83e8806760efe019d8254806760f3a019d8215806760dce019d828f806760a2e019d8389806760cca019d8312806760d9a019d826c806760fd2019d826d806760d72019d841480676104a019d83c5806760a12019d82808067609f6019d827a8067609da019d8375806760962019d8231806760d82019d8359806760dfa019d82b4806760ae2019d83198067608be019d822b8067608a2019d8229806760c9e019d8087806760896019d80ce81d2e0432074b83d981d2e098e074b819981d2e065a074b81ce81d2e0976074b825e81d2e0cf6074b808e81d2e022e074b808c81d2e0412074b83a581f86011607e183f181f8609fe07e1805781f8605a607e180fa81f86088e07e183f081f9e102e03ce8087c1c54021f042b0087c1ebc021f008b0087c1f8c021f00af0087c043c0fcf020900fb415c60952057183ce815c608560571822a815c60c560571835d815c609e60571837d815c60a2a0571828e815c60a4605718293815c60c5205718294815c60a5a05718298815c60e9a0571829f815c6097e0571836b815c60a6605718373815c60a3e0571828b815c60cca05718312815c609b605718389815c60d820571832b815c60c76057182ab815c60fa6057182a2815c60f360571808c81f9a0ad3082902b4c1bf40ad3046302b4c20940ad306b302b4c10dc0ad304a902b4c1e740ad3052302b4c1b9c0ad3051f02b4c145c0ad3045502b4c18ac0ad306bb02b4c13cc0ad3071302b4c1fa40ad3066502b4c18940ad304db02b4c1ae40ad306fb02b4c14540ad3051d02b4c149c0ad3062902b4c14a40ad3052d02b4c14c40ad3074d02b4c14fc0ad306c102b4c195c0ad3063b02b4c155c0ad3042d02b4c04a40ad3012302b4c115c0ad304bb02b4c18cc0ad3082f02b4c1f4c0ad307f102b4c15140ad3020103f3404360952010d8423804360f3a010d8215804360a46010d8373804360a3e010d828b8043608aa010d8315804360d76010d8279804360e26010d8332804360c4a010d83668043609b2010d83f48043609b6010d835c804361052010d8412804360f16010d8284804360a02010d827d8043609ea010d8276804360fa2010d825f804360dae010d837d804360a2a010d828e804360a4e010d8314804360a52010d8296804360a62010d8299804360e16010d83c9804361092010d8260804360f82010d8381804361096010d83198043608be010d822b8043608a6010d83278043605b6010d8415804360ef2010d800880436001e010d83f98043602d6010d8086815a6021e056982b4815c60ae206b08425c10ac109704550425c18ac109706bb0425c13cc109706fb0425c14541097051d0425c148c109705270425c18a4109705290425c14b4109705310425c1d341097053f0425c12fc109706d70425c14cc109706e70425c147c109705170425c1994109706250425c136c1095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x470174c1abc05d307970174c1c0c1095004782918011e0dce0047828f8011e0a2e0047822a8011e0c560047835d8011e09e60047822c8011e0c66004783b88011e021a004784148011e05ba004783858011e0892004782318011e0e12004783e88011e0df60047828a8011e0a3a004782938011e0c52004782948011e0a5a004783728011e0a5e0047802380ba607b602e981ee80ba6046a02e9818680ba60bf602e983a581b42046b061f011ac1814046b0651011ac0eb40da10047822a8011e0c56004782318011e0fa2004784148011e021a0047816e8011e0d76004782798011e0df60047828a8011e0a3a004782918011e0a4e004783148011e0a52004782968011e0dca004782978011e1086004784128011e0e12004781f48011e0982004782b48011e0dce0047828f8011e0a2e0047822c8011e0c66004783b88011e0e16004782248011e046a004781808011e061a0047830b8011e008e02e981d780ba607b202e981e380ba6078a02e9836880ba605ce0650811ac1154046b062b011ac118c046b07d1011ac20a4046b010d011ac0b74046b06bb011ac13cc046b06fb011ac1454046b051d011ac148c046b0527011ac18a4046b0529011ac14b4046b06e5011ac14bc046b0843011ac1b9c046b051f011ac145c046b0459011ac18cc046b0771011ac1b84046b06e3011ac14c4046b074d011ac1bd4046b0665011ac1894046b06cd011ac1364046b0709011ac130c046b07fb011ac2094046b03e9011ac1304046b070b011ac1124046b06c1011ac195c046b053f011ac1c44046b0555011ac156c046b063d011ac12fc046b06d7011ac14cc046b033b011ac1cd4046b02ed011ac0c34046b02350174c18dc05d302e901a3c0f64068f044701a3c0f24068f061f01a3c18140ca902e9838580ba6081a02e981d780ba60aba02e9817480d1e0da2034782ff80d1e04da0347820480d1e0bba034782e48176a05d304250174c103405d304330174c17cc05d306070174c0bfc05d306db0174c1a7c05d3026d0174c18e405d3013f0174c183c05d305d10174c16bc05d306d30178408d6084e02358212808d608c602358291808d60dce0235828f808d60a2e0235822a808d60c560235835d808d609e60235822c808d60c66023583b8808d60e6a02358086808d610520235816e808d6104a02358384808d607d202358260808d60ad2023583b5808d6089e02358261808d60e1602358224808d6082e023583e8808d60df60235828a808d60a3a02358293808d60c5202358294808d60a5a02358298808d60e9a0235829f808d6097e0235836b808d60a660235812b808d605d2023581ec808d6078e023581e2808d6079202358368808d60d0e02358328808d60bda023581f8808d6085e023581a3808d60556023581b7808d60b56023581a0808d6051202358178808d60ba2023581fd808d205d304250174c1cd405d304590174c18ac05d307090174c0b7405d3076b0174c18cc05d3044f0174c113405d3) (ReplayFast.packedGroup 3 0x8f04550023c18ac008f06bb0023c13cc008f05230023c1b9c008f08250023c1e2c008f05090023c1404008f04fb0023c13d4008f04ed0023c147c008f05170023c1994008f06250023c1b34008f04d90023c118c008f08290023c0434008f07090023c0b74008f03e90023c1304008f07c10023c1bec008f05150023c1474008f05270023c18a4008f05290023c14b4008f05310023c1d34008f06f50023c14fc008f04bf0023c1b5c008f05330023c136c008f06e50023c1b8c008f06e10023c19c4008f04cb0023c1b04008f06570023c18ec008f05570023c1164008f04c30023c1e64008f06330023c1fec008f07d30023c1514008f))))
def a0 : List (Nat × Nat) := [(35,0x1fe0f00770300120040), (134,0xee06002b8120040), (135,0x1b1caa80fe05702000fe06e028013c07c03701980c005e00e), (206,0x7f03c41c20c0057024009e040), (282,0x1fe0fb07b83901960a2), (299,0x34a0de05f02ec1680a2050027c11c084), (396,0x2c00e0068833c18008002f0140080020), (500,0xff077038417c0b4051027c11c084), (696,0x34a0c005701780a004f02000f806000e), (779,0x8083fc1f00f007703801bc0c706002f816c080), (795,0x34a0de06582f81740a2050027c11c084), (933,0x1a507d83781b60c705f02d813e08e), (1061,0x69418009003701780a004f02000c004000e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63825e8018e086e006383e88018e0c9e006382298018e0cfa0063822e8018e0dce006382908018e0a360063837c8018e0d820063832b8018e0c76006382ab8018e0a62006383a68018e0a7e0063822c8018e0c66006383e98018e0a8a006382a48018e0aa2006382a78018e0a960063828f8018e0a2e006383b88018e0dc2006383718018e0dea006382618018e0ff6006383cc8018e0992006382068018e0962006383888018e0aaa006382ad8018e0c7a0063825f8018e0dae006382998018e0866006382f98018e0db6006380e38018e054e006381868018e0196006382638018e0d46006381ab8018e0aba006380318050606ca014180a0809960c12026583b281b520197069d0065c0864019701db0065c1a640197021300fe4018e0846006383e88018e0962006382648018e097e0063836b8018e08aa006383158018e0d76006382798018e0df60063828a8018e0a3a006382918018e0a4e006383148018e0a52006382968018e0a62006382998018e08660063836d8018e038e006382f98018e0976006382318018e104a006384148018e0d660063821b8018e0c9e006382298018e0cfa0063822e8018e0dce006382908018e0a360063837c8018e0986006383608018e0cae0063831d8018e0aae006382a78018e0e9a0063829f8018e08b2006383198018e0fa6006382a28018e0a96006382a48018e0aa20063834e8018e0a3e0063828b8018e0ee2006383cc8018e0e22006382aa8018e0ab60063831e8018e0ce2006382658018e099e006383328018e0c4a0063826d8018e09ae006382ae8018e0d860063810e8018e02f2006380a08018e06ae0063834c8018e06ca006381a98018e03ae006380d98018e0362006380dd8018e04260063836a8018e0812006381328018e03a2006383eb8018e03fa006383c68018e0c72006382698018e03c2006383af8018e05d6006383538018e0d12006380b68018e0932006380528018e1022006380318032a054f05f30153c0c84054f04370153c1be4054f040d0153c0c24054f06070153c0bfc054f02fd0153c1804054f02730153c18e4054f06510153c0d94054f05b90153c094c054f04390153c10c4054f06d50153c0ecc054f03b701b4406f608aa01bd83e8806f6104a01bd8315806f6105201bd816c806f60c9e01bd8229806f60cfa01bd8225806f6037a02a781fa80a9e0d4603f280dec112c037b045500dec1f44037b082500dec18ac037b082900dec0b64037b064f00dec114c037b067d00dec1174037b06bb00dec13cc037b06fb00dec1454037b052300dec1b9c037b052100dec146c037b042100dec1474037b052700dec18a4037b052900dec14b4037b06e500dec14bc037b04c300dec1b04037b065700dec18ec037b055700dec153c037b053100dec1d34037b053f00dec1164037b063300dec1f4c037b054500dec152c037b04c900dec1524037b055100dec1a74037b051f00dec145c037b077100dec118c037b06e100dec1b8c037b06f500dec1c24037b07fb00dec1e64037b04b100dec1c44037b055500dec156c037b055f00dec18fc037b04bf00dec1b5c037b053300dec14dc037b06d900dec1c4c037b06b300dec0b2c037b031b00dec0c84037b04bd00dec12ec037b069900dec075c037b01b500dec06cc037b01f300dec06ec037b01bd0153c084c054f07d70153c0a9c055306d10154c14e4055305910154c078c0553058d0154c07f40553080d0154c110c055301bf0154c0714055304ff0154c1314055306a70154c151c055303eb0154c0ed40553043d0154c06240553017f0154c0b9c055303870154c1cc4055303690154c041c055304150154c107c055302a90176c0ffc054902a7822a80a9e0d8202a7832b80a9e0c7602a782ab80a9e097e02a7836b80a9e0c5602a7835d80a9e09e602a7837d80a9e0a2a02a7828e80a9e0a4602a7829380a9e0c5202a7829480a9e0a5a02a7829880a9e0a6602a783e880a9e096202a783a680a9e0a7e02a7822c80a9e0c6602a783e980a9e0a8a02a7826180a9e0a9e02a782a580a9e099202a782a480a9e0aa202a7834e80a9e089602a7821080a9e0fae02a7825d80a9e104a02a7841480a9e05b202a7832780a9e08a602a7833e80a9e08ba02a7837380a9e0a4202a7828d80a9e0a3e02a7828b80a9e0ee202a7823180a9e0dc202a7837180a9e0dca02a7837a80a9e0e1202a783fd80a9e0e2202a782aa80a9e0ab602a7831e80a9e086602a7836d80a9e038e02a782c480a9e0b1602a780fe80a9e088e02a780f080a9e03b602a7835380a9e0a9a02a7826380a9e087202a780ba80a9e05fa02a781f580a9e079a02a781bd80a9e01ea02a780b680a9e0aba02a781be80a9e07f602a7800380a9e082202a780e880a9e054e02ed83af80bb6083602908165c1be40597040d0165c0c3c059703110165c1e7c059702730165c17f4059705bb0165c1b44059702ff031c4011e10520047822a8011e0c56004782318011e021a004783848011e0d76004782798011e0a46004783738011e0a3e0047828b8011e0cca004783128011e0d9a0047826c8011e081a004784128011e0f16004782848011e0a020047827d8011e09ea004782768011e0fa2004783608011e0cae0047837d8011e0a2a0047828e8011e0a4e004783148011e0a52004782968011e0a62004783a68011e0a7e004783888011e0aaa004782ad8011e0abe0047831f8011e0dea0047825f8011e0dae004782998011e09b6004783728011e0dc6004783708011e0ce2004782658011e0892004783858011e05ba004781f48011e09820047802380b2e05d202cb831980b2e08be02cb822b80b2e08a602cb832780b2e05da02cb83fd80b2e0d5e02cb838180b2e060202cb81ed80b2e07ba02cb81e380b2e0596033b836880cee0bfe026c8180c1f04060304170180c1fdc060303a10180c057c060302ad0180c0abc0603074f0180c0a5c0603075f0180c09fc0c7102ed8422814ba05d3062b0174c1aec05d304f30174c1dc40f99) (ReplayFast.packedGroup 5 0x52f0020c01040197076b0065c210c019700630065c103c019706b30065c1304019707690065c1c14019703190065c06e40197020d0065c067c019701a10065c1f5c019700d90065c02cc019704b90065c07fc019705a10065c1a9c0197054d0065c05dc019702990065c1d7c0197028701554018e0df2006382068018e04de006383b78018e04ae0063831b8018e0da2006382fe80c32008308290020c11540083062b0020c1aec008304f30020c1bec008305150020c1474008305230020c149c008306290020c14a40083052d0020c1b940083052f0020c1be4008304c30020c1b04008306570020c18ec008305570020c153c008305310020c1d340083053f0020c1164008306330020c1f4c008305450020c152c008304c90020c1524008305510020c1a74008306bf0020c118c008306e10020c1b8c008306f50020c1c24008307fb0020c1b9c008308250020c1e2c008305090020c1404008304fb0020c13d4008304ed0020c1f44008304b10020c12fc008306d70020c14cc008304210020c0b64008301bd0020c010400c704c10031c1da400c707c10031c1c1400c7081d0031c1f5c00c7052b0031c083400c7031904104010608aa004183e880106104a00418315801060c9e00418229801060cfa0041835d8010609e60041837d801060a2a00418291801060dce00418290801060a3600418414801060a3a00418293801060c5200418294801060a5a00418372801060a5e0041837c80106098600418360801060cae0041831d801060aae004182a7801060a62004183a6801060a7e0041822c801060c66004183e9801060a8a004182a5801060992004182a4801060aa20041834e8010608c600418370801060dc60041837a801060ff6004183cc80106081a004183c5801060a12004182808010609f60041827a8010609da00418273801060d9e00418258801060e22004182aa801060ab6004182af801060c7e0041825f801060dae00418299801060a6e0041836c801060ce200418265801060a3e0041828b801060cca004183128010609b60041826a8010609a20041838980106086e004183598010605960041818d8010606420041825e80106097600418031801060da20041829c8010603c6004180a080106098a0041835180106068a004182b08010606ca0041810c80106031a004180a780106019600418363801060d32004180e2801060b9a004182f080106036a004180d98010603e6004180d6801060426004183538010609be00418139801060e62004183eb801060202004180028010604b20041806880106099a0041827f801060d120041824380106101e004180be801060082005880a0c1a74028301bf00a0c08740283069900a0c084c03f90063822a8018e0c560063835d8018e09e60063837d8018e0a2a0063828e8018e0a46006382938018e0c52006382948018e0a5a006383728018e0a5e006382318018e1052006384128018e0d66006381658018e06420063825d8018e0636))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5310020c1d340083053f0020c1164008306330020c1f4c008305450020c152c008304c90020c1524008305510020c1a74008306e70020c147c008305170020c1dc4008304630020c1b84008306e30020c1b94008306f50020c20a4008307090020c1fec008307990020c105c008308250020c1f44008304b10020c12fc008306d70020c14cc0083) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6c10020c195c0083063b0020c155c0083054f0020c18ac008306bb0020c13cc008306fb0020c14540083051d0020c148c008305270020c18a4008305290020c14b40083) (ReplayFast.packedGroup 0 0x8304c30020c11540083))))))
def a1 : List (Nat × Nat) := [(32,0x7f03c01dc0c00578138080011), (35,0xff0770300120040), (49,0x6941dc0cf05f02d01440a004f823810804e), (357,0xee068033c1440a004f823810804e), (372,0xc441c00d283c41dc0be05a02bc11c084)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4630001c19c4000704cb0001c1b9c0007051f0001c145c000706650001c1894000704db0001c1abc0007042b0001c20a4000708250001c1f44000704b10001c1d340007053f0001c1c44000705550001c156c0007055f0001c18fc000704d50001c1344000704cf0001c135c000706b30001c1bf40007001f0001c00840007079b0001c04740007011b0001c08240007014b0001c04ec000701710001c0614000707d70001c009c000703330001c0cb4000704bb0001c12f4000700030037c131400df06a30037c158400df01e70037c07ac00df01ed0037c07d400df01c70037c071400df06db0037c1a9c00df04330037c03ec00df043d0037c05fc00df05f10037c041c00df01490037c105400df006f0067c0ffc019f04090067c08e409a5000382a78000e0a96000382a48000e0aa20003834d8000e0e2a000383eb8000e08560003829b8000e0db2000380df8000e039a000380e58000e03ea000380f08000e03c6000383538000e0a720003836d8000e0872000380758000e0be60003832c8000e0bd6000380b68000e0272000381fd8000e000600cf82088033e080a00cf811381332004f001f0013c10dc004f03a50013c1d14004f03610013c0edc0d85002182318008608aa0021831580086085a00218091800860fca04ba800fc0fbc003f03ed03614001610520005822a800160c5600058231800160e120005820b80016081a00058412800160fa20005835d8001609e60005837d800160a2a0005828e800160a4600058293800160c5200058294800160a5a00058372800160dce0005828f800160a2e00058297800160df2000580028007e1086001f81748007e0c66001f822f8007e08ae001f82298007e0746001f83278007e055a001f81578007e052e001f81648007e0c72001f82dc809b2000b04c90002c12fc000b06d70002c1154000b062b0002c1aec000b04f30002c1bec000b05150002c1474000b05230002c149c000b06290002c14a4000b052d0002c14c4000b05330002c118c000b08250002c20a4000b06e50002c14bc000b08410002c1304000b07050002c1b9c000b078b0002c1424000b05010002c13ec000b04f50002c13b4000b07c10002c1be4000b07090002c208c000b04bb0002c1ffc000b07d10002c12c4000b06c10002c195c000b074d0002c14fc000b07110002c1554000b055b0002c157c000b063f0002c14dc000b06d90002c19c4000b04cb0002c147c000b05170002c1994000b06250002c136c000b04d50002c1344000b05210002c18ec000b05570002c153c000b04210002c0b64000b064f0002c146c000b04530002c117c000b067d0002c1c3c000b062d0002c113c000b07cb0002c1514000b07850002c1f14000b054b0002c0584000b01690002c07c4000b020d0002c1f5c000b00d10002c0c74000b04bd0002c0014003f06d1000fc14e4003f01e3000fc0534003f01fb000fc110c003f01bf000fc0714003f04c5000fc1a9c003f0547000fc1a8c003f036b000fc167c003f05a7000fc0b9c003f0561000fc07bc003f0369000fc041c003f00d3000fc0a0c003f0281000fc1f74003f0757000fc1334003f0487000fc101c003f0145000fc005c003f00bd000f4001608aa00058315800160d7600058279800160df60005828a800160a3a00058291800160a4e00058314800160a5200058296800160dca000582978001608c600058414800160e120005837c800160fa2000584128001605b2000583278001608a6000583168001608be00058227800160f0a0005806880016063a0005825e800160d820005832b800160c76000582ab80016097e0005836b800160a6200058299800160962000583a6800160a7e00058387800160a8a0005842080016098200058264800160cfa000583e580016084200058382800160dce000583c5800160a12000582808001609f60005827a8001609da00058411800160976000583e0800160ffe000583e280016041a000583eb800160a92000582a88001602ce000580b1800160a420005828d8001609ce00058367800160a3e0005828b800160cca000583128001609b600058219800160db6000580e380016027a000580fd80016088e000582d28001603b600058353800160a9a00058263800160b3a000580778001606fe0005817e8001601ea000581be800160fba000580028008600060021814a8008609be002183ab800860d620021824c800860b9a002180108009e02a6002780678009a01a304170068c0c3c01a303110068c202c01a302b10068c188c01a305cb0068c194401a302eb031c40106008e004182648010610520041822a801060c560041823180106021a00418384801060d7600418279801060a4600418373801060a3e0041828b801060cca00418312801060d9a0041826c80106081a00418412801060f1600418284801060a020041827d8010609ea00418276801060df60041828a801060a3a00418293801060c5200418294801060a5a00418298801060e9a0041837a801060a7e0041825f801060dae004182998010609b600418372801060dc600418370801060ce200418265801060d820041832b801060c76004182ab801060a9e0041822c801060986004183cc801060c66004183fd801060fa6004182a2801060a92004182a5801060aa20041834e80106008200d18215803460d5e00d1838a803460f3600d1842580346041200d18207803460f8200d1829e803460dfa00d180658034604e200d18137803460ede00d1838f803460da200d1812a81b12019704550065c1b04019706570065c18ec019705570065c153c0197054b0065c1324019705490065c15440197069d0065c20a4019708250065c1f44019704b10065c12fc019706d70065c18ac019706bb0065c13cc019706fb0065c14540197051d0065c148c019705270065c18a4019705290065c14b4019705310065c14cc019704210065c0b64019707d70065c193c0197021d0065c0864019704530065c1314019704c70065c1a8c0cf9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6e30020c18ec008305570020c067c008301a10020c0104008f04c50023c1a8c008f05610023c20ec008f01870023c14ac008f06a70023c0ca4008f0175025d4010608aa00418315801060d7600418279801060df60041828a801060a3a00418291801060a4e00418314801060a5200418296801060a62004183a6801060a7e0041822c801060c66004183e9801060a8a00418261801060d820041832b801060c76004182ab8010602f2004180b980106097600418353801060652004180c4812f2000b04630002c2094000b08290002c1acc000b04370002c1154000b06c10002c195c000b062b0002c1aec000b04f30002c1bec000b05150002c1474000b05230002c149c000b06290002c14a4000b052d0002c14c4000b074d0002c14fc000b07110002c1554000b055b0002c157c000b063f0002c0d8c000b03610002c1c5c000b06ff0002c12f4000b083b02b04000e08aa000383158000e0d76000382798000e0a46000383738000e0a3e0003828b8000e0cca000383128000e0d9a0003826c8000e1052000384128000e0f16000382848000e0a020003827d8000e09ea000382768000e0fa20003837d8000e0a2a0003828e8000e0a4e000383148000e0a52000382968000e0a62000383a68000e0dea0003825f8000e0dae000382998000e09b6000383728000e0dc6000383708000e08c6000383388000e0996000380868000e082e000383848000e008e000382648000e0082000380028000e0d5e0003838a8000e0006006f8174801be0c66006f822f801be08ae006f8229801be0ff6006f80cb801be0c9e006f8010801be0982006f83b4801be0f82006f83bc801be0e9e006f83af801be056a006f8156801be055e006f813f801be052e06388010c1034004306b30010c1bf4004302710010c09bc0043025f0010c098c004306c50010c094c0c710003825f8000e0dae0003822a8000e0c560003835d8000e09e60003837d8000e0a2a0003828e8000e0a46000382938000e0c52000382948000e0a5a000382988000e0a66000382648000e000a0003838a8000e08c6000383388000e0996000383738000e0a3e0003828b8000e0cca000383128000e09b6000383578000e0856000384148000e0e12000384128000e0fa2000382588000e0e9a0003829f8000e0a42000383608000e0cae0003831d8000e0aae000382a78000e08420003816c8000e0c9e0003828d8000e08a60003822f8000e0cfa000383878000e0c5a000382278000e0e36000382a28000e0f0a000382a48000e0a96000382a88000e0d360003800180086098200218093800860f96002183cd80086041207d68001c1154000706c10001c195c0007063b0001c155c0007054f0001c152c000704c90001c1524000705510001c1a6c0007045b0001c1174000704bf0001c1b5c0007062b0001c1aec000704f30001c1bec000705150001c1474000705230001c149c000706290001c14a40007052d0001c14c4000705330001c1c540007) (ReplayFast.packedGroup 3 0x8304550020c18ac008306bb0020c13cc008305230020c1b9c0083051f0020c145c008306650020c1894008306cd0020c1364008308290020c1c2c008306fb0020c14540083051d0020c149c008306290020c14a40083052d0020c1b94008304590020c18cc008307710020c000c0083068f0020c14bc008304210020c0b6c008303d30020c0014008307d10020c20940083064f0020c114c0083067d0020c136c008304a90020c1ae4008307d50020c06bc008307930020c14c40083074d0020c14fc008307d30020c1514008307990020c130c008304410020c1b04008306570020c1c44008305550020c156c0083055f0020c18fc0083))))
def a2 : List (Nat × Nat) := [(1,0x770300120040), (2,0x8003c01c20de06803001740ae027810007c011), (15,0x2020f507883901c20b4), (16,0x7082f81760b4051027c11c084), (19,0xf507883b81c80e106f03401680b00510280108070), (32,0xff07803841800bf0570240100040), (101,0x7190bf03f81800bf05781c40bc040), (104,0x3b81c80de068033c1600af051023810804e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f8291801be0a4e006f8314801be0a52006f8296801be0a62006f83a6801be0a7e006f8388801be0aaa006f82ad801be0c7a006f82ae801be104a006f8373801be0a3e006f828b801be0cca006f8312801be0d9a006f826c801be1052006f8372801be08b2006f8319801be0ee2006f8001801be0d1e006f8297801be0f26006f826d801be0952006f835c801be0fa6006f82a2801be0f32006f8261801be0882006f83c5801be0a12006f8280801be09f6006f827a801be09da006f8273801be0d9e006f83e8801be0962006f82af801be0c7e006f825f801be0dae006f8299801be0dba006f8389801be0c76006f82ab801be0ac2006f8361801be0442006f8418801be08ba006f80eb801be0356006f80d7801be035a006f80db801be0376006f8230801be0fd6006f83ea801be0f36006f8228801be0092006f8055801be0146006f8047801be1066006f827f801be0d12006f8243801be057e006f80bd801be03a2006f802c801be0862006f82c4801be0afa006f81fd801be0a6a006f826f801be04aa025a8023c0104008f04630023c2094008f08290023c1acc008f04370023c1154008f062b0023c1aec008f04f30023c148c008f06e70023c147c008f05170023c1994008f06250023c1b34008f04d90023c1bec008f05150023c1474008f05270023c18a4008f05290023c14b4008f06e50023c1164008f06330023c1dc4008f00030023c1a3c008f052f0023c1e4c008f070b0023c136c008f04a90023c1ae4008f05310023c1d34008f053f0023c1f4c008f05450023c1e64008f04c30023c1104008f078b0023c1424008f05010023c13ec008f04f50023c13b4008f07d10023c12c4008f06c10023c195c008f07110023c1554008f055b0023c157c008f063f0023c18f4008f07130023c18ec008f05570023c0d8c008f082f0023c0d84008f04bb0023c10c4008f07170023c1bfc008f04bd0023c1584008f018d0023c20dc008f07d50023c011c00df034d0037c0d1400df06c50037c0d640da10047822c8011e0c66004782ae8011e0d86004781108011e1062004780bc8011e08ba004780eb8011e08c2004782288011e01560047805180742008308250020c11540083062b0020c1aec008304f30020c148c008306e70020c147c008305170020c1994008306250020c1b34008304d90020c20a4008306fb0020c14540083051d0020c149c008306290020c14a40083052d0020c1b94008304590020c18cc008307710020c000c0083068f0020c14bc008307930020c136c008304a90020c1ae4008305310020c1d340083053f0020c1f4c008305450020c1e64008304c30020c1104008306c10020c195c008307110020c15540083055b0020c157c0083063f0020c18f40083063b0020c155c0083044b0020c20d4008303e70020c0f94008307eb0020c1574008305610020c06ac10610005823180016104a00058414800160d660005821b8001608aa00058315800160d7600058279800160a4600058373800160a3e0005828b800160cca00058312800160d9a0005826c800160df60005828a800160a3a00058293800160c5200058294800160a5a000583728001608b200058319800160ee200058001800160d1e00058297800160f26000583858001609b600058254800160d7200058220800160fa200058360800160cae00058298800160e9a0005829f800160e22000582aa800160ab6000582af800160c7e0005825f800160dae00058299800160dba000583718001608420005816d8001607a6000581ea800160faa0005832780016023200058229800160cfa00058002801060082004783518011e0ac20047841d8011e0a56004781838011e0652004781b28011e0976004781a68011e068a004783628011e0da20047829a8011e04c2004782198011e06a6004780748011e084e01108020c0104008f04550023c18ac008f06bb0023c13cc008f05230023c1b9c008f051f0023c145c008f06650023c1894008f06cd0023c1364008f08290023c1c2c008f06fb0023c1454008f051d0023c149c008f06290023c14a4008f052d0023c1b94008f04590023c18cc008f07710023c000c008f068f0023c14bc008f04210023c0b6c008f03d30023c0014008f07d10023c2094008f064f0023c114c008f067d0023c116c008f045d0023c136c008f04a90023c1ae4008f07d50023c06bc008f016f0023c0464008f00cd0023c02d4008f05210023c146c008f07930023c1104008f07ef0023c0f54008f03d70023c14c4008f074d0023c14fc008f07d30023c1514008f07990023c130c008f04b10023c1b04008f06570023c1c44008f05550023c156c008f063d0023c12fc008f06d70023c14cc008f063b0023c155c008f055d0023c1b0c008f02210023c073c008f01c90023c072c008f01a30023c10fc008f00470037c12ec00df033d0037c20f400df03070037c1a9c00df03cf0037c168c00df006b0037c168400df041f0037c044400df00c90037c162c00df0595036d4011e09520047822a8011e0c560047835d8011e09e60047837d8011e0a2a0047828e8011e0a46004782938011e0c52004782948011e0a5a004782988011e0e9a0047829f8011e0fa6004782a28011e0fa2004782588011e0d820047832b8011e0c76004782ab8011e065200478023801be097a006f8202801be0312006f8058801be008a06a68023c118c008f08250023c20a4008f06b30023c10dc008f04a90023c1154008f062b0023c1aec008f04f30023c1bec008f05150023c1474008f05230023c149c008f06290023c14a4008f052d0023c14c4008f074d0023c14fc008f07d30023c1514008f07d10023c12c4008f06e70023c147c008f05170023c1994008f06250023c136c008f07130023c1b04008f06570023c18ec008f05570023c0ca4008f02f50023c12f4008f03650023c0644008f01890023c0d5c008f04ff0023c1a9c008f06d10023c1a24008f04390023c0114008f042f0023c0d04008f04870023c108c0e7d) (ReplayFast.packedGroup 5 0x3290024c0bd4009304bd0024c1cd4009303650024c0634009304350024c023c009300490058c02c4016b05f3005ac0eac016b06c7005ac0f7c016b05cd005ac097c016b061b005ac1e1c016b038d005ac17f4016b060d005ac0eec016b073b005ac106c016b028d0160402c60e1600b18359802c6086e00b181b2802c6084a00b18224802c6088200b18206802c60da200b1829a802c604ce00b181e3802c606b200b183c3802c607be00b18362802c60b6600b18221802c60c2200b182e9802c6099a00b182a3802c601e200b182f3802c605e200b1821d802c6034600b180dd805b2011f08290047c1c2c011f04630047c2094011f06b30047c10dc011f00410047c011c011f02f50047c0d94011f04350047c130c011f04550047c1b04011f06570047c18ac011f06bb0047c13cc011f06fb0047c1454011f051d0047c148c011f05270047c18a4011f05290047c14b4011f05310047c1d34011f053f0047c1c44011f05550047c156c011f055f0047c18fc011f05610047c0ca4011f04bd0047c0634011f06e70047c147c011f05170047c1164011f06330047c1dc4011f07350047c1094011f006f0047c1114011f00050047c095c011f06650047c1894011f06cd0047c1364011f06e50047c000c011f068f0047c14bc011f07930047c136c011f04a90047c1ae4011f07990047c1104011f07d10047c12fc011f06d70047c14cc011f05370047c1b64011f06dd0047c1c4c011f06e10047c1f54011f07ef0047c042c011f01af0047c068c011f043b0047c023c016305f30058c0eac016305390058c1b1c016303bb0058c03ec016305cd0058c106c016302c10058c203401630689027f4023e0e16008f83598023e086e008f81b28023e0892008f82068023e0da2008f829a8023e04ce008f81e38023e06b2008f82c58023e0f0e008f81ef8023e0d8a008f82d98023e0c22008f82e98023e0bce073a8037c115400df062b0037c118c00df08250037c20a400df00050037c1c2c00df06b30037c116400df06330037c095c00df00470037c010400df04370037c1aec00df04f30037c148c00df06e70037c147c00df05170037c199400df06250037c1b3400df04d90037c1bec00df05150037c147400df05270037c18a400df05290037c14b400df06e50037c1dc400df00030037c1a3c00df052f0037c1e4c00df04490037c113c00df044d0037c130c00df040d0037c1f4400df06c10037c195c00df05310037c1d3400df053f0037c1c4400df05550037c156c00df063d0037c1b8400df063b0037c155c00df054f0037c157400df006f0047c0efc011f03df0047c110c011f06110047c1a44011f06530047c17d4011f05fb0047c17fc011f07750047c0d94011f05c30047c097c011f03070047c18e4011f06c50047c0cf4011f07350047c08b4011f04070047c1094011f073b0047c096c011f028f01bc401be08aa006f8360801be0cae006f8315801be0d76006f8279801be0df6006f828a801be0a3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5290024c14b4009305310024c1d340093053f0024c1c44009305550024c156c0093055f0024c18fc009305610024c01bc009304450024c118c009308250024c20a4009300050024c1c2c009306b30024c1164009306330024c095c009300470024c0104009304370024c1b9c0093051f0024c145c009306650024c1894009306cd0024c1364009306e50024c1dc4009300030024c1a3c0093052f0024c1e4c009304490024c12a40093063b0024c155c0093054f0024c1f4c009305450024c152c0093044f0024c1e64009304c30024c11040093040d0024c1f44009304b10024c19c4009304cb0024c136c009304d50024c1344009304bf0024c1b5c009305330024c1b74009306e10024c10940093) (ReplayFast.packedGroup 1 0x9304550024c1b04009306570024c18ac009306bb0024c13cc009306fb0024c14540093051d0024c148c009305270024c18a40093))))
def a3 : List (Nat × Nat) := [(2,0x7f83c01c20c005f82b8120040), (32,0x8083fc1e00e106002b8120040), (35,0x7f83c01c20d006002b8120040), (36,0x1fe0fc07803841920c005d82b8120040), (55,0xff07c03c01c20c005d82b8120040)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783128001e0d9a0007826c8001e09b6000782548001e0d72000783e88001e000a000782648001e0efe000783ea8001e0126000783cc8001e0006000782208001e0f12000780238001e0fd6000780d78001e02160007837d8001e0a2a0007828e8001e0a4e000783148001e0a52000782968001e0a62000783a68001e0a7e000783e98001e0a8a000782618001e104a000783c58001e0a12000782808001e09f60007827a8001e09da000782588001e0e26000783608001e0cae0007831d8001e0aae0007818d8001e06420007825e8001e0976000784168001e09fe000783448001e090e0007801f8001e02fa00078003801be0e7a006f83ca801be0af607568024c20a40093040d0024c118c009308250024c1acc009304550024c18ac0093070d0024c1be4009307d10024c13240093077f0024c0b7c009302690024c09cc009304370024c130c009306bb0024c13cc009306fb0024c14540093051d0024c148c009305270024c18a4009305290024c1b8c009307b30024c06840093019f0024c012400df052b0037c010400df00190037c12ec00df03630037c0d9c00df01790037c0d440989004984128012609860049823180126105200498359801260f660049821b8012608aa00498360801260cae0049831d801260aae00498315801260d7600498279801260df60049828a801260a3a00498291801260a4e00498314801260a5200498296801260a62004983a6801260a7e0049822c801260c66004983e9801260a8a004982a4801260aa2004982a7801260a960049834c801260d2e004980c68012609760049835380126098e004984178012602e6004981f581312008f04630023c2094008f08290023c1acc008f06f90023c1154008f062b0023c1c34008f042b0023c1164008f06330023c130c008f06bb0023c13cc008f06fb0023c1454008f051d0023c148c008f05270023c18a4008f05290023c1b8c008f042d0023c04cc008f012f0023c12ec008f052b0023c0104008f076f0023c0084008f06d10023c18dc008f02e301894010608c6004184128010610520041837c801060d660041821b80106105e00418261801060992004183d98010608aa00418315801060e1a004183e8801060efe004182068010605be004181348010604e60041800c8010606ce004181a8801060686004181fb801060da2004182198010605ee004181e180d4a0033035b000cc0d54003306c5000cc09540da10005822a800160c560005835d8001609e600058291800160dce0005828f800160a2e00058332800160c4a000583668001609b20005826d8001609520005835c8001608b200058319800160ee2000583cc8001600060005822080016105200058412800160f1600058284800160a020005827d8001609ea0005827680016097e0005836b800160df60005828a800160a3a00058293800160c5200058294800160a5a00058298800160a6600058372800160d1e00058297800160f2600058002800660982001983e0800660e06084a8002c2094000b04550002c18ac000b06bb0002c13cc000b05230002c1b9c000b051f0002c145c000b06650002c1894000b06cd0002c1364000b08290002c1bec000b05150002c1474000b05270002c18a4000b05290002c14b4000b06e50002c1164000b06330002c1dc4000b00030002c1a3c000b052f0002c1e4c000b070b0002c136c000b04a90002c1ae4000b05310002c1d34000b053f0002c1f4c000b05450002c1e64000b04c30002c1104000b078b0002c1424000b05010002c13ec000b04f50002c13b4000b04e70002c1b3c000b07d10002c12c4000b06c10002c195c000b07110002c1554000b055b0002c18f4000b04bf0002c1b5c000b05330002c1b74000b07130002c1484000b04630002c18ec000b05570002c10dc000b06b30002c001400330041000cc011c00330049000cc193c0033051b000cc114c003300d7000cc19f4003307d5000cc116c0033016f000cc06bc0033006f000cc0c1c00330329000cc0d94003304bb000cc00640163055d0058c05e4016301a30058c067c016301cf0058c07240163083d0058c1a9c0163018b0058c13fc016306890058c121c0163003f039e400660d660019820680066069a001981a2800660d8a0019826f800660da20019829a8006604c20019800c802c60ede00b183c3802c60b6605ce8037c115400df07d10037c209400df062b0037c012400df064f0037c114c00df067d0037c117400df04b10037c12a400df06bb0037c13cc00df06fb0037c145400df05230037c1b9c00df05210037c146c00df00d70037c011c00df00410037c001400df04630037c20a400df06b30037c10dc00df051f0037c145c00df06650037c189400df06cd0037c136400df051d0037c149c00df06290037c14a400df052d0037c1b9400df04590037c18cc00df07710037c000c00df068f0037c14bc00df07930037c1c2c00df04490037c103400df04bd0037c0cf400df083b0037c0bd400df04c70037c0d9400df03cb0037c0d7400df03570037c0f7c00df06c50037c1b4400df02550037c1dd400df026f0037c170c0e5500498023801260082004980028012608c6004984128012610520049835980126086e0049822a801260c560049835d8012609e600498291801260dce0049828f801260a2e00498332801260c4a004983668012609b20049837d801260a2a0049828e801260a4e00498314801260a5200498296801260dca0049822c801260c66004983b880126000600498347801260a5e004983c9801260e1600498224801260f1600498284801260a020049827d8012609ea004982768012609ce00498367801260fa20049825880126097e0049836b801260a6200498299801260dba0049812b8012600de004980478012606ca0049818380126067a00498024802c6077e00b181ab802c607be00b181d581b42011f040d0047c0d34011f03450047c1b14011f04df0047c14d4011f025f0047c0064011f07870047c16cc0b9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x30023c1104008f078b0023c1424008f05010023c13ec008f04f50023c13b4008f04e70023c1b3c008f07d10023c12c4008f06c10023c195c008f06fb0023c1454008f051d0023c149c008f06290023c14a4008f052d0023c14c4008f074d0023c14fc008f07110023c1554008f055b0023c157c008f063f0023c18f4008f04bf0023c1b5c008f05330023c1b74008f06e50023c1a14008f038f0023c1fb4008f062d0023c1dc4008f052f0023c1144008f04530023c18cc008f07930023c193c008f04570023c0b6c008f03990023c0084008f03630023c20bc008f03610023c023c008f04bb0023c10c4008f07170023c1bfc008f055d0023c12f4008f05610023c05e4008f02210023c0634008f01a90023c075c008f01af0023c001c008f008b0023c02ac008f00a300e84001e015e0007805280742000b00030002c1104000b04550002c18ac000b06bb0002c13cc000b05230002c1b9c000b051f0002c145c000b06650002c1894000b06cd0002c1364000b08290002c1034000b08250002c1e2c000b05090002c1404000b04fb0002c13d4000b04ed0002c1bec000b05150002c1474000b05270002c18a4000b05290002c14b4000b05310002c1d34000b06f50002c14fc000b04bf0002c1b5c000b05330002c136c000b06e50002c118c000b06710002c132c000b06c10002c195c000b063b0002c155c000b04590002c130c000b07990002c18cc000b07710002c1f4c000b05450002c0014000f07090003c1a4c000f06950003c1324000f052f0003c1abc000f07150003c04a4000f084b0003c1e6c000f040f0003c1f04000f02090003c14f4000f00cb0003c1bf4000f076f0003c09c4000f026f0003c1b44000f071f0003c09540d890005822a800160c560005835d8001609e60005837d800160a2a0005828e800160a4600058293800160c5200058294800160a5a00058298800160e9a0005829f8001608b200058319800160fa6000582a28001609860005800180016088200058373800160a3e0005828b800160cca00058312800160d9a0005826c800160fa20005825880016097e0005836b800160a660005826d800160d820005832b800160c76000582ab8001609520005835c80016000a000782648001e0efe000783ea8001e0402000780038011e0982004783b48011e0e0a07d68003c1154000f062b0003c1aec000f04f30003c148c000f06e70003c147c000f05170003c1994000f06250003c1b34000f04d90003c136c000f04a90003c1ae4000f07d10003c0014000f04c90003c1dfc000f07d50003c06bc000f08290003c000c000f04410003c1e24000f06f90003c118c000f070d0003c10ac000f04590003c18cc000f07990003c1034000f08250003c1acc000f00470003c001c00df00490037c1dbc00df00210037c09bc00df06d10037c18dc00df05fd01894001e08b2000783198001e08aa000783158001e0d76000782798001e0a46000783738001e0a3e0007828b8001e0cca) (ReplayFast.packedGroup 2 0x8f05230023c1b9c008f051f0023c145c008f04550023c18ac008f06bb0023c13cc008f07130023c1994008f06250023c1b34008f04d90023c12a4008f07e90023c136c008f06b90023c20a4008f06fd0023c118c008f08250023c1acc008f04370023c0014008f))))
def a4 : List (Nat × Nat) := [(2,0x780300120040), (3,0x17807c02000f206802c00dc066027), (12,0x3841ba0cd05a027c12e084), (32,0x3f81e00e1068033c19a0c906002fc15c040), (35,0x1fe0e106002b8120040), (36,0x17007f03c01c20d0067830017e0ae0370140080030)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db0023c193c008f04530023c19f4008f045d0023c2024008f00130023c0cbc008f04bd0023c0cd4008f04bb0023c1bec008f05150023c1474008f05270023c18a4008f05290023c14b4008f06e50023c0034008f052f0023c116c008f05210023c146c008f06c10023c195c008f063b0023c155c008f04c30023c14c4008f074d0023c14fc008f07d30023c1514008f07370023c10dc008f04b10023c1c44008f05550023c156c008f063d0023c1c4c008f08150023c13fc008f06890023c121c008f017d0023c067c008f01a30023c07ac008f01890023c131c008f06a70023c1a8c008f083d0023c07040ab90013821b8004e06c6001381b08004e0dfe001383618004e069a001381a28004e0d8a001381ac81b42001b07290006c10ac001b032501654001610520005837e8001608c600058412800160d6600058291800160dce0005828f800160a2e0005822a800160c560005835d8001609e60005822c800160c66000583b880016089e0005826180016000600058394800160806000583e8800160df60005828a800160a3a00058293800160c5200058294800160a5a00058372800160dc60005837080016085a000583da800161002000582978001608320005808f80016024200058295800160976000583fc800160dd20005815c800161012000581228001605420005822e80016049e0005823080016046200058229800160d8a000583278001608160005812f8001606b6026a8001c11540007062b0001c1aec000704f30001c148c000706e70001c20940007078b0001c1424000705010001c13ec000704f50001c13b4000707d10001c12c4000706fb0001c14540007051d0001c149c000706290001c14a40007052d0001c14c40007074d0001c14fc000705430001c12fc000706d70001c14cc0007051f0001c145c000706650001c1894000706cd0001c136c000706e50001c1b8c000704630001c19c4000704cb0001c1b04000706570001c18ec000705570001c1364000700030002c1104000b00050006c011c001b04c10006c1f04001b006f0006c00340027067f0009c0e2c002703890009c18b4002707710009c14bc002704510009c114c002706330009c1abc002707030009c1f3c002700a10009c115c0027016b0009c045c0027050f0009c0e64002703930009c0e54002707690009c1e9c002707c50009c05640027015b0009c14ac002704bb0009c10c4002704350009c0b84002703030009c0bbc002703ff0009c0fec0025000d822a800360a46000d8315800360d76000d8279800360dce000d828f800360a2e000d8332800360c4a000d83668003609b2000d800180036000a000d8023800360982000d803780036104a000d83c5800360a12000d82808003609f6000d827a8003609da000d83e0800360882000d83e8800360962000d825f800360dae000d837d800360a2a000d828e800360a4e000d8314800360a52000d8296800360a62000d82998003609b6000d8372800360dc6000d8389800360952000d835c800360fd2000d80068028e099200a383bf8028e0e0a00a380478028e014600ab8319802ae08be00ab822b802ae08a200ab81cc802ae072600ab81ca802ae0ed200ab8087802ae0f8a00ab8413802ae02b200ab80ad802ae0a5e00ab825d802ae0a5600ab8218802ae086a00ab8341802ae05c200ab8317802ae061603048051c011c014704c10051c12fc014706d70051c11540147062b0051c1aec014704f30051c1bec014705150051c1474014705230051c149c014706290051c14a40147052d0051c14c4014705330051c0034014704c90051c1c14014706e70051c147c014705170051c1c4c014706650051c1894014706cd0051c1364014707e90051c136c014706b90051c000c014700050051c01bc014708250051c1e2c014705090051c1404014704fb0051c13d4014704ed0051c1f04014704410051c1b94014707710051c212c0147068302974023e0d72008f80af8023e02ca008f80088023e0d6a000e8037c18ac00df06bb0037c13cc00df06fb0037c145400df051d0037c149c00df06290037c14a400df052d0037c1b9400df06e70037c147c00df05170037c04d400df01270037c115c00df052f0037c18cc00df07710341400360a46000d8373800360a3e000d828b8003608aa000d8315800360d76000d8279800360e26000d8332800360c4a000d83668003609b2000d83f48003609b6000d835c80036104a000d83c5800360a12000d82808003609f6000d827a8003609da000d8023800360982000d83e080036000a000d8001800360882000d8414800360dd6000d83e8800360df6000d828a800360a3a000d8293800360c52000d8294800360a5a000d8298800360e9a000d829f800360a86000d825f800360dae000d8299800360dca000d8360800360cae000d831d800360aae000d8385800360d0a000d81c7800360fda000d8316800360ee2000d82978003608a6000d8319800360e06000d8093800360c9e000d822b800360f9e000d816d8003602d6000d808b800360022000d8007800360fe6000d8112800360446000d826280036098e000d81d4800360e5a000d81698003605aa000d824c80036001a04e48023c0014008f00030023c20a4008f08250023c1f44008f04630023c1154008f062b0023c011c00df07090037c19fc00df062d0037c114c00df064f0037c0b6400410047822a8011e0c560047835d8011e09e60047837d8011e0a2a0047828e8011e0a46004782938011e0c52004782948011e0a5a004783728011e08c6004783738011e0a3e0047828b8011e0fa2004784128011e1052004780018011e000a004780378011e0a5e004780238067200df06fd0037c1acc00df04370037c103400df062b0037c1aec00df04f30037c1c3400df06830037c0c5c00df062d0037c1dc400df04530037c18cc00df064f0037c115c00df00210037c0e5c00df02690037c0d8c00df03610037c09cc00df07650037c17dc00df06c50037c0d640da1) (ReplayFast.packedGroup 5 0x998261802660e5200998206802660a62009983a6802660a7e00998360802660cae0099831d802660aae009982a78026608760099804c8028e0c6200a382628028e06a200a383178028e05de00a381718028e04620766804cc10ec0133017b004cc1a440133075f004cc184c0133023301794011e000a004782648011e08aa004783608011e0cae0047831d8011e0aae004782618011e0c560047835d8011e09e60047837d8011e0a2a0047828e8011e0a46004782938011e0c52004782948011e0a5a004782988011e0e9a0047829f8011e08b2004783198011e0fa6004782a28011e09520047839b8011e08c6004784128011e1052004780018011e0142004782108011e0dfa004783598011e0fa2004782588011e097e0047836b8011e0a66004783738011e0a3e0047828b8011e0cca004783128011e09b6004783a08011e0e2a004783ea8011e1072004781008011e085a004783d981f5a000b05230002c1b9c000b051f0002c145c000b04550002c18ac000b06bb0002c13cc000b07130002c130c000b04590002c18cc000b04a90002c01bc000b06c10002c195c000b063b0002c155c000b06fb0002c1454000b051d0002c149c000b06290002c14a4000b052d0002c14c4000b074d0002c14fc000b07d30002c1514000b07370002c118c000b08250002c20a4000b00030002c0284000b04210002c153c000b054b0002c1dc4000b07d10002c12c4000b07110002c1554000b055b0002c157c000b063f0002c1994000b06250002c136c000b06e50002c0014008f0047004cc0b6c0133068f004cc02640147064f0051c14bc014703350051c0cbc014704530051c1d04014704bb0051c12f40147067d0051c1f540147045b0051c05bc014701810051c06bc014700a30055c1314015706a30055c15840157018d0055c068c015707ab0055c05f4015704ff0055c1a240ebd00a3839b8028e02f200a380cf8028e034600a380e48028e031200a3841e81a9a014306fd0050c1acc014307290050c1034014307270050c09c40143076f0050c1c7c014306d10050c09540d890099837e802660d66009983158026605b6009981e9802660c9e009980098026608a60099822e819f2008f00050023c148c008f06e70023c147c008f05170023c1154008f062b0023c1aec008f04f30023c1c4c008f04c30023c1164008f06330023c12a4008f006f0023c118c008f08250023c20a4008f06b30023c000c008f07290023c1994008f06250023c136c008f06fb0023c1454008f051d0023c149c008f06290023c14a4008f052d0023c1b94008f03e90023c0034008f04210023c14bc008f07410023c1f54008f016f0023c0604008f01af0023401be012e006f804c801be09fe006f834481d7a008f00030023c118c008f08250023c148c008f06e70023c147c008f05170023c1154008f062b0023c1aec008f04f30023c1164008f06330023c1dc4008f08290023c1acc008f06fd0023c1f44008f07290023c0fa4008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99822c802660c66009983b880266000a0099837d802660a2a0099828e802660a4e00998314802660a5200998296802660dca00998023802660a5e0099800180266064a009984128026610520099805080266097600998020802660e6a0099837e802660d660099821b80266105e00998006802660842009983e88026605be0099813480266089a) (ReplayFast.packedGroup 1 0x26608c600998291802660dce0099828f802660a2e0099822a802660c560099835d8026609e6))))
def a5 : List (Nat × Nat) := [(1,0x300120040), (2,0x1fe0f0070830015c040), (6,0x77038419e0a2050027c122084), (9,0x10007a83901c20de06802d0140084), (35,0x1e00e106002b809e040), (55,0xc4422c0d281c406202f), (71,0x15502c20ae04801b80a003e01800bc040011), (76,0x3c01c20c005701a4090040), (80,0xd2838417c0b4051027c122084)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418299801060dca00418192801060a5e0041838a80106019600418109801060d3200418107801060d3a00418226801060fa200418258801060e26004180df8010602f2004183d080106034e0041827f80106031200418344801060d4e0041824380106087200418075801060096016c8002c1154000b062b0002c118c000b08250002c20a4000b00030002c1164000b06330002c0284000b04210002c1bf4000b06b30002c10dc000b06bb0002c13cc000b06fb0002c1454000b051d0002c148c000b05270002c18a4000b05290002c14b4000b05310002c1d34000b053f0002c1f4c000b05450002c130c000b07290002c1034000b07d10002c1b94000b06e70002c147c000b05170002c1c4c000b06c10002c195c000b063b0002c155c000b04a90002c1cdc000b006f0002c0014008302df0020c09a4008300470020c14bc008303250020c02ac008300490020c06b400830041002cc026400b30363002cc0d8400b30765002c402660082009982128026608aa00998360802660cae0099831d802660aae0099825f802660dae00998315802660d7600998279802660df60099828a802660a3a00998291802660a4e00998314802660a5200998296802660a6200998299802660fa200998258802660e9a0099829f8026608b200998319802660fa6009982a280266098600998254802660e6e00998002802660992009984128026610520099837e8026608c6009983598026600060099837280266008e0099829780266064a009983d980266014200998210802660dce0099828f802660a2e009983898026600de0099805580266009200998109802660fae009980d680266001a00998206802660e520099816f8026604d20099813980266086e0099836e80266013200a381f58028e06a200a381b38028e086a00a3800c8028e00b200a382e68028e04aa00a381298028e0d8e00a3829a8028e0c0200a382c58028e062600a38309817a200b30523002cc1b9c00b3051f002cc145c00b30455002cc18ac00b306bb002cc13cc00b30713002cc130c00b30459002cc18cc00b3006f002cc113c00b30829002cc118c00b30003002cc1ca400b30825002cc1b1400b300590051c17940147017d0051c1ea40ebd0099802080266084a009984128026610520099837e80266000a009982648026608c600998359802660986009980018026608aa00998315802660d7600998279802660df60099828a802660a3a00998291802660a4e00998314802660a5200998296802660dca00998023802660a5e00998192802660f6600998206802660e520099822c802660c6600998050802660842009983e88026605be009981348026604e60099821b8026607ee009981af8026606ce00998218802660eca009982fb81b52008304550020c1b04008306570020c18ec008305570020c130c0083062b0020c1aec008304f30020c1bec008305150020c1474008305230020c149c008306290020c14a40083052d0020c14c40083074d0020c14fc008304590020c18cc008307d30020c1514008304a90020c1cdc008306e70020c147c008305170020c1c4c0083006f0020c0014008306e50020c011c0083052f0020c118c008308250020c20a4008300030020c0284008303250020c02ac008300490020c06b4008301d70020c1ca4008306b30020c113c008307710020c2004008306fd0020c10dc008304030020c12ec008300990020c20bc008300410051c028c016307350058c0d44016303670058c0164016302310058c093c016302ef0058c092401630375015c402ae000600ab822a802ae0c5600ab835d802ae09e600ab837d802ae0a2a00ab828e802ae0a4600ab8293802ae0c5200ab8294802ae0a5a00ab8372802ae008e00ab8297802ae064a00ab8414802ae081a00ab8231802ae0e5200ab8412802ae0d6600ab837e802ae08b200ab8319802ae014200ab8210802ae0fa200ab8002802ae05be00ab8134802ae04e600ab821b802ae098600ab8371802ae015600b18212802c6025600b18295802c6003200b181b1802c606ce00b18218802c606a200b183b2802c60bee06d48055c2094015708290055c1bf4015700050055c1324015704630055c1acc015704c30055c000c015704550055c18ac015706bb0055c13cc015706fb0055c14540157051d0055c148c015705270055c18a4015705290055c14b4015706e50055c011c0157052f0055c0c94015707b30055c1ca4015704590055c18cc0157044f0055c1b9c0157051f0055c145c015707710055c2004015707130055c12a40157006f0055c1b04015706570055c18ec015705570055c14c40157074d0055c14fc015707d30055c1514015707370055c0284015704370055c100c015704bb0055c20bc015700410055c12f4015707350055c0424015700990055c0694015701d70055c06b4015700a30055c0d44015703670055c0164015702310055c093c015702ef0055c092401570375015c4016610520059822a801660c5600598231801660006005983948016608060059835d8016609e600598291801660dce00598412801660f1600598284801660a020059827d8016609ea005982768016609ce00598367801660fa200598258801660d8a0059826f801660bca00598127801660f52005981fd80166090e0059801f80166017a00588051c118c014708250051c20a4014706fd0051c1acc014704370051c000c014704550051c18ac014706bb0051c13cc014706fb0051c14540147051d0051c148c014705270051c18a4014705290051c14b4014706e50051c011c0147052f0051c0c940147082f0051c0014014704c90051c130c014707b30051c1b9c0147078b0051c1424014705010051c13ec014704f50051c13b4014704e70051c1b3c014707d10051c12c4014706c10051c195c014705310051c1d340147053f0051c1c44014705550051c156c0147063d0051c1574014703f70051c06fc0147035f0051c0d9c014704310051c0d2c014701d10051c030409bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4782a28011e0986004782548011e0e6e004782318011e0dc2004783718011e1052004780018011e0e52004783738011e0a3e0047828b8011e0ee2004783728011e000a004782608011e024a004782978011e0f6a004782648011e026e004783bf8011e0e0a004783eb8011e04260047837c8011e103e004780968011e0a56004783898011e00de004782a78011e0a96004782278011e0806004784128011e100200478023801260d8a0049812180126049e004983d4801260456004982438012605720049831c8012605f607588023c1154008f062b0023c118c008f08290023c000c008f07290023c2094008f04590023c18cc008f044f0023c148c008f06e70023c147c008f05170023c1aec008f04f30023c1dc4008f08010023c1bec008f05150023c1474008f05270023c18a4008f05290023c1b8c008f00050023c1304008f04c30023c04b4008f052b0023c14b4008f06e50023c0494008f052f0023c1c4c008f04a90023c01bc008f04030023c08c4008f024f0023c0924008f023f0023c0ae4008f06390023c0a24008f03f90023c0b94008f0253011340106028e0041806080742000b04550002c1b04000b06570002c18ec000b05570002c18ac000b06bb0002c13cc000b06fb0002c1454000b051d0002c148c000b05270002c18a4000b05290002c14b4000b05310002c1d34000b053f0002c1164000b06330002c1f4c000b05450002c1524000b05510002c153c000b054b0002c1b9c000b051f0002c145c000b07710002c113c000b04c30002c20a4000b04630002c000c000b07290002c100c000b08250002c1f44000b07110002c1554000b055b0002c157c000b063f0002c12fc000b06d70002c14cc000b06e50002c1484000b06b30002c0284000b00050020c0b74008302d90020c1ff4008304c90020c193c0083051b0020c10b4008303250020c0cd40083032f0020c1a74008304530020c14bc008304bb0020c12f40083067d0020c1c54008300cb0020c084c008302110020c0104008f04c50023c1a8c008f05610023c0864008f01db0023c0634008f01a70023c1e04008f01750023c1d7c008f06a70023c1a24008f043d0023c03f4008f017f0023c01940931004180028010610520041822a801060c560041823180106104a004180018010608b2004183198010601420041816e8010609920041826180106043a004180028010610520041822a801060c560041823180106104a004180018010608b2004183198010601420041816e80106099200418360801060cae0041831d801060aae004182a7801060d7600418279801060df60041828a801060a3a00418291801060a4e00418314801060a5200418296801060a62004183a6801060a7e004183e9801060a8a004182a5801060a92004182a8801060e5200418227801060dce0041828f801060a2e004183b8801060d6600418201801060ffa0041819780106097a0041826180106066a0041825d80106085a0041825f801060dae) (ReplayFast.packedGroup 2 0x11e08aa004783608011e0cae0047831d8011e0aae0047825f8011e0dae004783158011e0d76004782798011e0df60047828a8011e0a3a004782918011e0a4e004783148011e0a52004782968011e0a62004782998011e0fa2004782588011e0e9a0047829f8011e08b2004783198011e0fa6))))
def a6 : List (Nat × Nat) := [(2,0x780384180040), (32,0x17807c02000f2076034018406e019), (35,0x7803401920c005702800a2040)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a10027c0624009f04ff0027c1a9c009f06890027c0904009f023d0027c10e4009f04870027c1b14009f06390027c012c009f004f003dc101c00f70253003dc1a8400f702bf003dc14d400f70349012d401be033e006f834b801be02e606a68032c1a4c00cb02dd03b540166008e005980028016609820059822a801660c560059835d8016609e60059837d801660a2a0059828e801660a4600598293801660c5200598294801660a5a00598298801660e9a0059829f8016608b200598319801660fa6005982a28016609860059823180166104a0059841480166000600598024801660e5200598373801660f1600598284801660a020059827d8016609ea00598276801660fa200598258801660d820059832b801660e22005982aa801660ab6005982af801660c7e0059825f801660dae00598299801660a3e0059828b801660cca005983128016609b600598389801660a420059831d801660aae00598254801660e6e005980378016600b2006582158019600ca007b825d801ee00f6009183f68024600c6009181658024608420091816d80246063e00918327802460a360091825e8024608a60091833e802460f460091804c802460d46009182b08024602a2009180c6802460342009180da802460366009180d78024603e6009183ea80246014600918358802460086009182b3802460ad600918048802c600d600b18353802c6015600b180ba803d2015701450055c04f4015707570055c1b6c015700d30055c077403dd00a382b68028e0aee0106804cc130c01330005004cc130401330455004cc1f4401330825004cc18ac0133007b004cc20a401330463004cc000c01330049004cc1ca401330459004cc18cc01330059004cc10ac01330523004cc1b9c0133051f004cc145c013307ed004cc018c013302db004cc193c01330453004cc19f4013307a3004cc0b2c0133031f004cc12f4013306bb004cc13cc013306fb004cc145401330521004cc146c01330421004cc0194013304bb004cc1c4c013304a9004cc01bc013306c1004cc195c0133063b004cc155c0133051d004cc149c01330629004cc14a40133052d004cc14c40133074d004cc14fc013307d3004cc151401330737004cc011c0133078b004cc142401330501004cc13ec013304f5004cc13b4013304b1004cc1c4401330555004cc156c0133063d004cc12fc013306d7004cc14cc01330665004cc1894013304db004cc157401330143004cc05e40133019f004cc075c013301b5004cc06cc013301af004cc06c4013307d5004cc1d4c013306b1004cc01a40133056d004cc15cc01330577004cc0244013306a5004cc001c013306a7004cc031c01330189004cc079401330107004cc1b6c01330153004cc070c0133004103ab401ee00ca007b825d801ee0a46007b8373801ee0a3e007b828b801ee08aa007b8315801ee0d76007b8279801ee0e26007b8261801ee08b2007b8319801ee0952007b8037801ee0d82007b832b801ee0c76007b82ab801ee0df6007b828a801ee0a3a007b8293801ee0c52007b8294801ee0a5a007b8298801ee0e9a007b829f801ee0fa6007b82a2801ee0e6e007b8023801ee000a007b8260801ee0fa2007b8258801ee097e007b836b801ee0a66007b8264801ee0ed2007b83bf801ee0e0a007b83eb801ee0426007b80d0801ee033e007b80be801ee02ea007b83af801ee0d4e007b8344801ee031604988032c20a400cb00590032c1be400cb042b0032c148c00cb06e70032c147c00cb05170032c115400cb062b0032c1aec00cb04f30032c1c4c00cb04c30032c116400cb06330032c12a400cb006f0032c1b0400cb06570032c18ec00cb05570032c1bec00cb05150032c147400cb05270032c18a400cb05290032c14b400cb05310032c1d3400cb053f0032c1f4c00cb05450032c1cdc00cb00470032c001400cb04c10032c1dc400cb044d0032c118c00cb00030032c1ca400cb07d10032c12c400cb04bf0032c1b5c00cb05330032c207c00cb068f0032c132400cb07690032c1dfc00cb07050032c1f5c00cb02010032c084c00cb01a10032c019400f70689003dc126400f7007b004cc062c013306a503534019608aa00658360801960cae0065831d801960aae0065825f801960dae00658315801960d7600658279801960df60065828a801960a3a00658291801960a4e00658314801960a5200658296801960a6200658299801960fa200658258801960e9a0065829f8019608b200658319801960fa6006582a280196098600658254801960e6e00658373801960a3e0065828b801960ee20065802c8019608c600658414801960006006583948019608560065837c80196103e0065834780196099200658002801960ed2006583bf80196098200658382801960fae0065810980196104a0065802480196089e00658191801961002006583898019600de0065802380196090e006583db80ae200b30455002cc1b0400b30657002cc18ec00b30557002cc130c00b3062b002cc1aec00b304f3002cc1bec00b30515002cc147400b30523002cc149c00b30629002cc14a400b3052d002cc14c400b3074d002cc14fc00b30459002cc18cc00b307d3002cc151400b304a9002cc1cdc00b30047002cc001400b304c1002cc118c00b30825002cc20a400b30003002cc012400b30729002cc1f4400b304b1002cc1c4400b30555002cc156c00b3055f002cc158c00b30641002cc12fc00b306d7002cc14cc00b306e7002cc147c00b30517002cc199400b30625002cc136c00b306e5002cc14bc00b30741002cc1c0c00b30839002cc1fbc00b30565002cc108400b300d7002cc1c2c00b30257025c4011e000a004782608011e0a46004783738011e0a3e0047828b8011e08aa004783158011e0d76004782798011e08b2004783198011e0ee2004782278011e0986004782318011e104a004784148011e0006004780248011e0e52004782018011e085a004780988011e0ffa00478023812ea009302790024c09dc0d89) (ReplayFast.packedGroup 5 0x7b8297801ee0f2e007b8409801ee046e007b8128801ee0656007b825e801ee000a007b8032801ee0ed2007b8023801ee0982007b82a4801ee0aa2007b83c5801ee0a12007b8280801ee09f6007b827a801ee09da007b8375801ee0fa2007b8389801ee034e007b83d0801ee087e007b80c4801ee031a007b827f801ee0a9a007b8263801ee0482007b811e801ee0546007b8351801ee0d8a007b8272801ee0c72007b8230801ee02a6007b8129801ee08a6007b8327801ee05b2007b81e0801ee0e4e007b8322801ee0e4a007b830181b2200df04550037c1b0400df06570037c18ec00df05570037c130c00df062b0037c1aec00df04f30037c1bec00df05150037c147400df05230037c149c00df06290037c14a400df052d0037c14c400df074d0037c14fc00df04590037c18cc00df07d30037c151400df06e50037c118c00df08290037c000c00df07290037c113c00df06e70037c147c00df05170037c1dc400df08250037c012400df04030037c016400df07fd0037c0c8c00df052f0037c1e5c00df032b0037c12f400df00050037c204c00df00650037c1da400df04c90037c011c00df07130037c068400df07bb0037c064400df075f0037c1a2409fd004f80018013e0806004f82318013e104a004f84148013e0092004f822a8013e0c56004f83948013e08b2004f83198013e089e004f82918013e0dce004f828f8013e0a2e004f835d8013e09e6004f83b88013e00b2004f84098013e0ffa004f825d8013e046e004f81288013e07fe004f83608013e0cae004f831d8013e0aae004f82618013e0df6004f828a8013e0a3a004f82938013e0c52004f82948013e0a5a004f82988013e0e9a004f829f8013e0fa6004f82a28013e0dca004f81918013e0a5e004f83cb8013e0656004f839a8013e097a004f80028013e00ca004f83b48013e0992004f820b8013e008e004f82268013e0fa2004f83888013e0aaa004f82ad8013e0c7a004f83708013e0a9e004f82ae8013e00de004f8027801ee0876007b802d801ee0d22007b83af801ee0502007b8344801ee0522007b820d801ee057a007b82e6801ee0bb2007b8123801ee0e76007b82e0801ee0c2602b08027c1154009f06c10027c195c009f063b0027c155c009f04c30027c18ac009f06bb0027c13cc009f06fb0027c1454009f051d0027c148c009f05270027c18a4009f05290027c14b4009f05310027c1d34009f053f0027c1164009f06330027c1f4c009f05450027c011c009f08290027c118c009f00030027c1ca4009f06e70027c147c009f05170027c1dc4009f00590027c113c009f08250027c204c009f00650027c1324009f00050027c1da4009f00490027c100c009f07fd0027c0cac009f04bd0027c1b94009f03230027c14bc009f07970027c1c44009f05550027c156c009f063d0027c1574009f006f0027c08dc009f02510027c1304009f044d0027c1f44009f04bf0027c1b5c009f05330027c1b74009f07130027c069c009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b8279801ee0df6007b828a801ee0a3a007b8291801ee0a4e007b8314801ee0a52007b8296801ee0a62007b83a6801ee0a7e007b822c801ee0c66007b83e9801ee0a8a007b8372801ee08c6007b8414801ee0006007b8394801ee089e007b8373801ee0a3e007b828b801ee0ee2007b8412801ee0092007b8201801ee00b2007b83fe801ee0646) (ReplayFast.packedGroup 0 0x7b822a801ee0d82007b832b801ee0c76007b82ab801ee0986007b8315801ee0d76))))
def a7 : List (Nat × Nat) := [(35,0x7803000a2040), (36,0xb4050827c122084), (39,0x2e00f80780300090040), (44,0x78030015c040), (50,0xf803fc1c80b0057828813e08e), (55,0x2e00f00648300080030), (61,0x5c01f20f006483000d0040), (81,0xa603300d805c028013401e00b), (85,0x36396982f80fc04001f40d806102e016409203b)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f8319801be0ee2006f802c801be089e006f8412801be1026006f8032801be0992006f8360801be0cae006f831d801be0aae006f8261801be0df6006f828a801be0a3a006f8293801be0c52006f8294801be0a5a006f8298801be0e9a006f829f801be0fa6006f82a2801be0dca006f8024801be0806006f83fe801be0976006f8191801be0a5e006f83cb801be009e006f8109801be000a006f83b4801be0982006f825f801be0dae006f8299801be0e06006f83e8801be0962006f8023801be0f7a006f8059801be03fe006f8223801be0196006f806c801be0972006f812b801be046e006f8128801be0656006f825e801be0f16006f8284801be0a02006f827d801be09ea006f8276801be0dd6006f8389801be087e006f80c8801be031a006f827f801be098e006f8120801be053e006f8151801be0d46006f8272801be059e006f8230801be02a6006f8301801be0d920724802dc016400b70523002dc1b9c00b7051f002dc145c00b70455002dc18ac00b706bb002dc13cc00b70459002dc18cc00b70771002dc20a400b70463002dc000c00b70729002dc113c00b70825002dc204c00b706fb002dc145400b7051d002dc149c00b70629002dc14a400b7052d002dc14c400b7074d002dc14fc00b707d3002dc151400b704c3002dc001400b704c1002dc12fc00b706d7002dc14cc00b706e5002dc012400b70403002dc1ff400b704bb002dc0c8c00b7052f002dc1c0c00b70065002dc013c00b70213002dc032c00b7076b002dc132400b707d1002dc12c400b706c1002dc195c00b7063b002dc155c00b70797002dc1da400b70047002dc1ef400b700b3002dc075c00b70237002dc113400b70711002dc155400b7055b002dc18f400b7054f002dc157400b7005b0037c101c00df00c10037c010400df02bd0037c05ec00df06910037c1ce40ebd005b82618016e000a005b822a8016e0c56005b84148016e08c6005b80018016e0e52005b822c8016e0a46005b83738016e0a3e005b828b8016e0d76005b82798016e0c66005b83b88016e00b2005b82278016e104a005b84098016e00ca005b83b48016e07e6005b83608016e0cae005b837d8016e0a2a005b828e8016e0a4e005b83148016e0a52005b82968016e0a62005b83a68016e0a7e005b83888016e0aaa005b82ad8016e0c7a005b82ae8016e0992005b831d8016e0aae005b83e98016e0a8a005b83728016e0092005b82018016e0ffa005b825d8016e0646005b82978016e0f2e005b80278016e0426005b82608016e097e005b836b8016e0a66005b83818016e0fa2005b82588016e008e005b83de8016e0166005b80ff8016e088e005b806c8016e0972005b80da8016e0372005b811b8016e04a2005b81ff8016e0656005b825e8016e0f16005b82848016e0a02005b827d8016e09ea005b82768016e09ce005b83678016e0e26005b826f8016e0eae005b82e68016e02a6005b80ae8016e027e005b836d8016e0866005b80ec8016e0cda005b83648016e098e005b821f8016e0322005b81e78016e05a604fe8027c000c009f04030027c118c009f08250027c20a4009f00490027c1154009f062b0027c1ca4009f04590027c18cc009f044f0027c148c009f06e70027c147c009f05170027c1aec009f04f30027c1dc4009f00590027c204c009f07fd0027c12ec009f02370027c0944009f03ff0027c0cac009f07350027c0c8c009f044d0027c130c009f06fb0027c1454009f051d0027c149c009f06290027c1b84009f004f002dc01bc00b7007b002dc10ec00b7005b0048c066c0123075f0048c1a24012304990048c01f401230091004cc1dac013300990058c1b14016302470058c101c0163034f0058c0aec016305ab0058c1cec0163025b0058c1ce4016304230058c17f40bcd00998291802660dce0099828f802660a2e0099822a802660c560099835d8026609e60099822c802660c66009983b88026608c6009984148026600060099839480266089e00998412802660092009982018026600b2009983fe802660976009981958026600de0099826180266009e0099803d8026600b6009983af802660d12009980cd802661026009982268026609320099803e802660122009983b58026610320099821d80266046e009981288026607fe00998360802660cae0099831d802660aae0099837d802660a2a0099828e802660a4e00998314802660a5200998296802660a62009983a6802660a7e009983e9802660a8a0099837280266064600998297802660f2e009980028026609820099825f802660dae00998299802660e060099839a80266097a00998032802660ed20099826480266082e00998023802660a92009982a880266081a009983e880266096200998388802660aaa009982ad802660abe0099831f802660a6e0099836c802660dba0099833880266099600998267802660cca009983128026609b60099826b802660dc20099811d802660bc6009982ef802660c72009982698026604e20099813a8026604fe0099807f802660bf2009982dd80266056600998148802660a6a0099839d802660c3a009980e3802660772009982a6802660ee6009983d680266020e00998103807fa012300050048c1304012304bf0048c1b5c012304550048c18ac012306bb0048c13cc012306fb0048c14540123051d0048c148c012305270048c18a4012305290048c14b4012305310048c14cc012306e50048c118c012308290048c000c012307290048c1164012306330048c113c012306e70048c147c012305170048c1dc4012308250048c0124012304030048c0164012307fd0048c0c8c0123052f0048c1c0c0123032b0048c12f4012304c30048c204c012300650048c1da4012304c90048c1d340123053f0048c1f4c012305450048c1f44012306c10048c195c012307110048c15540123055b0048c157c0123063f0048c1484012302d90048c032c0123064f0048c146c012302170048c114c0123067d0048c1a8c012305610048c05440e61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x51802380146089a005183c5801460a12005182808014609f60051827a8014609da0051838980146033e005180d3801460f420051821f801460b360051827f801460d120051824380146017e005180288016e0d16005b80e98016e03aa005b810a8016e01e6005b83e28016e02ba005b80ff8016e086a005b80f48016e0b1e005b82c28016e020a005b82d08016e02aa005b80ca8064a009f04c30027c0014009f04550027c18ac009f08290027c118c009f00030027c1ca4009f04590027c148c009f06e70027c147c009f05170027c1aec009f04f30027c18cc009f07710027c0164009f044f0027c2094009f08130027c0194009f07690027c1324009f00490027c100c009f07fd0027c011c009f04c10027c1bec009f05150027c1474009f05270027c18a4009f05290027c14b4009f05310027c1d34009f053f0027c1f4c009f05450027c1f44009f04b10027c12fc009f06d70027c14cc009f05370027c1b64009f06e50027c1b04009f06570027c18ec009f05570027c12ec009f03230027c0cac009f02370027c14bc009f04bd0027c0944009f07030027c1e5c009f03ff0027c013c00b701b5002dc084c00b707bd002dc032c00b700d9002dc02cc00b704b9002dc07fc00b70447002dc01bc00b7066d002dc14e400b70267002dc016c00f7029f003dc0a8c059d005b822a8016e0c56005b835d8016e09e6005b837d8016e0a2a005b828e8016e0a46005b82938016e0c52005b82948016e0a5a005b82988016e0e9a005b829f8016e08b2005b83198016e0fa6005b82a28016e0986005b80028016e0982005b825f8016e0dae005b82998016e0dca005b82318016e1052005b80018016e0e52005b82278016e0dce005b828f8016e0a2e005b83b88016e104a005b80248016e0806005b802c8016e0ffa005b825d8016e0646005b82978016e0e06005b84098016e00ca005b80278016e0426005b80658016e081a005b82648016e0fa2005b82588016e0d82005b832b8016e0c76005b82ab8016e0f2e005b83b48016e008e005b83de8016e01b2005b825c8016e0a6e005b836c8016e036a005b81958016e097a005b80598016e03fe005b811b8016e04a2005b81ff8016e00de005b83368016e0a72005b81338016e04ea005b82f98016e00b6007b812b801ee0ed6007b835f801ee0372007b83d3801ee0e6a007b83c5801ee0a12007b8280801ee09f6007b827a801ee09da007b8273801ee0d9e007b8388801ee0aaa007b82ad801ee0abe007b831f801ee0dc2007b824c801ee04fa007b840c801ee0eb6007b81ba801ee00f6009181a78024604a6009182ea802460e760091839c80246084605e6803dc103400f70275003dc1b1400f704df003dc197c00f705e3003dc15f400f7027f003dc16ec00f7015d003dc0a4400f7073b003dc0ee40ee5006f802d801be08aa006f8315801be1052006f8231801be0006006f8394801be08b2006f8291801be0dce006f828f801be0a2e006f835d801be09e6) (ReplayFast.packedGroup 3 0x1460fa2005182588014608aa0051831580146105200518231801460006005183948014608b200518291801460dce0051828f801460a2e0051835d8014609e600518319801460ee20051802c80146089e0051841280146102600518032801460992005180df80146009e005182618014602f200518002801460982005180a180146084a00518360801460cae0051831d801460aae005182a7801460df60051828a801460a3a00518293801460c5200518294801460a5a00518298801460e9a0051829f801460fa6005182a2801460a96005182a4801460aa20051834e80146097e0051836b801460a6600518382801460ed2))))
def a8 : List (Nat × Nat) := [(39,0x780300090040), (40,0x17007803000f2040)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5450002c1524000b054b0002c1544000b00050023c1304008f00470025c0164009708130025c1ff4009700650025c1324009707690025c013c009707050025c1a740097005b0025c14ac0097031f0025c14bc0097004b0028c1ef400a301b70028c06ec00a302130028c108400a300b30028c1dac00a301ff0028c014400df01df0037c16a400df06db0037c03a402250051820b801460a92005182a8801460d4e005182a6801460872005180ba8014601d60051830e8014602da0051820880aca009700030025c100c009704630025c2094009708290025c0124009704550025c18ac009707290025c1164009706330025c113c009705230025c1b9c0097051f0025c145c009706bb0025c13cc009707710025c0164009708130025c1ff4009706fb0025c14540097051d0025c149c009706290025c14a4009706e30025c016c0097052b0025c092c009702510025c0fec0097052d0025c1b940097031f0025c14bc0097004f0025c1094009707230025c130c009706c10025c195c0097063b0025c155c0097054f0025c14c40097074d0025c14fc009707d30025c15140097054b0025c1524009705510025c0194009704c90025c1a74009700050025c1304009704bf0025c1b5c009705330025c1c14009707690025c011c0097044d0025c10340097078b0025c1424009705010025c13ec009704f50025c13b4009704e70025c1b3c009707d10025c19c4009704cb0025c1994009706250025c136c009704d50025c1344009705210025c012c00a301a10028c069c00a307810028c166400a301750028c1d7c00a306a70028c1a2400a302290028c08bc00a304990028c18e400a304cd0028c1b1400a304df0028c01f400a300770028c0ff400a3025d0028c03b400a3040b0028c051400a3065f0028c108400a302d90028c032c00a3051b0028c081400a302030028c082400a301e10028c03dc00a301130028c032400a306770028c040c00a300e702bf4012e009e004b822a8012e0c56004b835d8012e09e6004b837d8012e0a2a004b828e8012e0a46004b82938012e0c52004b82948012e0a5a004b82988012e0e9a004b829f8012e08b2004b83198012e0fa6004b82a28012e0986004b83738012e0a3e004b828b8012e0d82004b832b8012e0c76004b82ab8012e0096005180be8014602ea005183af801460d4e0051834480146031604988025c000c009704030025c118c009708250025c20a4009700490025c11540097062b0025c1ca4009704590025c18cc0097044f0025c148c009706e70025c147c009705170025c1aec009704f30025c1dc4009700590025c204c009707fd0025c1bec009705150025c1474009705270025c18a4009705290025c1b8c0097005b0025c14ac0097024b0025c0944009700510025c130c009706c10025c195c0097063b0025c155c0097054f0025c14b4009705310025c1d340097053f0025c1f4c009705450025c152c009705490025c1544009700650025c13240097069d0025c0014009707690025c105c009700470025c1134009707d10025c1c4c0097019f0025c1e84009704ff0025c1a24009704870025c012c00df006f0048c1dac0123007b0048c0acc0123061d0048c0a4c0123054d0048c193c012301870048c114c012304c70048c1a8c0cf9007b830a801ee0b6202848037c115400df062b0037c1aec00df04f30037c1bec00df05150037c147400df05230037c149c00df06290037c14a400df052d0037c1b9400df04630037c20a400df00030037c1ca400df04590037c18cc00df044f0037c1b9c00df051f0037c145c00df07710037c209400df00490037c100c00df00590037c1ff400df06e30037c016c00df052b0037c0c7c00df052f0037c014400df04c30037c1b0400df06570037c18ec00df05570037c153c00df05310037c1d3400df053f0037c1f4c00df05450037c152c00df05490037c154400df08130037c019400df04c90037c1a7400df00050037c130400df04bf0037c1b5c00df05330037c1c1400df004f0037c1f4400df04b10037c1c4400df05550037c156c00df055f0037c18fc00df02d90037c032c00df064f0037c083c00df04530037c19f400df06a30037c158400df01870037c1a9c00df04390037c071400df00eb00b64016e00a2005b80278016e084a005b80028016e0982005b825f8016e0dae005b822a8016e0c56005b835d8016e09e6005b837d8016e0a2a005b828e8016e0a46005b82938016e0c52005b82948016e0a5a005b82988016e0a66005b84148016e08c6005b80018016e0e52005b822c8016e0dce005b828f8016e0a2e005b83198016e0ee2005b802c8016e089e005b84128016e1026005b80328016e0992005b83828016e0986005b83b48016e0092005b82018016e0ffa005b80238016e0e9a005b829f8016e0fa6005b82a28016e0f16005b82848016e0a02005b827d8016e09ea005b82768016e0fa2005b83608016e0cae005b83888016e0aaa005b82ad8016e0abe005b831f8016e0a42005b82148016e067e005b834a8016e0ed6005b816c8016e0196005b83278016e0a36005b81068016e042e005b82298016e0cfa005b83518016e0ac2005b80a88016e031a005b80558057200a300050028c130400a304bf0028c1b5c00a304550028c18ac00a306bb0028c13cc00a306fb0028c145400a3051d0028c148c00a305270028c18a400a305290028c14b400a305310028c14cc00a308290028c118c00a300030028c1ca400a304590028c1b9c00a3051f0028c145c00a306330028c1dc400a300590028c113c00a308250028c204c00a300650028c132400a307050028c013c00a304c30028c1da400a300470028c1e2c00a305090028c140400a304fb0028c13d400a304ed0028c1f4400a304b10028c1b0400a306570028c1d3400a3053f0028c1c4400a305550028c156c00a3063d0028c157400a301430028c05e400a301bf0028c014400b701d7002dc06e400b70041002dc1f1400b7015d002dc16140ead) (ReplayFast.packedGroup 5 0x1530037c03fc020d00658024801960e520065820180196081a0065829780196064e0065837c801960596006581398019607360065838e80196049a006582d7801960ba60065831c80196047606c4802dc012c00b707d1002dc209400b70455002dc18ac00b70005002dc1c6c00b7045f002dc114c00b7064f002dc118c00b70829002dc000c00b70049002dc1ca400b706bb002dc13cc00b706fb002dc145400b7051d002dc148c00b70527002dc18a400b70529002dc14b400b706e5002dc1b9c00b7051f002dc145c00b70713002dc0ce400b70021002dc0b6400b704a9002dc016400b7004f002dc1efc0a5d005982018016608320059804b801660f8e04fe8025c011c009704bb0025c0014009708290025c11540097062b0025c118c009700030025c1ca4009708250025c1aec009704f30025c1bec009705150025c1474009705230025c149c009706290025c14a40097052d0025c14c40097074d0025c1bd4009706e50025c04c4009701210025c14f40097052f0025c200c1081004783e88011e104a0047822a8011e0c56004780028011e0e360047822f8011e08a6004783278011e08c6004784148011e0006004780248011e0e52004782018011e081a0047835d8011e09e60047837d8011e0a2a0047828e8011e0a46004782938011e0c52004782948011e0a5a004782988011e0e9a0047837a8011e0dca0047819b8011e100a0047820c8011e056e004781cd8011e0742004780238012e086e004b802580166024a00598028801660ed20059816d81bda00a304a90028c1e7400a304550028c18ac00a306bb0028c13cc00a305230028c1b9c00a3051f0028c145c00a306650028c189400a304db0028c1d0400a304510028c118c00a308250028c20a400a300030028c012400a307290028c103400a307d10028c12c400a304bf0028c1b5c00a306fb0028c145400a3051d0028c149c00a306290028c14a400a3052d0028c14c400a305330028c013c00a306f70028c132400a3077f00874013e0952004f83ce8013e08aa004f83158013e0d76004f82798013e0a46004f83738013e0a3e004f828b8013e0cca004f83128013e09b6004f83a08013e0fa2004f84128013e08a6004f83278013e08a2004f84148013e0962004f825f8013e0dae004f837d8013e0a2a004f828e8013e0a4e004f83148013e0a52004f82968013e0a62004f82998013e0842004f816d8013e021e04c88025c0b2c0a5d0047829e8011e0dfa082e8002c118c000b08250002c20a4000b00030002c0124000b04550002c18ac000b07290002c100c000b07d10002c12c4000b06bb0002c13cc000b06fb0002c1454000b051d0002c148c000b05270002c18a4000b05290002c14b4000b05310002c1d34000b053f0002c12fc000b06d70002c14cc000b06e50002c1b8c000b06e70002c147c000b05170002c1b04000b06570002c18ec000b05570002c153c000b04590002c130c000b06330002c113c000b07710002c1f4c000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x30027c0124009f07290027c1aec009f04f30027c148c009f06e70027c1e2c009f05090027c1404009f04fb0027c13d4009f04ed0027c1bac009f06710027c132c009f04cf0027c147c009f05170027c1994009f06250027c136c009f04d70027c12fc009f06d70027c1bec009f05150027c1474009f05270027c18a4009f05290027c14b4009f05310027c14cc009f06e50027c1c4c009f06c10027c0b6c009f02c50027c0b0c009f02c70027c1324009f07050027c0664009f00650027c10ac009f07410027c013c00df04190037c192c00df00970037c016400df04ff0037c0cc400df039d0037c0a9400df04bd0037c0ffc00df02410037c08f400df067b0037c139400df04d30037c047400df) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4c10027c012c009f00470027c12ec009f07d10027c2094009f04550027c18ac009f00050027c1c6c009f045f0027c114c009f064f0027c18cc009f04630027c20a4009f) (ReplayFast.packedGroup 0 0x9f04a90027c016c009f))))))
def a9 : List (Nat × Nat) := [(2,0x3c0180040), (35,0x6483000e2040), (37,0x6001c40a2040), (39,0x1800bf05702000e2040), (40,0x366100077030015c080028013c080030), (44,0x8b01a00b4051028012208e04201c406202f), (45,0xe106002000e2040), (50,0x49c0f105a028813e09a04882100e204e), (61,0x3bc16c0a80538288112026)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1783a08005e0cf60017808c8005e0ae20017832b8005e0c76001782ab8005e0e9a0017829f8005e0fa6001782a28005e0a92001782a88005e089a001783c58005e0a12001782808005e09f60017827a8005e09da001782738005e0d9e001783e88005e0962001783388005e09960017826a8005e09a20017836e8005e0e26001781fd8005e00ca001782668005e0086001780448005e0eaa0017802e8005e00d6001782028005e002e001d800e801a609fe00698353801a60a9a0069826f801a60a6a00698344801a60872006981c0801a60bae00698243801a60cba006981d3801a600a6006981a0801a6076203768032c115400cb062b0032c118c00cb08290032c000c00cb07290032c209400cb00490032c148c00cb06e70032c147c00cb05170032c1aec00cb04f30032c011c00cb04570032c18cc00cb07710032c113c00cb00050032c1d2400cb08010032c10b400cb03370032c12ec00cb06c10032c1bec00cb05150032c147400cb05270032c18a400cb05290032c14b400cb06e50032c0c9c00cb052f0032c12a400cb079d0032c0ce400cb04c10032c12fc00cb06d70032c14c400cb05330032c1c0c00cb03310032c12f400cb06650032c189400cb04db0032c1d0400cb067b0032c046400cb07d10032c12c400cb06710032c132c00cb04cf0032c135c00cb05ab0032c08a400cb04d30032c121c00cb00690032c00fc0111004b822a8012e0c56004b82318012e1052004b80018012e0e52004b84128012e0092004b82918012e0dce004b828f8012e0a2e004b835d8012e09e6004b80238012e08ae004b83198012e0ee2004b82278012e000a004b83a48012e1002004b82168012e066e004b825d8012e0d82004b837d8012e0a2a004b828e8012e0a4e004b83148012e0a52004b82968012e0dca004b81938012e0a5e004b83ce8012e0672004b82608012e097e004b836b8012e0a62004b82998012e0e06004b81988012e097a004b83328012e0c4a004b826d8012e0e82004b833d8012e0412004b83a68012e0a7e004b83e98012e0a8a004b83e88012e0962004b832b8012e0c76004b82ab8012e0fae04c88023c0014008f04630023c2094008f08290023c000c008f00490023c1154008f062b0023c1ca4008f040d0023c1f44008f071b0023c117c008f04530023c193c008f00470025c016c0097004b0032c112c00cb0065003ac0e6400eb0339003ac1da400eb02db037b4019608aa006583158019608c6006584128019610520065800180196000a0065838d8019608be00658229801960fa20065832780196008e0065802d801960096006582258019600920065839480196081a00658032801d60e160075816d801d60dee00758137801d60736006f8394801be0806006f838e801be049a006f83be801be0b5e006f82e98190a00cb04550032c18ac00cb04630032c209400cb08290032c000c00cb00050032c1c6c00cb045f0032c114c00cb07d10032c193c00cb00470032c016c00cb004b0032c012400cb04c90032c1da400cb06fd03d94016e0092005b83948016e081a005b820b8016e056e005b816c8016e00b2005b81cc8016e055e005b81568016e052e005b81648016e0c72005b82dc809d200b30049002cc1ca400b30403002cc1ee400b3071d002cc093400b303ff002cc1d7400b3004f002cc014400b306c5002cc091c00b305d3002cc16fc0c8900518206801460b9a005182ef801460ec2005182d7809d2009f04030027c0124009f07290027c0934009f071d0027c1a34009f022f0027c18e4009f023b03624012e00b6004b82608012e0096004f80238013e0976004f83e88013e104a004f822a8013e0c56004f80028013e0e36004f822f8013e08a6004f83278013e0962004f832d8013e08a2004f83198013e08c6004f84148013e0006004f80248013e0e52004f82018013e081a004f835d8013e09e6004f82918013e0dce004f83c58013e0a12004f82808013e09f6004f827a8013e09da004f825f8013e0dae004f837d8013e0a2a004f828e8013e0a4e004f83148013e0a52004f82968013e0a62004f82998013e0a3e004f828b8013e0cca004f83128013e09b6004f83728013e0d82004f82548013e009e00518032801460856005183a0801460f3a005183818014600b2005181cc801460662005181cf801460dee0051825e8014600a2006f8264801be0cf6006f8325801be012e006f83bf801be0f5e006f80b5801be023a006f8104801be03f2006f80fb801be0f8a006f80e3801be015e006f836d801be0112006f8336801be03be006f820a801be0ade006f8038801be07fe006f82c1801be00ea0674802cc115400b3062b002cc118c00b306bb002cc13cc00b306fb002cc145400b3051d002cc148c00b30527002cc18a400b30529002cc14b400b306e5002cc209400b30829002cc000c00b30005002cc1f4400b3071b002cc117c00b30453002cc193c00b3004f002cc019400b304a9002cc012c00b30049002cc1ca400b306e7002cc147c00b30517002cc1c4c00b300590037c01bc00fb039b003ec0e8400a1006f822a801be0c56006f8231801be0d76006f8279801be0a46006f8373801be0a3e006f828b801be0e26006f8412801be0006006f8414801be0e52006f8024801be0952006f802c801be00b6006f8260801be097e006f836b801be0df6006f828a801be0a3a006f8293801be0c52006f8294801be0a5a006f8298801be0a66006f8372801be000a006f83e8801be0e36006f822f801be08a6006f8327801be009e006f8032801be0e06006f83ce801be0cca006f8312801be09b6006f83a0801be0856006f8025801be008e006f825d801be0806006f8360801be0e3a006f83e3801be049a006f824c801be0eba006f825e801be0322006f833d801be036e006f8399801be0ebe006f8346801be045e006f831c801be047606c48032c012400cb07290032c103400cb052f0032c019400df06f90037c097c00df02630037c09bc00df06c50037c094c0c71) (ReplayFast.packedGroup 5 0x98360800260cae0009831d800260aae000983a6800260a7e000983e9800260a8a000982a4800260aa200098216800260a9e000982a5800260806000983c5800260a12000982808002609f60009827a8002609da00098375800260fa200098258800260e22000982aa800260ab6000982af800260c7e0009831e800260ce200098265800260cca000983128002609b60009826a8002609a2000982678002609ae00098210800260012001d816c8007605ba001d833f800760c9e001d82648007608a6001d834d800760cfa001d83eb80076042a001d8106800760412001d8105800760f8a001d833d800760f92001d83af800760d12001d800e8008e04a200238011801760c72005d8266801760476005d83238017609ca005d807d8017602a6005d836d80176027a015c8011c105c004705ab0011c09fc004704d30011c0ac4004705750011c1db40047029d0011c03ac0047060b02a340076082e001d8114800760516001d831c80076099a001d8158800760c8e001d814d8007601fa054c8004c1084001300050004c000c001304550004c18ac001304630004c20a4001307290004c2094001300490004c148c001306e70004c147c001305170004c1aec001304f30004c011c001304570004c18cc001307710004c113c001307490004c2004001303390004c1304001304bf0004c1b5c001306fb0004c14540013051d0004c149c001306290004c14a40013052d0004c14c4001305330004c1b94001303270004c14bc001307030004c0cc4001304bd0004c0cdc001304bb0004c10b4001306c10004c195c0013063b0004c155c0013054f0004c1d340013053f0004c1f4c001305450004c152c001304030004c1f44001304b10004c14dc001306d90004c19c4001304cb0004c1994001306250004c136c001304d50004c1344001304cf0004c135c001307130004c1484001304a90004c1d040013079d0004c19ec001301190004c04540013004b0004c1c2c001302db0004c1a140013064f0004c146c001304530004c19f40013045d0004c1f0c001300170004c0944001303ff0004c1e94001300890004c010c001300450004c00fc001304cd0004c1ac4001305470004c1d7c001305ab0004c03fc00130009000ec182c003b036d000ec1a24003b0247000ec1024003b0023000ec17bc003b03a7000ec1794003b0539000ec10fc003b0385000ec0ef406a50017822a8005e0c56001782318005e1052001780018005e0e52001784128005e0092001782918005e0dce0017828f8005e0a2e0017835d8005e09e6001780238005e08ae001783198005e0ee2001782278005e000a001783a48005e1002001782168005e066e0017825d8005e0d820017837d8005e0a2a0017828e8005e0a4e001783148005e0a52001782968005e0dca001781938005e0a5e001782548005e0f3a0017819c8005e09820017825f8005e0dae001782988005e0a66001783818005e06620017825e8005e0cca001783128005e09b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9828f800260a2e0009835d8002609e6000980238002608ae00098319800260ee200098227800260e92000984008002606720009826080026097e0009836b800260df60009828a800260a3a00098293800260c5200098294800260a5a00098298800260a660009837280026064e00098297800260e060009819880026097a0009819b800260976) (ReplayFast.packedGroup 1 0x26000a000980018002608aa000983158002608c600098414800260e520009841280026009200098291800260dce))))
def a10 : List (Nat × Nat) := [(4,0x6002fc100040), (11,0x2000f507703781800ae044810007c03b), (35,0x3000e2040), (37,0x1fc0c0040010007c02f), (39,0x6802d01600a9051027c122084), (40,0x1900be054028013e09d0470234112084), (44,0x1a00c805f02d01600af051027c122084), (45,0x3c41900bb05a02cc15e0a204f8244108071), (55,0x1a00be05b02c01440a004f825c122084)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1782318005e1052001783948005e104a001780248005e0a46001783738005e0a3e0017828b8005e0d76001782798005e008e0017822b8005e0c66001783b88005e089e001783a48005e10020017819c8005e0982001783e88005e002e004b816c8012e05ba004b83278012e0992004b82298012e0f96067c800bc1084002f0009000bc112c002f0005000bc000c002f0455000bc18ac002f0463000bc20a4002f0729000bc2094002f0049000bc148c002f06e7000bc147c002f0517000bc1aec002f04f3000bc011c002f0457000bc18cc002f0771000bc113c002f0749000bc2004002f0339000bc1304002f04bf000bc1b5c002f06fb000bc1454002f051d000bc149c002f0629000bc14a4002f052d000bc14c4002f0533000bc1b94002f0327000bc14bc002f0703000bc0cc4002f04bd000bc0cdc002f04bb000bc10b4002f074d000bc14fc002f07d3000bc1514002f044d000bc1f44002f04b1000bc19c4002f04cb000bc1994002f0625000bc136c002f04d5000bc1344002f04cf000bc135c002f0713000bc1b04002f0657000bc18ec002f0557000bc12a4002f0741000bc1e74002f067b000bc15c4002f0119000bc05c4002f00170025c1324009702df0025c1f2c0097021b0025c1184009704c70025c114c009702c50025c0b0c0097004b0032c16ac00cb001d0032c134c00cb03910032c206c00cb005d0032c121c00cb003f0032c014c00cb00890032c01b400cb06a70032c07141079005d82d5801760006005d80028017608aa005d83158017608c6005d8414801760e52005d8412801760092005d8291801760dce005d828f801760a2e005d835d8017609e6005d80238017608ae005d8319801760ee2005d8227801760e92005d8400801760662005d8226801760806005d8344801760452005d824c8017604a2005d803f801760bca02468025c18e4009704cd0025c010c009700890025c01dc009704ff0025c08f400970383015240076008e001d822b800760c66001d8002800760006001d822a800760c56001d8231800761052001d839480076104a001d8024800760a46001d8373800760a3e001d828b800760d76001d8279800760ee2001d8227800760e92001d8400800760672001d8260800760012001d83e58007608c2001d8228800760436001d826380076043e001d826280076085a001d819b800760976001d8360800760df6001d828a800760a3a001d8293800760c52001d8294800760a5a001d837280076064e001d8297800760952001d83ce80076097e001d836b800760a62001d8299800760e06001d819880076097a001d8332800760c4a001d826d800760e82001d833d8007602e2001d808c800760ae2001d83a6800760a7e001d83e9800760a8a001d8226800760fa2001d8258800760ce2001d826580076099e001d826b800760cae001d831d800760aae001d82d58007609a6001d800e8012e090e004b801f8012e00a6004b80448012e00da004b83538012e038a083c800ec1154003b062b000ec1aec003b04f3000ec1bec003b0515000ec1474003b0523000ec149c003b0629000ec14a4003b052d000ec1b94003b0003000ec0014003b0463000ec20a4003b0729000ec2094003b0049000ec1b9c003b051f000ec145c003b0047000ec115c003b0633000ec1dc4003b044f000ec1d24003b0801000ec0c9c003b052f000ec0cc4003b04bd000ec19c4003b04cb000ec133c003b0665000ec1894003b04db000ec135c003b05ab000ec134c003b00ff000ec10b4003b0337000ec12ec003b06c1000ec12a4003b079d000ec0ce4003b04c1000ec12fc003b06d7000ec14c4003b0533000ec1c0c003b0741000ec19ec003b0119000ec0474003b0571000ec0024003b044b000ec195c003b063b000ec155c003b074d000ec14fc003b07d3000ec1514003b0549000ec1544003b044d000ec100c003b078b000ec1424003b0501000ec13ec003b04f5000ec13b4003b04e7000ec1b3c003b07d1000ec12c4003b0537000ec1b64003b0689000ec0dcc003b0229000ec1264003b03a7000ec0944003b007f000ec0204003b0077000ec0dfc003b0247000ec041c003b0089000ec1534003b05cd000ec055c003b014d000ec0294003b00af000ec02b4003b04df000ec14e4003b05f303a34005e08aa001783158005e08c6001784148005e0006001783948005e104a001780248005e0a46001783738005e0a3e0017828b8005e0d76001782798005e008e0017822b8005e0c66001783b88005e089e001780028005e0e92001784008005e085a0017819b8005e0976001783608005e0df60017828a8005e0a3a001782938005e0c52001782948005e0a5a001783728005e064e001782978005e0952001783ce8005e0672001782608005e097e0017836b8005e0a62001782998005e0e06001781988005e097a001783328005e0c4a0017826d8005e0e820017833d8005e0232001782108005e0012001782258005e0cae0017831d8005e0aae001782a78005e0e9a0017829f8005e0fa6001782a28005e0a96001782018005e0fa2001782588005e0ce2001782658005e09aa001782688005e099e0017826b8005e0e26001782908005e0e160017816d8005e0d0a001783278005e0a36001782298005e0cfa0017822e8005e002e001d81288007607fe001d83d2800760112001d8208800760086001d802280076007e001d8266800760a8e001d83af800760b56001d83058007606da001d834480076048e001d814880076074e001d82e6800760836001d815e80076087e001d835180e12001305230004c1b9c0013051f0004c145c001304550004c18ac001306bb0004c13cc001300470004c115c001306330004c1dc4001300050004c118c001308250004c20a4001300030004c0124001307290004c0024003b0023000ec1c2c003b001d0025c19fc05d1002382068008e04de002381388008e0ede0023838f8008e0da20023812a81b12003b04a9000ec1f44003b04c9000ec1dfc0095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9832880026075a0009821c8002606e203688002c10b4000b04290002c0424000b07350002c0694000b043b01794000e08aa000383158000e0d76000382798000e08c6000382918000e0dce0003828f8000e0a2e000384128000e105200038001800160e520005800280026008e0009822b800260c66000983b880026002e00098004800760cfe02e88004c1f44001308250004c11540013062b0004c011c001304570004c18cc001300050004c000c001304630004c20a4001307290004c0124001305230004c1b9c0013051f0004c145c001306bb0004c13cc001307710004c113c001307490004c2004001303390004c130400130009000ec005c003b0023000ec1c2c003b04c9000ec1f2c003b0461000ec114c003b064f000ec1b04003b0657000ec18ec003b0557000ec153c003b06fb000ec1454003b051d000ec149c003b0629000ec14a4003b052d000ec14c4003b074d000ec14fc003b07d3000ec1514003b054b000ec1524003b0551000ec1b94003b0327000ec14bc003b069b000ec1e0c003b04bf000ec1b5c003b0533000ec1c0c003b0331000ec12f4003b0337000ec12ec003b042d000ec1134003b04b1000ec19c4003b04cb000ec1994003b0625000ec136c003b04d5000ec1344003b04cf000ec135c003b0713000ec12a4003b0741000ec19ec003b0571000ec0464003b0171000ec012c003b05ab000ec134c003b001d0029c121c00a7003f0029c014c00bb0089002ec01b400bb06a7002ec07141079001d822a800760c56001d8231800761052001d8001800760e52001d8412800760092001d8291800760dce001d828f800760a2e001d835d8007609e6001d80238007608ae001d8319800760ee2001d822780076000a001d83a4800761002001d83e880076002e001d8011800760e16001d8264800760f06001d8389800760ce2001d8265800760cca001d83128007609b6001d826a8007609a2001d825880076089a001d8360800760cae001d831d800760aae001d82a7800760df6001d828a800760a3a001d8293800760c52001d8294800760a5a001d8298800760e9a001d829f800760fa6001d82a2800760a96001d82a4800760aa2001d837280076064e001d8297800760d36001d819c800760982001d8004800760f96001d82308007608a6001d8327800760952001d83a080076085a001d825f800760dae001d8299800760e06001d82b880076066e001d825d800760662001d825e800760cf6001d808c800760096001d800e801760722005d82d5801760412005d8228801760436005d8263801760896005d8201801760d12005d81148017600ba0065824c8019604a20065803f8019600ee00658123801960112006582f180196015e006581e780196088e01f48025c1ca4009704030025c1034009706390025c1334009702630025c010c009702750025c197c009700890025c174c009700770025c09440097023d027f4005e0012001780028005e00060017822a8005e0c56) (ReplayFast.packedGroup 2 0x260d960009821580026085a0009818a8002608b20009831980026089e000982268002604f6000983448002609b2000982378002608d2000983668002609ba00098312800260d620009802f80026011a000980d780026000a000983838002605ee0009817c800260da2))))
def a11 : List (Nat × Nat) := [(1,0x180040), (2,0x2e00f0072032418c08804202000e206e0288134090030), (4,0x2b503fc1e00ee067831815c0a9053028812008804202000e206e028812007c030017804001c006), (17,0x1a506f02f81680a2050027c11c084)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6668004c0b44001302d70004c1004001306630004c1b2c001304550004c18ac001306bb0004c13cc001304590004c1af40013050b0004c140c001304fd0004c13dc001306330004c1afc001306710004c132c001304210004c000c001306c10004c195c0013063b0004c155c001306fb0004c0fe4001305b30004c16b400130009001ec12cc007b0513001ec11b4007b04b5001ec11fc007b06d7001ec1b7c007b0519001ec027c007b0017001ec1994007b0701001ec1c4c007b0511001ec147c007b06b7001ec1894007b0509001ec1494007b00db001ec136c007b0501001ec18a4007b041b001ec1354007b06b1001ec13ec007b0529001ec1344007b04f5001ec14b4007b06e3001ec13b4007b0531001ec139c007b074d001ec14cc007b06cf001ec14fc007b06f5001ec1f7c007b0497001ec1a24007b0485001ec0314007b0791001ec030c007b04b7001ec1514007b0743001ec201c0a79000981fc8002608aa00098315800260d76000982798002608b20009835e800260a16000982818002609fa0009827b800260c660009831a800260802000983388002609960009821080026000600098360800260cae0009831d800260012003d82a9800f608ea003d82ac800f60136003d800b800f60e22003d829f800f60e9a003d8298800f60a5a003d8294800f60c52003d8292800f60a3e003d83c5800f60a2e003d8284800f60cca003d8280800f60c4a003d827d800f609b6003d827a800f60d62003d8276800f6007a004782518011e0d12004782488011e016e0047801f8011e01b6004780728022a007b0003001ec026c007b005f001ec1ab4007b00e5001ec036c007b00dd001ec02e4007b00d503ab4002607f200098200800260cc6000983658002608aa00098315800260d76000982798002608b20009835e800260a16000982818002609fa0009827b800260ce2000982658002608420009800180026013a00098004800f6008e003d8007800f60116003d8046800f6007e003d827c800f608f2003d8233800f60ec6003d800b800f60c4a003d826d800f60d62003d83ec800f60ade003d82bc800f60022003d8015800f601c2003d80548036a001f04550007c18ac001f06bb0007c13cc001f04590007c1af4001f050b0007c140c001f04fd0007c13dc001f04ef0007c18cc001f06490007c1134001f00030007c024c001f00e50007c06bc001f00350007c0684001f019f0007c005c001f00110007c1c64001f059b0007c003c007b00dd001ec021c007b0587001ec015c007b048d001ec19cc007b003d03374011e00060047804e8011e08aa004783158011e0d76004782798011e0d7a004782858011e0a060047827e8011e09ee004783198011e0c6a0047801c8011e01c6004780728011e0116004780468011e008a0047801f8011e00620047827c8011e08f2004782338011e0906004783b18011e026a004780998011e025e0047800b8011e0d02004783128011e091e004782448011e09160047826d8011e0dd2004783ed8011e1012004782288011e08ba067c801cc13bc00730003001cc00d400730135001cc04cc0073012f001cc005c007300db001cc02dc007300bb001cc123c00730489001cc122c00730493001cc0f9c0dd100358001800d609b200358232800d608ce00358366800d6016e00358312800d601b600358017800d6005a06668004c000c0013009d0004c16b4001305b50004c0fe4001304550004c18ac001306bb0004c13cc001304590004c1af40013050b0004c140c001304fd0004c13dc001306330004c18d4001304010004c19c4001304cb0004c1084001306c10004c195c0013063b0004c155c001306890004c0024006b0033001ac022c006b008d001ac0114006b0031001ac13fc006b0469001ac11ec006b06f1001ac1414006b0017001ac1424006b04fb001ac1e2c006b04f5001ac1494006b04ed001ac18a4006b04e7001ac14a4006b04e1001ac14b4006b0625001ac14c4006b04db001ac1d34006b06b1001ac1f64006b053f001ac01b4006b07db001ac1a9c006b0451001ac15140e1d0033822c800ce0c6600338344800ce08260033822a800ce0c560033835d800ce09e60033835e800ce0a1600338281800ce09fa0033827b800ce089a00338001800ce01ca003380d7800ce0342003380cf800ce087600338148800ce08360033806d800ce01be0033800b800ce010a04688004c1164001306330004c113c0013044d0004c09ec001306890004c000c0013009d0004c16dc001303f90004c1004001306630004c1b2c001304490004c11540013062b0004c1aec001304f30004c1af40013050b0004c140c001304fd0004c13dc001304ef0004c13a4001304e30004c189c0013042b0004c10840013042d0004c0c54001300090019c04cc006701310019c04ac006700f90019c1364006704690019c11cc006704710019c1374006702f70019c0be4006706b10019c1b44006706510019c017c006703ad0019c0234006703e10019c06bc006703e50019c06940067018f023b40026080200098331800260d9600098215800260b6e0009821680026062a0009822c800260c660009822780026089a0009813d800260d120009800180026013a000982d6800260b6a000981fc8002608aa00098315800260d7600098279800260d7a00098285800260a060009827e8002609ee000982778002609d200098271800260c4e000982108002600120033809a800ce025e0033800b800ce003a00338045800ce011a00338022800ce006200338250800ce09360033824e800ce0dd20033817c800ce07a200338328800ce06e203688018c113c0063044d0018c1b04006306bb0018c00e4006300610018c017c0cd5001d822c800760c66001d8344800760826001d8226800760006001d807280076035e001d806d8007601ba001d820d800760176001d8148800760876001d80d280076010a001d824d8007606ea04a4800bc00c4002f0035000bc00cc002f04eb000bc13c40ead) (ReplayFast.packedGroup 5 0x18315800060d76000182798000608b20001835e800060a16000182818000609fa0001827b800060c660001831a80006080200018001800060d820001832b800060c7600018000800560aa60015825a8005608ea00158240800560ab20015800b800560e220015829f800560e9a00158298800560a5a00158294800560c5200158292800560a3e001583c5800560a2e00158284800560cca00158280800560c4a0015827d8005609b60015827a800560d6200158276800560036001580218005601160015804a8005601ca001580158005601b60015806e800560b020015805c81d5a000304550000c18ac000306bb0000c13cc000304590000c1af40003050b0000c140c000304fd0000c13dc000306330000c1afc0003044d0000c1004000300030000c0094000305130000c11b40003047f0000c1b7c000300170000c1994000305110000c1adc000306250000c1424000300db0000c0374000304db0000c14040003041f0000c1ac4000304fb0000c13d4000304ed0000c0004002b0497000ac1a24002b02a5000ac1214002b043f000ac0154002b004d000ac0694002b01af00454000600f2000180418000601aa00018046800060eae0001804980006000200148012c1004004b06630012c1b2c004b04550012c18ac004b06bb0012c13cc004b00250014c003c0053008b0014c010c0053003f0014c1ac4005304f90014c136c0053076303124003e08aa000f83158003e0d76000f82798003e08b2000f835e8003e0a16000f82818003e09fa000f827b8003e01ca000f801c8003a004b04010012c1154004b062b0012c1aec004b04f30012c1164004b06bd0012c142c004b05030012c13f4004b04f70012c13bc004b002f0012c1074004b06330012c1924004b044d0012c104c004b00250014c022c0053008d0014c010c005300450014c19e4005300310014c00ec005300730014c19cc0053059700384009608b200258319800960d12002580018009608aa00258315800960d7600258279800960d7a00258285800960a060025827e8009609ee0025800b80096083a00258324800960c6a00258200800960cc60025804a8009601ca0025806d8009601ba0025805c80096083e00258166800960c9a0025805380096008e0025824f8009608f600258015800960052002582ca800960b020025833480096004a066e8023c000c008f00e50023c0374008f01af0023c024c008f04590023c18cc008f044d0023c10ac008f04550023c18ac008f00850023c020c008f01a10023c0054008f042d0023c04cc008f03fb0023c0c54008f001d0023c18640cc1003d8001800f608aa003d8315800f60d76003d8279800f60e42003d8333800f601aa04fe8017c13a4005f04e30017c189c005f00030017c1364005f04650017c1b34005f04dd0017c1894005f06b10017c006c005f00430017c022c005f00950017c0394005f002d0017c00ac005f00db0017c0374005f05810017c02e40ccd002d8017800b6005a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d70000c1084000300030000c11540003062b0000c0024000306390000c0ff4000305bd0000c1714000305c30000c171c00030001000ac0274002b009b023a4000608aa) (ReplayFast.packedGroup 0 0xc0b440003))))
def a12 : List (Nat × Nat) := [(0,0x7f83c01dc0c005f82ec1600ae050027812008f04202000dc02f), (7,0x9783fc1e00de06002a014009e04802000e206e01f00dc06000e), (11,0x5bc04f0104042011), (14,0x4bc1e00c005802a414c08804001c40dc04801f00dc060020), (22,0x5a82bf810404201f), (23,0xb500c0057027812008003700f806e030017804001c00a), (24,0x70034a06601780b4056006), (25,0x4bc1e00c005802a414c09e0480220100071037014007c030), (26,0x16a02800c0054027812008001f00dc060010), (28,0x16f02800ff06f03001500a004f024010007102880f806e030), (30,0xb5057f06002b007a018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b000ac0044002b00db000ac0024002b00b7000ac1254002b0689027c400460a6e0011836c800460e5e001183128004609b6001182358004608fa001180718004601c2001183d8800460056001183c7800460b2a001183fa80046095a0011829c80046025e001181a98004606aa052a8005c1154001706350005c141c001706f30005c1e2c001705250005c18a4001705290005c1b8c001706710005c132c001704cf0005c1cbc001706250005c136c001704d70005c000c0017046b0005c027c001706bb0005c1ddc0017047d0005c1004001706630005c1b2c0017042b0005c1084001705ab0005c16cc001705b70005c134c0017000b0008c13e4002300b70008c036c002300e30008c0384002307b10008c1d3c0023078f0008c10b4002301330008c04bc002304ad0008c0c54002304ab0008c14ac002306e90008c0bdc002303d10008c1b440023042f0008c0d0c0681000b829b8002e0a76000b829f8002e0db2000b80018002e013e000b831a8002e089e000b82268002e0856000b822a8002e0d82000b832b8002e0c76000b82ab8002e0c56000b83448002e04f6000b827f8002e0d52000b8005800460a8a001182a4800460aa2001180048004601c600118070800460306001183d88004600220015821680056025e0015818a800560a56001582138005605ee0015817c800560a72001582a6800560b2600158033800560316017e8004c000c001300db0004c0374001300b90004c03540ead) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb829f8002e0a86000b82a28002e0d56000b83a88002e0a82000b82348002e006e000b8344813e2000302d10000c0b5c000304010000c198c000306cb0000c11540003062b0000c1aec000304f30000c1164000306bd0000c142c000305030000c13f4000304f70000c18cc000306350000c19c4000304cb0000c1084000300030000c0004001704a70005c11f40017072f0005c141c001707770005c12bc0017046b0005c1894001706f30005c14340017009f0005c005c001704db0005c1e2c001705010005c1bc4001704d50005c1494001704fb0005c1bbc001704d10005c18a4001704f50005c14a4001704ed0005c1bb4001706e30005c002c002b0639000ac1334002b05c3000ac171c002b) (ReplayFast.packedGroup 1 0xb82798002e09b2000b83668002e0c4a000b83328002e0ec6000b828b8002e0a3e000b82928002e0c52000b82948002e0a5a000b82988002e0e9a))))
def a13 : List (Nat × Nat) := [(0,0x3fc1e00ee06002fc1760b0057028013c090047821010006e), (4,0x5a60a0030010003e01b80c005a020), (5,0x74238c06941680a5051024010806a0330094044010), (8,0x1b1cb4c24c10f05041f40de06502b813c09a04801c407c030017008002c00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s14 := by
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
  exact h14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1062 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1062 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1062 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1062 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1062 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1062 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1062 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1062 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1062 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1062 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1062 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1062 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1062 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1062 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1062 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1062 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1062 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1062 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1062 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1062 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1062 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1062 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1062 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1062 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1062 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1062 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1062 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1062 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1062 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1062 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1062 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1062 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1062 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1062 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1062 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1062 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1062 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1062 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1062 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1062 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1062 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1062 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1062 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1062 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1062 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1062 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1062 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1062 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1062 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1062 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1062 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1062 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1062 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1062 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg54 : ∀ i : Fin 25, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1062 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoute (i : Nat) (hi : i<3481) : outRef i%2≠0 → outRef i/2<1062 ∧ newAt (outRef i/2)=i := by
  by_cases he0_27 : i<1728
  · by_cases he0_13 : i<832
    · by_cases he0_6 : i<384
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := newRoutePg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := newRoutePg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newRoutePg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_4 : i<256
          · have h := newRoutePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := newRoutePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newRoutePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
        · by_cases he6_7 : i<448
          · have h := newRoutePg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases he7_8 : i<512
            · have h := newRoutePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newRoutePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases he9_11 : i<704
          · by_cases he9_10 : i<640
            · have h := newRoutePg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := newRoutePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases he11_12 : i<768
            · have h := newRoutePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := newRoutePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases he13_20 : i<1280
      · by_cases he13_16 : i<1024
        · by_cases he13_14 : i<896
          · have h := newRoutePg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases he14_15 : i<960
            · have h := newRoutePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := newRoutePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
        · by_cases he16_18 : i<1152
          · by_cases he16_17 : i<1088
            · have h := newRoutePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newRoutePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
          · by_cases he18_19 : i<1216
            · have h := newRoutePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := newRoutePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
      · by_cases he20_23 : i<1472
        · by_cases he20_21 : i<1344
          · have h := newRoutePg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · by_cases he21_22 : i<1408
            · have h := newRoutePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := newRoutePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
        · by_cases he23_25 : i<1600
          · by_cases he23_24 : i<1536
            · have h := newRoutePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := newRoutePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases he25_26 : i<1664
            · have h := newRoutePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newRoutePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
  · by_cases he27_41 : i<2624
    · by_cases he27_34 : i<2176
      · by_cases he27_30 : i<1920
        · by_cases he27_28 : i<1792
          · have h := newRoutePg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases he28_29 : i<1856
            · have h := newRoutePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newRoutePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
        · by_cases he30_32 : i<2048
          · by_cases he30_31 : i<1984
            · have h := newRoutePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newRoutePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
          · by_cases he32_33 : i<2112
            · have h := newRoutePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newRoutePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases he34_37 : i<2368
        · by_cases he34_35 : i<2240
          · have h := newRoutePg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := newRoutePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newRoutePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
        · by_cases he37_39 : i<2496
          · by_cases he37_38 : i<2432
            · have h := newRoutePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newRoutePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
          · by_cases he39_40 : i<2560
            · have h := newRoutePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newRoutePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
    · by_cases he41_48 : i<3072
      · by_cases he41_44 : i<2816
        · by_cases he41_42 : i<2688
          · have h := newRoutePg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases he42_43 : i<2752
            · have h := newRoutePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := newRoutePg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases he44_46 : i<2944
          · by_cases he44_45 : i<2880
            · have h := newRoutePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := newRoutePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
          · by_cases he46_47 : i<3008
            · have h := newRoutePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := newRoutePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
      · by_cases he48_51 : i<3264
        · by_cases he48_49 : i<3136
          · have h := newRoutePg48 ⟨i-3072,by omega⟩
            rw [show 3072+(i-3072)=i by omega] at h
            exact h
          · by_cases he49_50 : i<3200
            · have h := newRoutePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := newRoutePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
        · by_cases he51_53 : i<3392
          · by_cases he51_52 : i<3328
            · have h := newRoutePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := newRoutePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
          · by_cases he53_54 : i<3456
            · have h := newRoutePg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · have h := newRoutePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3481 → wantedMask (newAt (0+i.val))=get4 s14 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3481 → wantedMask (newAt (64+i.val))=get4 s14 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3481 → wantedMask (newAt (128+i.val))=get4 s14 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3481 → wantedMask (newAt (192+i.val))=get4 s14 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3481 → wantedMask (newAt (256+i.val))=get4 s14 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3481 → wantedMask (newAt (320+i.val))=get4 s14 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3481 → wantedMask (newAt (384+i.val))=get4 s14 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3481 → wantedMask (newAt (448+i.val))=get4 s14 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3481 → wantedMask (newAt (512+i.val))=get4 s14 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3481 → wantedMask (newAt (576+i.val))=get4 s14 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3481 → wantedMask (newAt (640+i.val))=get4 s14 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3481 → wantedMask (newAt (704+i.val))=get4 s14 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3481 → wantedMask (newAt (768+i.val))=get4 s14 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3481 → wantedMask (newAt (832+i.val))=get4 s14 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3481 → wantedMask (newAt (896+i.val))=get4 s14 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3481 → wantedMask (newAt (960+i.val))=get4 s14 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 38, newAt (1024+i.val)<3481 → wantedMask (newAt (1024+i.val))=get4 s14 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1062) : newAt i<3481 → wantedMask (newAt i)=get4 s14 i := by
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

end C6Carry
open Replay ReplayFast C6Carry
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := newRoute i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
