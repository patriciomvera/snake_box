import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x14b855c15045bf1721228171c5bc13244cb488922144d438d0e3ce450e483b00e74f4d39e81b93d282673d042663cfce8d0530e86052ce840bc03250c34a1e233c7b81edc1ac06b41ae23788da236024c092c8c822f48bc0914091024881104c812d04a07d704941241f14120047c7bc else 0x29bcb462d0513329b10ee299d0ed63fd1114440a6963e8b13443d0eab802df3b7508643c5c883219486c21988e724108fb3dad6c423e8f6ab7cadd35f6475d39587621d987702014eb75ae4eb5200c6f71be96b25ac6df1b74863218d0efe18d466b191d2383d5c6c3b74452a14ace4b) else (if page < 3 then 0xb92edf5b7583f40fd84070ffded41161d1e07202900a35daa0a1dd930a15d8b02a416e74f9d39059816574a9d250591d24748ee28b876e01b7d2dd5b69555132cccb9547551c32c553b64055193308cbf32c8cb84e84c605f74c644df537c317939e4e6d7d74ded3935f3537a67dd138 else 0x80a22418d5c9807b58bee8d68bea2e41ed12f31eb52f2e23a7accbdc7b0a2f42f6a2f37b0622988a2e4fb7688a5226889724bc91d76d1db324addb9b9b6237741c79c1e51d4d752dd48b9b2e4db7dedd884b06871ab8697b9aee1fb80edd715b058f15e85e1b799f3913444d57cbdf2d)) else (if page < 6 then (if page < 5 then 0x47391cd45dd1d0473ee9aba02e6fb942e2eb7eaddb35f6162360cda13658d8a374a17637521798d50dcf85ccdd7375a17b85ea35637421748ec0dd385de352903e40684ba118335a40c334e12b33261283332302845e38f8f0603531ca24d80823ba31e4c7180ba24a31d6247807e38b else 0x608d838896184a899d82260dd847898984389798429afaeacba6ee96ba22e81b9c2e51b8bee24b822dfbb771622589964858e962f96ee08551355cb851159656de13856ea13b571614256555be8502deb4b313e25022041503d3e1501d3e0502e044502a5667bd917945e256f474d176) else (if page < 7 then 0x8f2adef68c5a328e6659d693a39796726c5baeeeadba72e97ba26e82b9c6e52b8c2e25b826dfcb776dad66e234467759d866e99ce670da128d7635e95ee36395e26de9c2d87a61ed97a8c9195765a631265ce31a65e595665a23119c3d9778c75972badae79b6721d25c798246136269 else 0xa886a201ad459772a9c9f728e4dd729a4ea9a69ca8938a4ed9a724f29a86783bb12ec3baf6eafba7ae8bba12e73b952e32b89ee0bb7faddf8f95b1c6c61b156c51b0698526179046715984aec2baf2eaeba62e8aba0ee72b94ee31b82adfdb77a39d6a1da8169f9a7c6afa3c49badacc))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xad69a276872a84ad76a7dafc6a83ad72bdbaa02b59af698b963798ba62f5993661aa636646a61a8597645e317686181855a8e6ba7a7b94b952e95dd57a15dca7f134450a541fa7869494808ca0312693e27109c627e09ca277c9d43072a1da8708ad2502a52a93aa4d2120847a894846 else 0x7c5ac517761dd67756c6a7589d60757ec52702dc1d7065c127039cda7362c037376bb97366c04b082c026c9db2c6ca2ba3ae96bf4ae85b70ab15b69ae9aac0ab0aba2b056ba46a3eaa56b8aaa7ae42aa26b7abe2aa92b8caf86c13ae3abe0687aa7f6876a85ad7aa7eaa0aa7caf7aa81) else (if page < 11 then 0x8dcea8cb232a92b22ea8fb3b6c888b8a2b58b022bda9a6a6fa9a2a66b1eea6bb3d621887e620787ee1fe89d6a3fa916a3eb196a3cb18aa41864e1c1b3720e8837aa058552a02855ea04b1ce159800dfcf7f45fe67f829e6819ac5f81a2c9eb169f667d8ec99a52de6c78ede3c7919e41 else 0x9526585961e58bad9eb66adb2c93ab924b992d24b092ba4ff94023f68fd2acbab1ecc0b406cbe9092acd90a2cc390aeacab40acbfb306d008e963a4aaaeaadb2c2aaf8f72aaab2ce3dfb3d2cafb2cacf3b2bad15b2c6cf28dfe3718db6a8e8dc2a94aa3636eaa46a8baa4236f8deaa93)) else (if page < 14 then (if page < 13 then 0x9ee67b8b476c009dd27739dbe7729dc67929e5ad0e9e52797b43ed4c9c1a7049c0671aafeabf9b422d6d9b6a6d99b526d59bba6f19bd2be69beabecb3eabb39a2e6899a1a6b49acad499acecd2b52acd4b55ed4897de5f3987e623988abaaaec2cc996ce5abae52b9ab2e65529532548 else 0x67aabed63a2bd9af16b9c53eab844d5eb72ad4eb35ac5ca05a9208b3a8687aebb22ec9bb42ed8bb6eedcbb82ee5a1eec3bb0f2c3fb4c2c3db102c42b58ac41b4cad34b58ec44b4d6d73a17a855a152851a18ec30a1aec32b57a809a00e8019ffe817a062c23b09ac24b0a6d599e867a2) else (if page < 15 then 0x4230c0f3008c012ff4baf2e64b962d58ac82b08a8a2a08a682992878b5de860b5da80bb5d2d729e0ad6f9c26d6b9b76696b5725fcb55a5b9b51e558b4be4d4b49e3feb47a3adb426351b3ee2ecb3ae226b36acba8436ca98032c987caac8279dac69760ac4e7459c33b0b5b336a62c01 else 0x10f45f216e842d1b986c110b85a61ba46cf1af46b908e423717fc5ce16bc10f043410b119844810d043204000fe03f022c08a822809c0252093823b089c15604b8127043010a39080b0bd1ef46bcc2f27bc86f1e9cf6b0d73fd340a834725a71c4f77bf5ee44f191b244210ae427d093)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x4a55f5a4a525994a4e5953e1ddc83e65dc794d253094b4ee87555d549470ee69462516966e53694c651e86c5f438e3638a85f5ea57a8e019805de83843de9180352505b2d23b69190d842410ac287cc5632bc6be1aec8e01ae0c558e69a523370c7e3340cbc31e0c67314618f36e8462 else 0xae82b9fad56b85ac2eb09ac16b04abbea77a9daaa0aa7aac6a7d69f3a966a58a7c6aa8a7669d7a8b2989b05eaccab12aaeaa9aa9ca47ebbbabcaae8a5a6962a7aa9e3a53ea06a7fa9f6a5429d4a7f69f4a7ca9e2a7629d6a586959a55a901a3216ed5bf21be5bee6c35bea6c09af527b) else (if page < 19 then 0x7a998450eed7a052d4cf64c6a54095856af0ee223fa8a09e8973698d52d11dc40953420cc9dbf4e765722ef1063685d8d44160b496beaab48d14bbeac5ab15ac52b13b28ad18b292ce6b45aca3b396d14b342c87b21acadb2b2c83b2f6cbcb212caab05ac12aeeab58ad5eb8aae26b54 else 0x14598bb40109ae628de1727949ef539087a8da112c4198813adbab12234c58250106b39a162ceac3a68805662c3a1193105f6e04f155449c78ad30f814443a53856be27442745df8a03a9e09f9977236a57020e54f446e4a87e96f312a04a010ea794b814ad782133a982102879b9b11)) else (if page < 22 then (if page < 21 then 0x66043ba0f81988b250464ac44e58117589998c5d2f3768c315e1a9d10ac18daa6605470c4e47f8a68444524263b829244f8adc79864645386c34596a018578878dfb05d0daee92dc53b99ce93800012fa37f6260a68a9a3382c44570aa3b4709a48b272c67c93c044f78bde497079c2d else 0x6745fe99bb5ad3a84c038014e583112e9db3c583ac10495027921e4b503a485a6bea2e3be843e01c09ec91bd7235c918f3970905a47643819c4ab07ac1978471e0d5895adfc57ebd303624a33c77d9a8363644385df54e25e206ce1b4571241967516f5802911f1c0a9eaa4bba1e517a) else (if page < 23 then 0x79b43cea65160c93424c68f0252202a04140a5462268f1d7535cd78b7fa2a159dec75943e562058a08b96fc4c4c066801736e0490121667254de662994a472a6a5b1979309adac291da9df43626d8671870826494780fed3bf2a2f101a3827c1d65327f4d9c7671361970e1d83a5e5d8 else 0xbc96f24bc8ef22bc82f1fbc6ef1abc5ef0bbc1ef06bc0ef02bbf6ef4bbceef0bbbaeed16728770b50d790ad5397695d8dda9ec05211b4e5256bdbd76bf9b136f7019f39263ee0f044bb066c76f612ce0d858e80f1da846c7a81af08011d662284859671cf0d996e10698e2c9599a03a1))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x143451714642bc0ac82bb0af42bf0af81f302fc0c485c216f75fdd12679d5e9597633f8cf634d8f923fa39c8e7196882c0018470502381a29af250c949a50f943a51330c8ca6329cc50313dce973a1ce768f5a3b8e22387bd12f43bd0af41bd02f3ebcf2f3bbcd6f34bcbaf2dbcb2f29 else 0xa6da6a705615a0886e983aa540d421f9e3f7045a38bca085e70249f4790c9f327ba3415fae73822229ad76510aa11943d0416c8b89f1682624da6e9ac4258d79465ee3830e0a3808e0137f0dfb37e04a812984a0127c49b001005d0158054013804d013004a4860f243c84614183450f) else (if page < 27 then 0x54a898511a53bc23743c431682230cfd53f0cd02e70d6a45555ba99b6f024c054b152205d8af528a13845eae97d4fb8197607a233155cded8a459b69cad48c067819d60e64896e5583a88585d25ea910329f19805d69bba4ef9a64a36400e699804701169b809d88ba5d100246e581c7 else 0x6f059c51031bb221e5bc46e217b8790812f0a5da554dae0dc7f703a85f4c3cd9181bc627d69b97fea47b6ee26928f48d6f35b668e79354ff4f150b37391b0009d4b5f589db0a0015bfc836a3d38c88a638c8da2a68b02596eddb9439446292975bc20081bfe19bc0f36de108b18eca55)) else (if page < 30 then (if page < 29 then 0x1e268508a98ca1917e45152ee63a757808887b5d6d06fd12e77011dd90226543394146103c2a483560a1700c17a0ce041a391e760359512f166a93f57ba96ca63db9d46b11ba6e79bb004d1b8f70b1bfb1cc43a936d649e6c09b0b565c6f06e41b919229bb336c039019f84777624706 else 0x235d59b22ec4c895dc5f432de265552d5c7939978523d988558f9970171912d63fa44d44ec3f101aa648433cb58571842706c573e626989578ccc0043418a093bdba72b8d0015f25e32741a70c95c688f9731f98019d6409840d69785688a593564a51487a018e0063109a667997665c) else (if page < 31 then 0x22f9e3416dc5aa0441b049464cc13f3656a17505bd4c454e395b0fd130f4c3e17de3f217da58095a0cbd671172516e292b91ae2843348cd77bbab0817cd7de5491e4751c43dc23663b81a824ba92f29b1179517b33545fb95fc5d60dcc6014c4a9b257219a25528cb661213131802861 else (if page < 32 then 0x5949c8243322f15ee43c90f203c7889ccd97858cb00488439119c375514146d118d621409934301a19f2235477c22d948e761564f1ae86bc22d561e32f86bf409e1e515603ca6e608526a29908634c5e616d4cc777985dd23585b33dec5b616b106290d0031987546c16d15c45c645c2 else 0xbd24cb5aac0cd44b78cda01b5ef110d8ca933148df112aa1e4364523))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x6088d563301a564f9888abeeefe35f7153921fefe333a0e7593e6328bee8a9000059391d4da96380d1f86b582bd11d1c0063ae3ef9f0d0c414943d1555d39f5d3581938843d58e79797a0080fb33841b17981a943391a905560094021ebad55703ba4fc467213f844170fd3883401c3e else 0x4bd5ecc5dc19372bdafe3bf8e1f80226fd5bf8c78006026d11b7efe39632540a8303ec12c6b28161443810542f6148a1cabf8c4da5021e4b6a662b9444afe3bf8c7e406a2fe326a1ae33cbdc4339ca591bf8cf2e22aa1b93372fe3bf8d4b439ecaf71b9ce82826c41e71343d9523e508) else (if page < 3 then 0x8e66a1bf8efe3a9f6fe3bf8c98f0d1afe3bf8efe3bf8efe344edaefbf8efe3bf8c3edbf8efe3bf8efe315b9adbbf8efe3bf8c3bf83ec9af19c48d39e6efe3bf8efe3bf8efe3bf8efe327aefe3114114c47e66a2bf8efe360fcc7509befe3bf8eb0611897a23686fe351fefe30f8108f else 0x3306fe3bf8efe31b6c1a946a2fe37a76fe3128efe35202fe3bf8efe3bf8cf3fad8afe3bf8efe3bf8c551bf8efe3bf8c4515aaafe327e9486bf8efe33a0d0150edefe3069e3bf93aefe3572533e44aafe343080ebbf8efe3bf8d3803a1efe3bf8eb73bf8c370bf8ce884426fe3bf8efe3)) else (if page < 6 then (if page < 5 then 0x6adefe357d12f6bf8de89a1747a59a141498936fe3bf8efe3bf8efe3bf8efe3bf8ea15bf8d478bf8c2efac0c1aabf8efe357fc19f32aabae5896fe39e2ab2901bafe3bf8efe31b72fe37975c449e26fe3527efe3bf8d62736e665d8d29c2c82a5af04f85535bf8e76fbf8efe3bf8dd8d else 0xbf8efe3bf8efe39656fe3bf8efe3bf8c6978976fe33842fe3bf8efe3bf8efe3bf8e13cbf8efe3bf8efe3bf8efe3bf8d3ddbf8efe3bf8ce2016ec6ce0126fe3bf8efe3569afe3ac2efe3bf8efe3bf8c401110e26f5171b81bf8efe3bf8e29616a5312bf8efe334061fabf8df7ebf8efe3) else (if page < 7 then 0xbf8efe3281567fbf8efe3bf8efe3bf8e33ebf8ea368242fe3bf8efe3bf8e3c08d2efe377be606bf8d13e7b76684bf8dac6bf8efe3bf8efe3bf8efe3bf8efe38cb2fe3bf8c02298163504a42fe3bf8dbedbf8dae5bf8efe3bf8e7c2bf8efe3bf8efe3bf8efe3bf8efe3bf8d4c5a8904ec else 0xbf8efe3bf8efe3782400abf8efe34caafe3bf8c43ebf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8ca2310dafe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe303a6fe3bf8c23e3deafe3bf8efe3bf8efe3bf8efe30d38e8915befe3bf8efe39504f39bf8efe3bf8c570bf8d337))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xbf8efe3bf8efe3439017c2422fe312301ab6fa8a278602fe3bf8e27a0b8afe3bf8efe315d4472bf8efe3bf8c072bf8efe3bf8c461bf8efe38a3efe3bf8efe3bf8efe3bf8efe3bf8efe30f92fe3bf8c3f9bf8efe3bf8c3e2bf8efe30fe023abf8efe303e6fe3bf8efe3bf8efe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8c40752befe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3) else (if page < 11 then 0xbf8efe3bf8efe31936fe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3)) else (if page < 14 then (if page < 13 then 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe37b36fe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3) else (if page < 15 then 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3) else (if page < 19 then 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8c032bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3)) else (if page < 22 then (if page < 21 then 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8c033bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3) else (if page < 23 then 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3) else (if page < 27 then 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8e405bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe35d92fe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3)) else (if page < 30 then (if page < 29 then 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3ade6fe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3) else (if page < 31 then 0xbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else (if page < 32 then 0xbf8efe3bf8efe3bf8efe3bf8dedfbf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3 else 0x2fe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3bf8efe3))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x9602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cda02d0128037680b405600dda03d01680afd01680ac01b680ac04a00d9502a80d403a01600ac04400a9502a80d403a01700ac04400ad602f01680afb01780b4057e40d2039014ca00d003801800a404c0240044a015003801800a404c0240044a015006801c00c00520260124a015006801800a404c0240044a015006801c00c00520260044a015006801c00c00520240046901c80a404fa4052027012c9814c06601b00b804e0220036701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027ca03501480975014809400b9405a029012da0290128017501680a404b1802c00e004001900b00500111804c016007002000c80580111804c016007002000c8050011320590108066640b201900bcc806402e015b201900b80562c09602b0078030017009001a2c09602b00d8030017009001a2c09602b00d803c017009001a5c0ae01f00bcb80dc03e017ae03700f805eb807c02e007dc03e017003d701b806402f5c03e01900bee01f00c805fe01900b801e2809401a007003001500900122809402a00700300150090012540aa03500aca815402a0059501a805400b5406a015002d501a807402b5403a015002ea01d00a8016a80d4032015aa01900a8017500c805400ba8074032015,0xfb00f4c0ee80e840e560e280dfa0dcd0da00d3c0cd80caa0c7d0c4f0beb0b870b230abf0a5b09f709c9099b0937090908dc08ae08810854082607f907cb079e0771070d06a90645061605e705b8058a052604c2045e042f040003d203a403770349031b02ee02c2025e01fa01cb019c016d013f011100e300b60088005a002d0000) else (0x7901c80a40337204101c8067c8104072019f204101c80a6080e4052019f203901a80a7901a80a403304072035014dc81e4072037b901c80dc053e4072037014f20370148067c81040720378203901b8066080e406e029e406e035014cdc25f37096cdc2533605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c03801b809802d3605b01d807c037019009802ddc06e02700bf701f80dc02fdc06e03300bf701b80cc04fdc07e037019fe037019805ff01b80cc04f35096cd4253f40ea03d01acd016803c01c00d406402400a4d016807401e00e006a0320124d016807401c00d406402400a4d016807401e00d406402400a4d016807401e00e006a02400a7501a80cc02bd406a033012f501e80d4067e80d4066025e406a03300acc816407201d00d00660220094c816407201d00d80660220097301b80d4067d80dc06a0339784b65e1299701b807c03001780a804c00e9702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00eaf03780bc057bc05e02b013de02b013803e5a1299601b007803001680a804800c9602b007803001680a804800c9602b00d803c01800b4054024,0xf5f0f310f020ed40ea60e780e4a0e1d0def0dc00d910d630d360d080cda0cac0c7f0c690c530c3d0bd90b750b110aad0a4909e509b70989095b092d08ff08d208a5088f0879084b07e70783071f06bb0657062905fb05cd05a00573050f04ab047d0450043a042403c0035c02f80294023001cc019d016f0142012c00c800640000)) else (if page < 3 then (0x52428349096d242534803401600a004902301100114806401a00a004902301100114806401a00b005002481180114806401a00b005002481100119206902c81274812408e009c9024811c08b4606301980ac04e023810800d9c0ae047003d7027811c00f9c0ae04f023e7024811c00f9c0ae049023cf024811c00f5c09e049023d1018806402a013008a04200262815408a005c5032813408b940aa04d022e5024811400b54092045002e502a812408b8a04d02481166812408a005ca04d0248116a8134092045a084de82135a084be8212da084a682119bf03f80fc05ffc07e02f00fff01f80dc03f7e03f01b80bff80fc06e02ffc06e02f00fff01f80ec05ffc07e03b01bfe03b01b80befc08203f00fff02080fc03f0407e02f00fc101f80dc03f7a07d01e80b7e80f405a01dbd03e80f406bf407a03500ede80f406a02dfa03d01a80b7d01a80b403b7a04101e80b7e810407a02dbd02080f406b0407a035016fd01e80ec05bf407a03b01afa03b01a80b70417204101cdc81e4072029,0xbf70be10bcb0bb50b510aed0a890a2509f609c809990935090708d908ab087d084f082107f3078f07600731070306d506a70679064a061c05ee05c005aa0594057e05680552053c050d04df04b104820454042703f903cb039e036f0341031302e502b602880259022b01fc01ce01a101720144011500e700b9008b005e002f0000) else (0x1840ba05b026e102e816c0ab020790308166b00d803c01640ac0540240063640f2059024ec81840b2019d903c81840b3e40c205900ce102c8124033e40c2059024f902c8154033e40b2055024e102c8154033e40c205902ae102c8154093e40b205700cf902c815c093b206102c815f081640ae019f206102c815f081640ae049f205902b8157081640ae055ab8506ae129ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016ab03580ec05e02b814808c016d703b815c02fae057023805f5c0ae053023f702b814c08fdc0b205700bf702c815c08f550a4e102e81640ab5406a01d00b805802a81480895406a01d00b805802a81480295406a01d00b805802a8110029aa07502a8117540ba055022f502c815408b4f0a4d3c2834f096d3c253fc0de05f027d3819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460075342934d09ad3425f4d094d300d805c028013409404400653019806c02e014009a04a00653019806c02e014009a0440066d026811401b4b095e6832c09a04ba503280b404e026012c08400aa503280d405a027012c08400ad604f026812ed813c09a04b,0xd950d670d390d0a0ca60c770c480c190beb0bbd0b8f0b610b330b050ad70aa90a7b0a4d0a1e09f009c20994096609380922090c08a8084407e007b107820753072506f706c906b30685062105bd0559052a04fb04cd04b704a1048b0475044703e3037f031b030502ef02d902c3025f01fb019701690153012400c0005c002e0000))) else (if page < 6 then (if page < 5 then (0x3c81a40ca029e206903280a74819c092029f206903380a7881a40ce029b0855ec214db08526c2141b084dec212db084a6c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083840c2059010f081840b2051810308174043c206102e8147840c205d02ce102e8164043840ba059028f081840be02181030817c043c206102f8146040c205f028f081840be059c205f02c80870817c0b2051e1030817c0bb840be05d010e102f81740a3840be05d02cf0837c0c205f8103f81840bfbe07f02f813ff817c0ae04fdf030817c03fbe07f030817ff81840be01fdf030817c09f840be04f00fff030817c09f840be05700fff030817c0af840be057027ff030817c0b7c20dd0308177740fa05d026fd02e813403bba07d02e8157e81740aa04ddd03e81840bbf40c205d00ee102e813403bf40c205d026ee81840ba055c205d02a8077e81840ba055c205d02a8137e81840ba05b,0xc320c040bd60ba80b7a0b4c0b360b200b0a0af40ade0ac80ab20a4e09ea0986092208be085a082b07fc07cd079e076f0741071306e406b506860657062805fa05cc059d056f0541051304e404b504860458042903fa03cc039d036f0341031302e502b70289025a022b01fd01ce01a001710143011500e700b8008a005c002e0000) else (0x7d03a815406bf40ea06501afd03a81940abea07903a80d7d40f207502af903a815406be40ea06501afd03c81d406bf40f207502afd03a81cc06bf40ea07302af903a81cc06bf40f2075039dc42c3710abdc42ab710a7dc429b710a4dc42837109bdc426b71097dc425b71094dc010007103701b00d00500185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187881c40de06db703b80fc07003781a80cc04eb703b80fc06f035019809c02eef03f81bc05fde07f037813ff81bc09e02ffe06f03380bff81bc0ce04ffe06f03580bff81bc0d604fef03881bc05fde071037813f881bc09e02ffe07103780bff81c40de04fb684aed80ec03e01b40d406402600b3e81b409a02dfa06d03280b7e81b40ca04ded03881b405bc40da04d016f1036819405bb40d604d016fd03681ac05bf40da06b026f103681ac05b0207903881a7a40f2069024f90348124053c40d2049014f481e40e2069f207103480a748194092029,0xc030bd50ba70b790b4a0b1b0aed0abf0a910a630a350a0709d909ab0995097f09690953093d0927091108fb08e508cf08b908a3083f07db0777071306af0680061c05b80589055a052c04fe04d004a204740445041603e803ba038c0376031202e402b602880259022b01fd01cf01a101730145011600e700b9008b005c002e0000)) else (if page < 7 then (0x7d03d81d40bb7b095de81f407c03d81c80d405a01d5e81f407e03d81c80d405a01d7d81fc0f605bfb03e81ec0d7fc0fa07b01dff03e81ec0b7fc0fa07b035ff03e81ec0e7790b8de42c3790abde42ab790a7de429b790a4de42837909bde426b79097de425b79094de42337804001e40ec07403401600717807c02000f207603a01a00b17807c02000f207603a01a00717807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071f207903a80e7c81d40d2059f20770348166040f2077034f903b81d40b3e40ee075034c081e40ee0758103f81e40ef7607b01e00ee072033015806d7607b01f80ee072033015806dee07f03b80dfdc0fe07702bff03b815c06ffc0ee06701bff03b819c0affc0ee07301bff03b81cc0afee07903b80dfc81dc0ae037f207703380dfc81dc0ce057f703f81e40effc0f207701bff03c81dc0afe40ee07301bdd42db750a5dd422f7407a01f00f007503901900a97407a01e00ea0720320150069ea07502a80d7d40fa07501afa81f40ea055,0xc9b0c6d0c570bf30b8f0b600b310b030ad50aa70a790a630a4d0a370a210a0b09f509df09c909b3099d09870971095b094508e1087d081907b5075106ed0689065a062c05fe05cf05a105730544051504b1044d041e03ef03c1039303650337030902da02ac027e0250022101f301c501970181016b015500f1008d005e002f0000) else (0x6a8274132095b504e826412b9c0ae04f023c1140860076602b013808d0450210019010408184083020710308106040f2061020c081e40e20618103e81840830207d03c8186040fa079038c081fc0c20418103f81c40c30207f03c8186040fe079038c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe157bf853efe14dbf8526fe141bf84defe135bf84befe12dbf84a6fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbfc0fe077037ff81fc0f606ffe07b037817ffc0fe07b03bff03d81dc0df7d0bcdf42e37d0b0df42ab7d0a7df429b7d0a4df42837d09bdf425f7d096df42537c07e02000fa07a03a01b00b97c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e02000fa0740360170079f40f605d01efd03d81b40bbfa07d03d81d7e81ec0ea03d,0xbc70b980b690b130abd0a8d0a5e0a2f0a0009d109a209730944091508e608b708880859082a081407fe07e807d207bc07a60790077a0764074e07380722070c06f60692062e05ca05660502049e046f0440041203e303b5039f03890373035d03470331031b030502ef02d902c302ad024901e50181011d00b9008b005d002e0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1820b905a82a7e41720b701cdc82dc132039f905c82dc133f20b905b82a6e416e0a904cfc83041720b7c105c82dc133820b905b82a7e41720b705adc82dc16a099b905b82d4153820b905b82d6f81700b7059029812c036f605f02e016e0b205300dbd81700b7059029812c036f605f02dc1640a604b00dbdc17e0b701bdf82dc12e037f705f82dc12f7e0b905b80defc1720b704bfa02f01700b50590290129780b805a82c814809401a7a02f01700b50590290069e80bc05a82c814809401a7a82f416a035bd05a825406bea0bd05a8257fc1de0bf057f702f81600af055029811d7c0b005782a814c08e0177702c015e0aa053023805dde0af04780bfbc17e0af017df82bc11e02fef05f82bc11fd80bc05802b41540a40167682f415a02dbd056823405bda0bd0568237a01700b00548298148088e905c82a4053bc0be050027c12c08e00f6e02f014009d04a0230039b00b8050026412c0940445c028013209604a0220031b00a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c4c825c112019d904c825c12b7209904b82575816c09e04b824810c016d705b825c02fae0b704c825f5c13e09904bdb827c132097d504c825402b6a09904a80575416a09904ace826412a015,0xf410f120ee30eb40e850e560e270df80dc90d9a0d6b0d3c0d0d0cde0c880c320bdc0b860b570b280af90aca0a9b0a4509ef09990943091408e508b60887083107db07850756072706f806c906730644061505e605900561050b04b5045f040903b3035d030702b1025b022c01fd01ce01780149011a00eb00bc008d005e002f0000) else (0x1d20d90648127a41920c7062eb833c18e047d7064831c08f9e0c9063811f5c19e0c9063ea833418a045d5064831408b9a0c906281175419a0c9062e082f81780b805802800810006082f81780b80500102000c105f02f01600a00204001820be05c02c01400408003041780b805802800810106082e4083820bd05c8106020c105e82e6020c105f8106020c105f82c70417e0b9020c041820bf05cc041820bf05ee082fc17a0b9c005f82e816c0ae04f00fbf81800bf05d02d813c03efe05f82e816c0ae04f00fbfc17e0b7057ff82fc1760afff05f82ec16f7e0bb05b82bffc1820bf01fff830417e09fc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb057fe02f41740b40560270079fa0bd05a8277f41820bd01efe830417a09dfd06082f415b820bd05682770417a0b501efe830417a0b5c105e82d413b820bd05a82b7f417a0bb05afe830417a0bbc105e82ec15b820bd05d82d7e417209901cfc82e4152099c105c8264073f20c105c8267e41820b9054e082e4152099f905c82d4133720b50548267e41820b905ae082e416a099,0xd290cfa0ccb0c9c0c6d0c3e0c0f0be00bb10b820b530afd0aa60a4f09f809a109710942091208e208b208830853082307f4079e074806f206c3069406650636060705d805a9057a054b051c04ed04be048f0439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x1b20d70648167641ae0c904cfc83641ae0c9e106c835c133c20d906b8327641ae0d504cfc83641ae0d5d906b8354193ec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03781b00d706302580adee0d7063825fdc1be0d704bef835c18e097d7069831c12fee0d7069831f7c1ae0d304bfe83d41ba0d5f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03601aa0c404a0153d41aa0c502afa835418a095f506e835412bba0d50628257d41ba0d5062ea834c18a095f506a834c18bba0d50698257c81b40d60698308124052db06a834c0a7b60d706a834fb81bc0d0067832811c04eee06f034019e0c6047013bbc1be0cf047f7833c18e04fef067831c11fde0cf065813fbc19e0cb047f7833c1960c7ef068833c09fd80dc06803341940c40266e034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c02676833418a08ddd066831409bda0dd06683177419a0cb026f6837419a0cbdd066832c18bb60cf065812f3c19a0cb025ed833c19a0cbe806c03401920c60620223a01b00d00648318188048d8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048,0xf410f120ee30eb40e850e560e270df80dc90d730d1d0cc70c710c420c130be40bb50b860b570b280ad20a7c0a2609d0097a094b091c08ed08be088f08600831080207ac077d074e06f806a206730644061505e605b705880559050304ad0457040103ab037c034d031e02ef02c0029102620233020401ae0158010200ac00560000) else (0x3e01d20e60720320150068e906482a40d3f20e905481a7e41d20c9034fc83a41920a9f10748324153f20f107482a7e41e20e9064c001c20de06e03601a00a08003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060e106e83440c3c20df0688187f81c00df06b033813c05efe06f83681ac0ce04f017bfc1be0d704fef835c19e09fff06f835c19ffe0df06d835f7c1b60d7067f0837c13e05fff070837c13fc20df067817ffc1c20df067f0837c1ae05fe106f835c13ffe0e106f835f841be0d7067f0837c1b60cfe106f836c1aff80e006e836819809c02e7e03741b40d406602700b9fa0dd0668277f41ba0d504efe83741aa0cdfd070837413bc20dd0668177841ba0cd04efe83841ba0cde106e83540bbfa0e106e8357841ba0d5066fe83741b60cdfd06e836c1abba0db06a8337f41c20dd06df083741b60cde106e836c1abf40de06e036c1a40ca02d7c8364132059d906482640b3f20d90648267841b209902cfc83841b2099e106c8324133b20d504c8167e41b20d504cec8354192099e106c8354133b20d704c8167e41b20d702cfc83641ae099,0xd720d1c0ced0cbe0c8f0c600c310c020bd30b7c0b250ace0a770a2009f109c2096c091608e708b80889085a082b07fc07cd079e076f0740071106e206b30684065505ff05a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b902630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 14 then (if page < 13 then (0x3fc1f60db03dfe83ec1b607bff07e83ec1b70007c83d81e80e806c02e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907483640f3f20f507481e7e41ea0e906cfc83dc1b2079f907b83a40f3f20f70748367e41ee0f5074ff03e01ee0f207303580edfc0f807b83c81cc0b603b7f03dc1e40e606b02d80edee0d705b81dffc1ee0d705bfc83dc1ae0b7ff07c83dc1af0107e83e41ebf80f807a83c81c80d403a7e03e01ea0f207202d00e9f00f507903901a80b403a7e03d41e40e406a02d00e9ea0d505a81d7f41ea0b503afc83d41aa075f907a835416bfa0f907a81d7f41f20f505afe83e41ea0d58003c41dc0ec07403401610007883b81d80d005801c2000f107703a01a00b00384001e20ec07403401600708083c41d2071f107683a40e30107883b41d3e20ef07481c7c41de0e9068c041e20ef074f883bc1da0d18083c41de0edf107783b41d3fc0f007783a81cc0ae0377f03bc1d40e606702b80ddde0cf05781bffc1de0af037f883bc15e06ff1077833c15ffe0f107782bffc1e20ef067fe03c01da0ea07203300d9f80ed07503901980ac0367883b419a0adfd07883b415bfa0f10768337e01e00e90730390190068f807803a41cc0e405401a3c01d20e60720320150068,0xf760f470f180ee90e920e3b0de40d8e0d370ce00cb10c820c530c240bf50bc60b970b410aeb0a950a660a370a0809d909a9095308fd08a70851082207f307c4079507660737070806b1065a060305ac057c054d051d04ee04bf048f04600430040103ab0355032602f702c80299026a023b01e5018f01600131010200ac00560000) else (0xdc80e36e0b6db80db6a0b4d982cb5e0aed780bb5a0acd680b3560aad482a34e0a6d2829332018cb825b2e016ca82532a0148003fc1fc0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706a83501a60d2066032c1948083c41820818083c41c20c18083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41f20c18083f41f20f18083fc1e20c18083fc1e20e18083fc1f20e18083fc1f20f18083fc1fa0c18083fc1fa0e18083fc1fa0f98003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0f6077037817c07eff07782fc0fffe0ef06f82fffc1ee0ef03fff83ec1be0bfff07d83dc1df0007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41e80ec06e02f00f9fa0ed05e81f7f41ea0bd03efe83d41ba0bdfd07a83b417bfa0fb06e82f7f41f60f505efe83ec1ea0edfc07d83c81d40da05d01ebf81f60f2075036817407a,0x19e419ce19b819a2198c19761960194a1934191e190818f218dc18c618b0189a1884186e185816601468127010780e800c880a90089808680838080807d807a807780748071806e806b806880658062805f805c80598054104ea0493043c040d03de03af0380035102fa02a3024c01f501c6019701680139010a00db00ac00560000)) else (if page < 15 then (0x2bc15a0a901780b4053f20f104c81e40e2019fb07082640f606100cfc83841320790308067c41c20990388184033c20cd04c818409a019f106482640e204900cf083241320610248067e417a09903c80f4033c20af04c818405e019c9057826409202f00cfc82a413207901480678415209903080a40336a0a904c80d4052019af054826405e02900cc02080ff83fbfe07efe83f3fa07cfd83ebf20f8fc81e3ee0f6fb81dbea0f4fa81d3e2070f783bbde06ef683b3da06cf483a3d2068f08383c2060ef837bbe05eee8373ba05cec8363b2058eb835bae056ea8353aa054e9834b9e0cee7813b9a0cce68133960cae5812b920c8e481238e0c6e3811b8a0c4e2811382040df82fb7e03ede80f3720b8,0x87e083507ec07a3075a071106c8067f063605ed05a4055b051204c9048004370420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x108026880361006e80268803e1007f8027c01b1e00f9e02f007cf00f803ef00f803ef007801fe00f003c68036680b401b6807401b3401a005b401a005e803400b1200992029004c900c8026900c80264802400b4802400b900480164802400f4802400f9004801e3809c00f1c02e0079c02e0078e00f003dc0120078a025002c500a8016500a801650068016a00d002d1808f80178b1c0f811bbf121846fd179ee816f6d3164fe0146078c3051d1810eb014602ca3049d1804e8c1174600bf907883240f2071024fc83841920790308127341920ad026812405bf20d505481e40aa029f905a82a40f2035014da82bc15203501780a78415a0a903080b40536a0ad05480d405a029,0x8390826081207ff07ee07da07c707b607a50790076f074e072e070e06ef06da06b906990678065806390624060305e205c205a10581056205410521050204e104c004a0047f0460043f041e03fe03de03bf03aa039a0382036a0352033a0322030a02e802d302be029c02870272025d024801ff01b6016d012400db009200490000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x3d81ac057ec0d604bde06b015fb03781af681ac057ec0da06bce047013f7033811f7819c04fbc0ce047ee06f033f7034819f781a40cfd40ca025ea065022ed0328117a81b40cba40ca025ea069032ed0348197981af9819f5819f98197d816c0a76c0a604bf605d02ddf02e816f881840a3c40a2049c2051024f102881370814409b4409a049c2051027d102781268813c09bec07602bf603b019f6033015fb01f80ef880c4053880b4053880bc05384042019c202100ee1010807ef807c01ff807c01f7c03e017f805c01f7404201ddb02ddd80ee7c03f3a01db601fec03f6c03bd8077e01dd1028e2021a2009,0x76a07490728070706e606c506a4068306620641062005ff05de05bd059c057b055a0539051804f704d604c204ae049a0486046504440423040203e103c0039f037e035d033c031b02fa02d902b80297027702560235021501f501d401b30192017101510130011100f000db00c600b1009c008800750061004e003c002700140000) else (0xf105882bf041620afb105782a6c415e0adb3051d5828e9c1474a0a3e1060828784142099c105082678414209dc105082777c17e09fdf04f823efc13e08fdf04f825efc13e0979f04b823f7417a09ddd04e8236f413a08dbd04e82576817409e04e0248115b60bbdb04fdd827f6c13b7609d9f04ee802c014008e046022344163a20a1b1050e88226c4113a208db1046c682274411f6208fa1047c782263c11b9e0af047e7827c11f5e09f047e682b411b9a09d046d6827411b920a9044e4826411352099044d1821e8c10bcc0a6033f6073019fb039814fb81cc067ec0ee073ea073019fb03a81cfb81d40e7ac09602b,0x780075e073c071a06f806e306ce06b906a406820660063e061c05fa05d805b6059405720550052e050c04ea04c804a6045d04480433041e040903f403df03960381036c03570342032d0318030302ee02d902c402af029a028502630241021f01fd01db01b9019701750153013e0129010800e700c600a500840063004200210000)) else (if page < 19 then (0xdf06d828c0a20498003e41ec0d705c028c0fa07803a80d65006801c00dc06a03001780b4052008b8058028c07203701af702c014608e0177803000fe071036014008203801800bc041fa0b005682a814808c0167483841a20a805181a2000f107703a01600a303c81c00d33205181ec0680339403e41e20e901c00c00520260046c828c13205902aea02d014609c04aec02e01460a004b0220031820bd05a828c0e206dfb06d02f413c09c049022af81600a304700ba000f1076034016007903480a6e01600a304400a3f41e20c1058028c0591805182600c204901c008002c008ee06b833c11205f023fc82e016a0a302080f405b700b0054828c0e2069b0038014608003e81600aa05000cfc83c41700a30147c83c41ae0a304c81e4073ec0d705c02dc1640a604c80dae01600a304c80a3c41700a304c81e4072019bf03f810007f03c81b80c205701f7083741aa0ba051827af00f806082e414609904001f40d0058b0038010007903081780a0019f3051f5828f9c147ca0a3db069832fec1be0dbdf06d832f7c1b60d3fb06e836f741b60cbdd06d834f7c1ba0dbf10708347c41a20c9e10688327c41a20cde106883374419a0c9f1068833f841a20cfd106783274419e0cdfb05f82eefc17a0bbf106082c7c41620a9c105882a7c41620adc105882b6c415a0a9,0xf4c0f100e920e140dcb0d8f0d050caf0c660bf50bb80b470b0b0acf0a790a3009da099e093a08fe08b5084407fb07a5075c06eb06af065905f605ba056404f304aa042c03c803b3039e0389037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x5c413805c01e008003a0140067f82e016e0b2053025806d5008604200a26010c08400c5b0218108036c80430210091c20c905c026412c08800c6c03541820b50500264110018ff078830414602efe05b02000fe07602f013c07003701780a402d4105182000f20599b035816c0b0051825c0ec03e01c00a7c41920a30146a828c12a03500afd02f81780bb05902ab381980cb051d1825c032017a603300fa06c030814009a0440065301aa0c9062828c0fa061016d381ae0ce064831c0dc05e028013c01dfe0f107603a01a00b00387b03781b00d706302dc132056d40660314147fa0f107703a01a00b00384a015006801c00d4060029002ff83d81b60d806b835412c0568003fc1f40f606d835c17c07eec058028c11802cb005182300fa03d01af8828c11e07d0368136580ac03600f006a03001680a40191702d00e803c01c009002b741b00d5068032418c0950440122f01600a304600b2f01600a303e81b409be20c90518064013fc0ee06002f416c0b005180ba8c0fe07d03d81c80cc06401b00cf6016e0a004c82501100189402a00d003801800bc052007f906a828c132034d806b82dc1520a004c8063e41e20b0054828c133b00b7054828013209600c7883b414606df1068828c0f2059ee06b83401920a304701c40de02fff077035c1a00cf064823809d4c066028c0d805c028012805bdc0b0051813c01fa80b90518270132095da06a82e813c09904a8248115b80d505e028013a0990460072c014608c03881b409bc80d406603201080440120050018009d00c105802a414c0a404cdc01fa0c105182000e206801677028c11a02eff06c035c1aa0cf05182200e206f0368123b014608f01654828c0fe071037f402e01460880147c83a01aa0d0066832418c048b083f810007f03b01b80bc03e,0x14a3143f13e913ba138b135c132d12d71274123811a1116410e610b7107b103210030fd40f630eff0e810e2b0dc80d990d430cdf0c7c0c180bdc0b930b4a0ad90a820a1209d6098d095108ee087e082807c40788073206e906930664062805b8055504f104b5046c040903a6035d02e1028b022701f8016e013f010300c700640000))) else (if page < 22 then (if page < 21 then (0xd605b028c13c09904b80de5007902480e006e03501800bc05a0290044a01500a303c812407003701800bc011fc0f706b02d8146037fa06f03701b60d2065788304146081004eb033818e0a39a02d00ee07401f80f007003701a8093041600a30248027c41820a304080dbf41f20f1068032417a0b805802640f0070cd062828c092045b7c59304f02700c2021b7c59304f027003c01cfd07c82f01700a301a7e83c41780b0056828c1192902800c004000e0060023fc1f20c105180db681820bf05b827012408a9603c41da0ac05180f006002d0120032d015007403400f007003501800a40480140044001b00d005e82e81460a004f01835810c08402b7802b810007103701a007c02f0130026b810c084017780218108070ce043021009dc00860420183fc1b00d7069031812c056aa03500fa07903081600aa04400a5e01f008003c81a00b005702080dff815808003f81d80dc06c02f00f807803001680900192d07f02000fe076037017807da00cc05802b014009c04702281100840064001fa0fa07a03c41aa0cd03e4b419806c02e014009a0440066a0218108054cc04302100996808604200d2fc0fe04001fc0ec07102f013c07dfa0f107083601aa0a00305b02580ec05601f00e006402600f006002d0120033f41f20f107603401920b00386683241600ad0500238111800860420102b010c0840164cc0e406a03301900840228003f41d80dc05e01f00f207502aff83681820bf04e0248115f60df05f827012408aba81c80d406603201080452e07f03c41de0ae01f00bc04c009fd07083041700b50580103f41c20d806803040c005dfd07083041700b00568103f41c20d806a83401820a003070832413209604a0220031fc0ce04001fc0ec06e02f014009e04601f003bf41e20ec074034016008103c8187e01c008003c81d80d006102e0160070009e806a83341920990440123a01b00d50668324110048fd07883041780b80500103f41c20c105e02e0160040,0x16a8165215c71549150014b7147b144c13ce1392135612cc1290124411f811af1159110210c610700ff20f5b0eea0ebb0e3e0e0f0de00db10d820d2c0cbb0c4a0b990b350aab0a4709e309b40985095608e5088f07ea07870731070206d3067c060b05b5056c051504a4044e03f803a2033f02e9025201e20158010200ac00560000) else (0x17807f83dc1ae08003c81a00b0038fd076036c1a00cf0668230099f20f505181f40eb820bd05181f407bf20c905c028013209604a6301980ac04e0238108044012005001800947021008802400a0030013a41700b0054828c0d3c20d905180a4013f80f107683a81c80cc05e828c11b2e07f83c41de0ae05180f8060026f805402000f2074034016007003001480980114806401a00c20550280134092008b803c01a20a304001a006002fe806b835419a0c90440123e41d00d50668324110048fd06a83401920a304601c40da02d8003fc1fa0db068028c140060fd06d030417a09e049022bd418a0bd05a028c12b2805401a006e03501800b40520269602b00d803c01800b4048009e4066032010805e02d01580a40440120050024009ea0d805e82e016a0a004c82200310007083781a00c905002640c1820a304c821810807d03c81d40a8034f4060828c13208604201500697807c02000f2068030815c070037b005181f40e206df105c028c1320288003f41e20d005681e40d20298c035c16e0a304b81600700200047f83dc14607903bf883241700a9051fc83241700b0054828fd01780b805180d2e00f005182000dc0680280106c00e004001f40c20580268082e014607903881a7b01b80d0062028c11804cec06e034018808c0430210099780a304480b3e01ac0b805182580f2036b0038010006102f01700b1d00d005182640fe06102f8122f80f107682f414608003e81d00b803cff06b83041700a301b5c02c0146019004fa03541820a304c80d3c419e0b005180bbf41f20c105180d3fc1e20d7068028c08e02f007ff83c41ae0d0064828c05e00ffd07883041700a302000d3e41e20c105180a2000f907b03601aa0c105a81e2000f906082f81600990205501a808403a01700ac04401200500180095406a02d00e805c02b01100780380120054001820bb05c02c01400408003f41e80ec06e036c0f807bff07883601ae0d0060828c0c1e20d1060828c1030007f835c1700a304c81a4092029,0x170d169c163915fd15c1156b14e1148a1441140513951324128d121c11b81162110c109c10380fe20f990f280ec40e210db10d4d0cd00c6d0bfc0bc00b840b200aaf0a730a3709ee09b2094e08ea08ae085807f507c60770071906b6063805ef05b3056a052e04f2048f042c03d6039a033602df025501cb0174011000ad00710000)) else (if page < 23 then (0x1d00d806483181880489402a00d003801b80bc052008da06082fc15e09c049022ae007f03e81c40dc06802801340610007083781b80d80307883841bc0d80608183741aa06102ef1707903a81cc065a2035419206402a012008a04200252019006802c015409a04900452019006802c014009e049003d3819c077037015c0a004f00b803b25188417403aab03580fe07302f01600ae0550235801c007f03881840b00570280083541780b805a82c8148034ec070836c1a00cf0668230099b80cd05e028013a094ff07e83e41d00d706a81e2680b403e81e407803501480900297807c02000f206802c015406a029b803c010007103581a00a0030b803c00fe07103601a00a0030f906b82e0140099044006002ffa0f906082e01600ad0500103701820ad050027412801cb404d024811408403a0110078038012005001ad010807402200f007002400a00300125c0ae03d81ac07c02f010ff03e81ec0cc064021008803c01c009002b901a80cc06402d010807402200f007002400af107703a01c20c105801c30017e0b6057027406e02fff07e83c41dc0d005802b40e1fe0f907883b81a00b005481c2000e106a834019a0a004c8183681820bd05a827812408abf03c41de0df05782000fe07602f00fba01b00d70678324110048b804b025011a0860420063c419a0bc05802b4147fe0f107603a01a00b003c81a4053fe0fd07c83d81d00d806a81e230098030815407003500c80230417e0a303f80ffe41ee0a303f81dffc1700a30204001dc0e806802c0146070e905181a4053700b005181a40512804c82240d003801800a404dea0d305e828c12b2906401a00b00500248118011f40de06e036c1a40cf066816b981ac0c80638308146086024dc01e00c105181f40d00610187c83241700a305002580316007f837c19e08003081600a0020c7051812408ffa0d706a83401920a303881bc0da02f016e0828c0fa071036fa030414609904302100fa07903a81530417a0a304e80a404b0007883b81d80d0058028c0fa06d,0x173916f0168c163615c5157b1532150314c4145313ef138b131a12e81277120611b0114d110410ae103d0fcc0f680f040ea10e3e0de80d520cd60c7f0bf60b600b0a0ab40a5109ee098a093408b60860080a07c1075106ee068a064e061205e3058c055d052104bd0481041d03ba035702f3029d022c01fd0173013700ba00710000) else (0x5f82e8df62e7de82e0de62dfdce2d3dbc2cacea261cc224dc9a22fc2c202c061efc041eefbc3b7f7076bda0e376219dec0339ce8627880b570e169da408c0064eb0800202d40460220018008b003800fe079030815c0a0020a0814006002000700300117c07e02000fa074030813407802d8003f01820b805a02c01580a004e0100079ae0be05c02dc1640a601b6b83541820b805b82d4152099a281080440120050018009fc0fa07b033019008402f011007002400f0054b015807d02680f006002d0125f81fc08003f81e80ec05e017ff83c41820b704c8102fc10007f03841b80d005002000fe07903b01b80ae03ebc83f810007f03b01b80bc03e8003f41820be05c028013a040e406a033019009a0490228108044012005001a500a803881240700290127f03801be0da05b826412e05e9402a00d003801a80b4052008fe07d03d81980c8061021008804201200553019807b03601840b804d024810807402201080480140069682d00e803c01c00d40480148003e41d00d806a82e00fa07501adec0e406a0330190084022bc838010006102f01700b0050fd81fc0fbf80b404001f40e806c02e00f007003501200525c12a05702a80dc06a01f00e806002f016008801c00ab0038010007f03081700ae050024df81fc08003f81d80e206102780fbb01b80cd06503100994804c82240d0058028012408d5606b01d80c205802b813c092016e006b02000ec06102f01600ae050023008002d7807c01f40f207603401600712e05701c409e03e017809bc41dc0e806682c015a070ee06f033c1940c60277f83dc1e20e806802c00fe070ff07e836c1ae0d50654001e20ec06782c015e070b882a00d003801800a4048008,0x1397137f1367134f1337131f130712ef12d712bf12a7128f1277126012491232121b120411ed11d611bf119b1176113810d4107d100c0f810f2b0ec80e710ddb0d770d130cca0c180bb40b500aba0a630a00099c0913085407f0077f072806c406a1060a055804e70476042d03c9035802c1025d020601b00167010400bb00640000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x12904e017007802000e80500197904e017007802000e80500197f04e017007802000e80500197102800c004000e00600225e050018008001c00c0045840a00300100038018008bc814006002000700300117f02800c004000e0060022fa050018008001c00c0044a410c046013005801c008003ca41080440120050018008002d041080440120050018008002c3220483400a10c080e0d00284081ef831808def0ed4188044ed871a0b801c71836105902c0064030e306c60b001845e21983701b005c02c45821683701b005c02c45a21883600b12688b60e806f01a00bd2588b20de02f674311052009338187829004930892e0ee07601b80d9890238118088007003001165012408a043021002400a0030012c915a4124012ad008a04200280095a0114086005001ba183c80e5c0c1d40e607201a80cc064e8471707503980d4066e8470307503900d4064e8470307303900cc064e2c6ed0720192e0165413c09c00f0072df165413c01eb785a704f007adf165413801cb7859304e00733b1934184042ce864b061010b391924184042c9862305d00eb24187c17403addc6c506d016b761b0c1b405addc6c7dd86c5d8c69fd8869dd8469bd3c677d38675d34673c98625c94623c445fbc405f9c3c5f7c205e9,0xe9d0e390dd50d710d1a0cc30c6c0c150bbe0b670b030a9f0a3b0a0909d709a50974094308f808c7087b082f07fd07b1077f074e071d06d10679060605d405950556053104d8048c044003f403c203760344031202e002ae027c024a021801e601b40182015001380120010800f000d800c000a80090007800600048003000180000) else (0x1c20dd06a830417e0af049022bf81e00ef075039819c07f038ca015006801800b4052026002dc01e008003f81c40d0050017fe83d01b60d806b8354188054df06582e813c09c049022ade164c13c09cb882100880350148050018008002cd816c07f03b00e006e02f014805b601ae0cf0648310110048fd06082f81700b0050010326179c17403ac445e79b02d80ec07501c00dc06a026012805a000c105e02dc1600a00206c035c1820b704c8220031b00d5066832418c0880246b83241820b704c8220031aa0c906082d41400990440062920f804001e40ec0740340162f00f804001e40d005802a810406b0007e83e41d00d505c02640f15606b01cc0b005702a811806e016fd070837417409e049022b3810c08402b812408fe00ae04001c40d005002780f806e03001780a6a01300860420026500a8034010406e02f0148023041460990144b8210030017fc04302100f9fc08604201fa6412e08400bfa82d40f2075ce064031c147e20e9034cc8224091fa0ed036ddc0e406a0330190084022b781c80d406603201080454703901a80cc064021008a8a07203501980c80420114ac0e406a03301900840229381c80d406603201080451503901a80cc064021008ab205a01d007803801200552c0b403a00f007002400a99816807401e00e00480152b02d00e803c01c009002a2a05a01d007803801200546013008402c011007002400d005001800977021008802400a0030012b2042011004801400600252c084022009002800c00499810804401200500180092b021008802400a00300124e042011004801400600245c084022009002800c004bf83a80f406e03601ac09402aa483980ec06e034019c08c0269483980ec06e034019c08c026b882780bc03e010007c02c00ea082780bc03e010007c02c00e9782700b803c010007402800c,0x151114ae144b13e71383132012ca1298122711b61160110a10d810c010420feb0f950f3f0ee90e860e220db10d4d0cdc0c860c3d0ba60b6a0b060ad70aa80a790a4a0a1b09ec09bd099b09790957090008a9085207fb07a4074d06f6069f064805f1059a054304b90462040b03b4035d030602af025801f40190012c00c800640000)) else (if page < 27 then (0x5f81fc08003f81d80e205e01b80bf841be0d806b83401920c404c825011004800c4b02540aa03601a807803a01800b805a02401100300154c06601c40b8050026811005b4e06701b80a004f023007c02f7105401a007003501680a40112c05601f40d8030016809003b2803400e006002f01480900100078c02600b005701c007c032008bf03f810007f03e81d80dc03b017db02a00fe07603400e006e02f01480580115c0a803f81b80d003801b80c005e0290070022d0150074034015407803801a80c005202400c8023841b00d006082f41720ad049023c114060a703380fe05e028013c08c02fe106f833c17409c049022a000fd06d030417c0b0050027812408a0207e83841b00d006683040c17e07f03bc10007f03b017806e02fbf03f810007f03b017809e037017cb015807203601a80cc04201e00b40520220090030014006aa03500f207402e015408803500ccd016807903a01540780350120066f80fc04001f40f206c02e00d405b7807c02000fe07d03c81a006e035da06082f415a09e04e02481157007802000fa071034014005b2805401a00b404201d00e006a030014808803c01c009002800d7807c02e410007903b01a00aa035fa07903781b80db06b03501940c2049015c0ab2c05601c40d803c01a80b405200cfa03e01ec0e406a03301900b404201d008bf81f00e606f03601ae0c605b02580ec056bc03e010007903a01a00ae038f80610218108078da061030416009c049023811408604200bb901a80cc04201680a404a022009002800dc80d4066032010805a029012808802400a0035e01f00b903f81f40f207603400d7f41c20d506803241820a00307e83841b00d006082e016009204501800817807c02e410007d03c81d80d0035f406f83701b00d706a831c188054cc043021005a00dbc03e010007f03c81d00d003701ade01f008003e81e40ec06801a80a6f00f804001f40f206802a80a4033fc0f807b83c81cc0b603f80dfd01700b505182500690007e837c1b40c105c02c014009c04902280814c06e83300fa06c028013408802dbe03f01ba08003e81d00e204d01e6d03381820bf04e024811e08a0435a02100bc05a02b011007803801200500180097c07e02000fe07d036016c0aa03cfe07d03d81980c804201100480140060027f03e81ec0d406603201080440120050018009c20df06b830417a0b5049022a500a803400e006e030014801f841ae0c905c026411001800be082e416e08604200d2980cc04201b00b804e022009002800c004fd07083601ae0d006082f816009204501800814606b83240cc056024011c084006,0x1dd71d661ccf1c1d1bb91b551af11a8d1a1c19b8194718bd1826178216f81694163e15b3155d14ec147b13bc134b12da126911f81195113110650ff40f5d0eec0e620dd80d740d380cae0c250b8f0b1e0abb0a3109c00950091408a3083207c1075e0715067d060c059b052b04950424039b030502a2023e01db0192010800710000) else (0x4001fa0e106e83681820b805b828013c0920450102520f803e81e40ec06802c00e2f20c803401600a00490230022000da06082e01600a004f025412408a0206702d80fe07602f014009e04601c00dc05e02900b4001be0dd06082e01600a00490228081fa0f1070837c1820b8050024811405f0205e01f008003c81cc0b005701c00d7e41e20d80648310110048a403200d0058028012402a005a403200d005802b8140092007bf05f01fc0fc04001fc0fa07303701b007c03cb801fc0fa07103701a00a0030016f7036c1a00cf063023809dd80db068033418808c0264a015006801a80c00520260045f01f808003f81f40e606c01e00d6500a803400dc06a02f0148023fc1fa0e106f83401820bd04902280c10007e83841be0cf06082e01600920450102a4112018ff07e83841be0dd05d0248115fa0e1066831015a04c8003e41c20dc06802640c10006d03041780af050027012408a0204001e20ee07603a00e1f80dd06681f40bb6007002000fa07903081540a0020b0038010007d03081600aa0500107f83c41d00cf06081c3e41ee0e806b833c1920880245c010007f03881b00d005001800be980fd07083740f807102a813409202df005702a00fe079038814006e02f014eee311830813a042bf03f810007f03d01b80ae03e9702b80dc03e01800bc052007fe07803841840c103f81a00c005002401000332d07801fc0e206c03401400617e07f01fc0fa076037017807d2e05701fc0dc05a02100c005e02d0110078038012007002800c004fd07c83041700ad0500103781ba0db068033c18c08e0277083741a807d02ec001f20e806c02e00fe07702bca016c0a804302100d002f0148066000f907a036017007f03b815f77188418409d02d0108075bb8c460c202d01080752805401a006e030014806400f0007e83681820b805802bc13c09c04902280810007e83841b00d706803041600af04902280c00409602b00e204d01e00c005a024ae05401fc0dc06801b80c005e02900c803a500a803400dc05e02900cc001ba0da06082e015e0a00490228081c80d406602100d405202501100480140060024001820b805b82bc1400409702b80fe06e01d80c005e02d0074a015006801c00c005a0290040017f81f00f006103040d006002801200812805401a006e03501800bc05a0299702b80dc06b01800bc05a0260074a015006801a80b4052019,0x1b471aa21a3e19da194f18ab182d17a3173216dc16781614157c150b14b5145f13fb138a132612a9121e11fc1199115010f9107b10310ff50f840f130eca0e670df60d780cfb0cbc0c580bf40b5d0af90a9509bc0966090308c7086307f2078e073506e9068505ed054804e4045a0403038502ef0298022701b6013900c800570000))) else (if page < 30 then (if page < 29 then (0x1f80d404001f40e806c02e01600aa04401e0053fc1fa0f6077037817c07ef606f03601ae0d506302e813809904902280adbc0d705f028013e099047007a000ff07e83841ae0d006482e812408a0304001fe0e106803241740b004c824811c08a0440183fc1600af055029811c02efd07883a01a00cd05802040e1d00d8068032418c088022cb815c07203701980c804201f00c005e02d013008802400a00266832418a08602a53819c06e035817809e04d02349814c06601b00b804e006bc03e010007f03c819c0b0038014f8835c19e0af02f811ff41e20ee06802c00f2069014f7034019e0c604701fc0c205ffd07883b81920a90387c038010007f03c81840ae04901c00a40413405a01e40aa03c01c00d4048005a403e41d20a902c01400920460044e01840b805001e00c003a0140070030011bc0db067833418c08e0274001fe0f607703781b60cf06301f809dfa0f906082e016a0b00500102a80d404d02100e80560220090034014006d606401d80d006102c015c09e04900b0022900e006a03381980c803401600ae05002480225007902480dc05e0290127f83e41e20d706482e00f16007002000c205802b813c0417807c01fc0f20760388160070029cc05e82b011a08a0420033601820b804c8258128088f806001e40d006102b810407c0370184001c20de06b83541a00ba04f024811a08aff07e83ec13c09c049022a000f107603401820b805802bc14008c04401c00817807c02000fe07d03c81600ae055014de01f008003c81d80e806902c00a6000f107403041700b005682340e00408003bc1a00c105c02c015e0a00460220081a20b805a027013209604200d40300058003841b40d806b83401820b905782b414009c04902280c0040f907083041780b80580103f41e20c105c02b41400409a02d007803801b80d404e02400b8053e41e20e906401600a004902300e006002901300225c0ae03f81c407602f0168086000e106e036c19e0a00305f81fc08003f81d80dc05b01f5f81fc0f107783a81cc0df06702000fe076037017807d0007f83c41d00d005801bc09e02fb7856904e0248038012f907083601a00c1054828012408a0300102000e106c03401820b8058028012408a0300103fc1c20d806783041400608003681820bd05a82c014009704902280815c0a803f81b807003701780a40480219782a00700300148098048008fe07403601ae0d0067032411008003f81d80dc05e028013c09003e0077f03c019007f03e81c40d005e02c013c09204201f008804201e00e0048015d00d806b8340192088024011ed315a4124012,0x1da91d121cbc1c251bc21b371a921a3c19d9198318b7187b181717c0174f170616a3164015f7156d14fc148b140113ab132d12ca124011b6111e10c71071100d0f9c0f460ef00e730de80d920ced0c6f0bfe0b800af50a7809ac09560900088207de077a072306bf060d059c055004c6042e03d8034d02d0026c0187009500320000) else (0xf806b030414603600f805e9c0e1068828c0fe05e02b814005ff20b805180d803e01900bd501c80d4066032010807402c0158088015f20e903881a6c00f906c82640fe071030815c01bf20c105180fc06c01ffc04302100f207502adf81fc0ce043021010007f03b017807c02fce04302100fe06f017de02020f8078835c19e0c105f82e014609903c81d80c3f80f805e02e0146034bc04001f00f706b830416e0a304f02640fe079037818408002f00bff03581820b805182580f206f01b5c01e00b0051821810808003f81c40d00500185e01b20d7060828c13207f03880de9c0f106c035c1aa0c105182200fe0790348178090029006de01f008003c81d80c204901c00a70414607901c80dfc41bc0d806082181080608003f01f20f106c033417a0ba05c02c014609503481240780299403f41f20f106c03041700a8051828012a04902000e00114607f03e81ec03c01c0030012000f907883b81920b005181c25c0ae04302100dc04f01f00dc060029fe07002000fe07903b01b80c204f01f0066000e8060821810807f03780be900c8062828c10c08403401840b0008b7c0a304e021810803500c805400de80b8051825010c08401a7c835c1700a304b0218108036f905f02e014608604201f806dd00d806b034019c0c90518220091f20c905c028c13208604201e40c20199703fc1e20ef051821810803e01b80c0053fe0f905f02e014608604200dae014608604202040f2061b8051821810807e0207c83241700a304c821810808003c8184068019f906482e01460880430210051700a304c821810807901c80d7601ac0d406803381980c905182200914804c82240d00580280113e41700a304c821810807f03c81dfe01b00b8049022810c08403881a7901a80c8062830810c084ed0568218108071036f682b410c0840368132a80da04201d00b00560120030012e00ff077833c1000710340140061fe0de068033c18c0b005182380e206fb0038010007f030817009e020f9074033c1920b6051827812e09204302100916c09e04c025c1240860425c01e00b8058028c10c08404001fc0f207102800c2e00f105c02c014608604202000fe07903881b00a0030f1058028c10c08402700bb7416809504201540292e05700ec06e03001780b404c00ee406a033019008403300500180091805a026010c08403c81840aa0088003c41d00cf05802bc0e1fe0fd078833c1600ad0384001e20e806682c015a070,0x1bf41b9e1b2d1ad71a4d1a1e19ad1964191b189018471795174c16731603156b14fa143b13ca138e1338126c11ad114a10e610680fde0f7a0efc0e890e330dd00d6d0cfd0c800bf50b920b3c0af30a5c09f90996091908c2085207e2078c074306fa068a0619059c053804a1044b03a602f4029e025501e40175010400ad00570000)) else (if page < 31 then (0x7c82a4146086042007c032017f9074035419a0a304401228c0f201f006c6014609802c00e002c00df1058028c01a005bf03f81e20b005182000fa06b02f00fbc41460790348197c414604101f807ef00c905b82c014608003c81a00b005502080a2c014607903881a6e00f005b82c0146080034010405c00db803c0100071034014006002d0128037f41600a304600b3b817c0a301778828c0f2071034f8828c10c08402400a38117e4b2a0c202d010807401cddc6212ca83080b404201d0072900cd064031414606802c0037f81de0e006f832c13c05eb0038014608002f016001be20d806b833c14609903c81a75c19e0a304c81e40e2069ff07c83b81a00c906002fc1740a304c81840be03e00fde014609904001fc0fa07903b01a00b0038f9051826410c08402a00d30414601f006e783241820af05002301110006b833c1460a004c8183c41bc0c104c821810806002b7883241820a303481840be01f8003e41460a003f817c03ff20c105181c40d2049f906483041520a3fd07883841a00c9060828c0a800dfc058028c11808604200f406b7e07f028c10007902f013c06e02fd806b835419e0cd0648220091fe0c1058028c0de02e9403041620a303400e006e0290047c82e01460a004c822006e01f00be6021810807d03081769c10007c83c419c0c9058028c0fe05e028013c08c00e8003601aa0cd060828c0c10006e03601a00c10518182000e106d83601ae0d0066830417a0b505002481156004001f40c205e02a812401bf20ee06803041600a30348124053fe0f9064828c12c06102f807e000c105182040fe06903080370414609904481e40d32807e83041500a303400dc06a00d8c028c13005801c00dc04001f0047e83c41da0c105180370416a0a304600b2000e106e03601ae0d006082f416a0a0049022b841b80d806b83401820a303f81bc05ffc0f804001fc0f207603701a00bc05801f00e2fc10007f03a018208604202000fe07602f00f805f820b805182640f204001f80d803fa808604201e40ea035c105e028c11802ce1068830414600dfe07e03ec14607f,0x17ff179c1746171716c01684160615ca158e14f614ba143c13be13821353131712ce12681202119e114810f1108e10380f870efc0ea60e770e210dca0d670d040cad0c640c280bb80b550ae40a810a3809c70957090e085c080507ae070906a5063505d2056e052504b4044303fa03be032602a90212016d00fd00b40078003c0000) else (if page < 32 then (0x5c01fa0d806a830414608003000c2f00fd07c03041700a304001e40ea06802c01540832807f83f41e20c1054028c0d003701a80c0053fa0d8060828c0f206002c815ef00fd07c03601460a004081fc0f2068030016007003594030417209904302100d002d0148022500c105c82a013208604201a005a0290044a01680a804302100d003801680a40117807e83e01b20c1051826410007903401600ae055a7030414609903c81a40c001fe106c826410c0840245041820a304c02000d202800fda021810801900a8017e41700a300c8027e41820b905180268210006d02e41600a3050026010007d03c81a008001f00458028c10c08403881bc09c02ecf058028c0e206f0175c01e00b005182000fa068004dc01e008604202000d606802800c3a01600a304400a3c419a0b005180b28c12805401a007002a00600258028c0f204101cd041b00a3050026411008003e81e407803801680a403e0179a02d014607d03c80f005a02900a4d01b00a305002200fa07901e00b405201800bd882a410c0840177c83601ae0d006482200e2069024011ee00f0058028c10007f03e81400617007802c014608003e80c003e00fa083f81e00b105182000fa057020807c01ff20e105182200ae01f00c005ee00f0058028c11c080036013c0614606f02080fc03fe20a300f803fe41600a304400a3f41f20f504302100a92c05601b007803501680a40194108003fc1f20d0058028c0e003e01c00dc06002f0148023e41e20a304c81800814102f00dc05e02000f805af80fc07083741aa0bf058028c13c08003e81d00797e07f02000fe07d039817807c037f906b828c132036b803e41e00b005182000fa0590248036820fc064828c10007d02c80e003e00de806c0324146088030817c09001fe806c035c192088043021009c048a083f01ec0f1074036014608003e81e00d806102f013407800df906a828c06801f00bd041f80c905182000fa05901c009c03e00dbf03f80fe07d037019c0bc03e013d041e00c9058028c11208003e816403e00da081fc0ae03e00f806401bf20c9058028c05100074035c1a00b0051828013207f0378183d80f007703901980ac04201b008802400a0030013c41de0a3037d8028c11c07103780ba820f005882b814608003e81840b204801780a403e00dd706482c414607103780bfe414606102c81240692805401bc07002f01680ac05200d,0x1b531ae21a3d19a5194218901812178717091664160015b71553150a14ce149213d31370132712c31252121611da1177113b107c100b0f730f370eba0e490dd80d4d0cea0c790c3d0c0e0bd20b890b250a660a1d09c6092108b0087407f607780708069805cc058304f8048703fc03a5036902de023a020b01c2011000ba00710000) else (0xa083e01e20a3043021010007d0308140080029010007c01d4105180c403f00070836c1b00d706a83401740a3050027bf810c084030817c03f7007e83041600a303c818405941051818003f4106482c0146079027810407003001400180094609903c81a40939008604200640134107f03c019c0a304000f8060029010007e820ff07c835814604f020807ffc1f20a302b807c02f3008604200a4013a80a304e026012bfa0c105180c4053410708344146030014808003e00c,0x5c4050504d5044a0401039d036d02d50299025d01d2016e012500e900ad00710000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2064 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<12105 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000102000000000000000000080000005120000002000100010000020180004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<12106 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<12106 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<12106 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<12106 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<12106 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<12106 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<12106 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<12106 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<12106 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<12106 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<12106 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<12106 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<12106 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<12106 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<12106 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<12106 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12106 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12106 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12106 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12106 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12106 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12106 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12106 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12106 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12106 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12106 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12106 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12106 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12106 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12106 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12106 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12106 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 16, refAt (2048+i.val)<12106 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2064) : refAt i<12106 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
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
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<12106, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2064) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<12106, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2064
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f304f583c5c198e04890240828cc0512093f05d78405c1985028980018405407e6044507a58407410460895044980a241eda09f5052683ee41e86010105e7411160006101d080a80d7405b2079b03ca81e440f5e089504498200414de09f50222823bc02060fe303cf80fcc13d604e106638279c1fd209f9052680b14068a034303e281f2c16aa085f0510c0c4412cb031b04c94138600061015047783f8c0f3e03f30081813841126089503f981114024205770529829bc13ea080103eb840741046081300d481e6c0f2a079103d781f440f9a07c704fc82bcc0afa096507b682c7c04f20a4d07d082ccc1a02096f06418292c1f160d7684b2c2254112604810519812240f3e09eb01ae80b64027a079b03ca81e440f5e034501a1824fc062a0311018d80bcc19860cc104c983fec1fb108ef844982254202a07f302228000c024205770529829bc13ea07d704118204c06ba095b05508038c13f208eb02be8106c08320cbf0641808ac044e022f07d08330414960b1f027a833b411de079f01f9827ac06860aff02b781514146e0ffd0778423be0fae095b044a8224c14de09f50550827e4202a07f302228000c024205770529815f41046081304758106c197e0c8307d082c7c04560cc104008407405b2013d079e817c4149a0b1101fa8330c156e0a9b04c7836141e65057784118204c004e0223064141116112a08930537827d40fe607d70001840541046081304fb811bc12b60aa104fc8111419ba0a5301118320c1de6101503cf80fcc13d6080103f98208c102602d9013781e5c0f26089504498320c04be0f7107dd82bbc149a0ea7055b41116112a089304fc823ac198a0b0f04b2815f41dfd0003880e84054104602d903ce8225411260a2707a58000c149a0847022280904179e09f503eb823bc0aee09f7023782c8c15420cc104fc808ac1f8a0e930661834ec0b2a10208237c22541126047102378332a11df0893044a8289c0f3a03f101f3834ec19820fe30591415de112a0893051381114048209f5080a8000c149a0847041183d2c203a0bcf040980d7405b2079703c9815dc0446022b0113808bc14a60cc1052582c8c122604f507f181e7c13d60edb07b680d0c162202c5016382bfc1d3a0cc3065a83a6c1cfa10170358822a4096604d1014c8394415be0a350468828dc0b760a2082bbc225411260a2702228090413ea1015000182934108e082307a584074179e035d016c809bc174a079f04f583b6c1eda025f013382c4415920ee3010d823bc123e0cc30529833040d5e0577075fc171c0bdd0ba583eb8224c112a0a27080a8208c10260fe307f282c8c13f20cc10475804d41e5e0c828222c405411260895000182934108e0a27080e82034101e03cb016c81e740f36079703ca81e4c0f22093b049c824dc126a07af03f781fa4104207e5040f825dc12be0f8905278310409620445025a83114198209f703d080f9c1f8a03b701dc82fdc1dc602c90661821a40646087505fe8216406f70c3f060182e9418760c2101bd830d4184a067d069ac307401db0c1306064000e11260895051383d2c203a10150411804f41f72024104fa8279c00060a6d053a82f3c048e083b052582a741f5a001d0013800a413f20a530475832dc0afa0b33020d82c7c0bea00ed05be409061e96101d080a8208c14de084305e74000e1f720893044a8289c203a101504118204c0796035d009e81e6c0f2a079103d783afc100a080104238210c1076083f04fa8292c146a0a9d07ea8090402020b23055e83304026e0c83023981e7c13d60003076d8409416fa004b018a8008c1cca03490661809fc00c603bb044283dd41a690003844982254144e1015075f8211c108609f5041d8292c048201010591811cc0f3e09eb07dc8208c10260a9d0660804dc19060801040280f2c06ba013b03cd81e540f2207af047b823cc13ee0eff05e48103c08c2065901dd80edc10f20f8b015b83b9c13f2001b007f80d140692003b058f809fc12de0e6104428264c09a60003077443b9e0cb2079f04498225416460cc1051383bac1dcd047387dc8405410460813054e8224c112a0cc1009b8320c203a03cb00a0823dc11e606c502f883a141d96008f01db8012c164a09f7077d8331408c10101844a8224c202a083f051a83f5410760a4b054e8210c13ea0847040083ee410460813009e810ac19820137064180404091a047304fc80e06003a09f68080c3ee4202a082304098224c112a083b052582a74027a080104238210c13ea083f051a83f5408560cc1009b8320c100a03cb01ae804ec0f3e09eb008083f84163e101f081280c54003a0027066180eec069209f9052980e0411d60cb702be83f3a203f079f044a8224c107e0a35041d8292c108609f50400827dc1dfe04710233813d41d0e0a37073583fc60ae20b7e87f0c1e7c020209eb01ae804f4112a089301a280c5413ee046f023383fc208570a9d044a8224c0c2206b906e283b44163e042b03cf8040416fa0baf0683c341c13ed0241844a8224c202a083f051a820ec1496084304fa8211c10020805051380d740446022b011783d0c04820a530660813d416460611035c814dc1da20b89031b822b40f3e050d03038330c127e0fe0875fc3ee411260895051383d2c203a10150411804f4179e07d703e881f5413f209f508118407c19860ebf0111808ac1e860a530660815f419c20b2304fb8122409020ffb051943afe11260895051383ee4202a082307a584074179e07d103ea8408c203e0cc3035f81e7c13d609f50490827e411d607d70137804f404be0267010d82bbc0bde102100808122408e2048104fb828cc204a0b0d07fd8171c163e0ebe8812c1e7c13d603cb01ae8225411260cc1018a804d4068a03b707c58398220430893044a8289c13f208eb080a8208c10260b2304b28408419d51023844982254144e09f90475827d40fae0fb9080a8208c102606c507f1816540be20a8f0591825941f4210218660832fc164e0c82880fc225411260fb9080a8208c203d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb1f04778010400c6004b04af822ac0fde0fa10641423be1126089501448122c13f6013d02228000c09ae04df00818120c146604e1058f8123413f21015009d8208c1e2e01ef04fa8007403ea0f050556822a41f420fad04af413861126089504fd82df4175e095f045483c1205130003008181114202a082301ae80b64027a013b044a8224c0f3e) (ReplayFast.packedGroup 1 0x40e1026013d009d82254112604d7026f8040c0512048d02458120c13f20f1704fd828cc03ea001d00f7827d409c2))))
def a0 : List (Nat × Nat) := [(1,0x141058028c08001f), (118,0xd84673), (128,0x5041e20c105c82c014608002f014405201f), (129,0x14106082e41600a3030810407c037018008003e008), (288,0x5041820b0051812403e00e), (445,0xbee0fd07903a81cc0e406102e80f807b03901a80cc06402d0108074022), (448,0x16c086042007c032017), (533,0x12807f83c419e0c906082e41600a303800b4052008), (546,0x2820c1058028c03e009), (567,0xc105c82dc146009), (569,0x5041fc0f9078833c1920c105c02c0146080038017805201f), (624,0x94030417c0bc05802a014606801c00dc06a008), (699,0x5040c205701f00dc03e00e), (1202,0x3c81dc0e406a032010806e022009002800c004), (1296,0x1e40ee06a032010806e022009002800c004), (1667,0x1820b9043021006c034), (1690,0x37619cc1b405a), (1887,0x8003fc1c20dc06c035c1a00a0), (2040,0x3a01ae0d50648318188048)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x101504118204c0006012100df8320c003a09f902bb8294c09be02d9013780fcc13d60267012f8086c0b8e057902f781adc0d5e0a4d066183db41fb501bf844982254149e08f50479808ac044e0cc105258229c1ce5002f880a8137c1126089505278000c203a0823040980f2c05b2079d03cd81e540f2207af04fb806fc0fae07f301208049c09920cc101f4808ac190607bb00178292c153a08a7052683e241dc603b701dc80b241eda086904448216410ea0d3b04c983bdc0f9a0fd68017c06fc0fe6101504118204c0006024100938224c112a09f70527813241982022b064181eec07d207d701e5824ec126e08f7047a823cc005e0a53000f800ac13f201c702308256c065607d501db8197c13ea02bb0587822b4087d01c7844982254198203cb01ae81e6c0f2a079103d7811e408d6047b023a81e7c146609fb04f58250c06260df103e6839940562027f01a2400be037e07f3080a8208c1026000301208049c1126089504fb8293c09920cc101158320c07d204df080e80f2c05b208f704798103c005e03b7023981964153a0461052682adc06620f6d03cf400be1126089504fb806fc0fe6101504118204c0006024100938293c09920cc101158320c081e07bb01f481f5c09be035d013781e6c0f2a079103d7823d411e602a7015d80ac4056a0a4d021f81114115a09f907d381e7c1fa209eb012f815e4135a041b04fd800bc08d607cd00e3828cc068a0df1013fc09fc1325047384498225413ee040f03dd833040fe603cb00d4823dc11e6019d01db807140cb20461019881e7c1fa2002f03e881f2c0fa6101304fa400be0f760893044a827dc0f36079503c881ebc13f2002f023a832340f9a09fa8222c2254112609b9080740cc61126089504fb83e9c08ee0cca8120c06fc0fe60893044a827dc202a04df05278000c1046081301e5806a411ee08f307b28257c114e0a4b0113805bc198203e9009280aec190603b705b48294c081e0659022f405be202a0893044a8293c12be08a705258089c11620f6503f981f5c09be0003016c806a40f3a0613030c82934033a03f5055b83db402de0d3b04fa8402c1dee057b0701406fe1126089504fb8405409be0a4f00018208c05b201a9009d81e7411ee08f3008181fc41ef60d3b00df83d9412be08ad0458822ac114e0a4b0113809041982100b032b8184c0c320eb907d38117c149a019d023e8103c07ea0f7904ab83dac0b060fc704fa40906202a02270449822540f3a0f7b069d81fc413ee08230409823dc11e603e900928111419060a5302078195408bd01bf8449822540f3a09f7008183dec1a7607f1080a8137c149e0003080e8208c102603cb009e8049c099204c3066080fa404560c830120822b4116208ab0453810dc1496044505298103c1d86047704fd840341eee01bf01dd80edc054e02b1015a80cc2088b07f1080a8208c1026022b06418224c112a079d07bd834ec04de0f9307df800ac1c8609f900ee80dee08f2041a8198c224c112a09f703cd81e540f2207af04798103c1f4e0ec304fc811f408da0477000d828cc13f60c8f07338378400c6096b042e827441326032d81b68330a037f0893044a8292c0fe2101504118204c1982022b064181e741ef60d3b059280cb40562086b00df8294c1f4e0331000d827e20663080704068203c0f3a079b03cb81e540f260791049c824dc126a07af044a8224c188e0c9905fa81e8c17fe0c0505b38309c181e0c15019882144187a07a906cf8307c180e08c903d282fe4185901bf83f8840541046081301158320c1126089503ce83dec1a76026f07c983efc037e0e428196c224c112a0cc103ce83dec1a760b25052581fc4202a08230409808ac190603cb00d481e6c0f2a079103d780ee41aee0b690196409060fe2101504118204c0006012704498225413ee0a4f02648330404560c8301f481e741ef60d3b026f80f2c0352079b03ca81e440f5e0977012083ddc153a0617052580edc07720d7705b482c94065b088903e0821c41f19024183f8840541046081300018049c1126089504fb8293c09920cc101158320c07d2079d07bd834ec0fc604df080e80f2c05b2079b03ca81e440f5e0a4d077183f141f120cc3016480edc07720f67042c821a4164a0889043a81f6c19660993001280cc202071015026f8224c112a0a4f0001840741046080d040780f2c05b2079d03cd81e5c0f2a079303c8824ec12720937049a81ebc11ea08f3026b82f3c12be0e73041081f940fd6081f07dc8130c19820c4105258293407d20c4507ee83f0c1dc607a1016480edc07720cc305fb8216410d20889043a80dec17f90101844a8224c1e9604450081827dc02020a4f026b812d412bd01018081811141e96101d080a8208c027a0895044981fa404820bcf04fa8211c1076083f05268292c146a09e7053683f54065a0101021584062065b0103080a822541126032d0111808ac14a60aa3066040cb602060893044a84054088a082307a5840740fd20bcf04238293414da024104fa8279c0006012304fb8204c06ba013b047b823cc1906032d058f817c40f3e0eff007c827ac068a0ac1032c81182065b07e9080a8208c1026000300918320c02060893044a811141e96101d05e78211c149a0a6d0120827d413ce083b0525827dc0796013b047b823cc1b8a0cc1023981e7c1dfe00f904f582b0417920461026d819641e150103822283d2c0006101d080a8208c027a08950449804840206032d03f480904179e057704fa8211c10760a5305268292c13ce0abd0664832e41e860fad000e827e40c370cb702be82cca065b0103000180484088a0f4b080e84054104603cb016c81e7411ea08f3044a8224c149e04d704af825dc1ce604db066080fa4045604df05e781fac1f720a4b052683b8c1d26061b058e834ec076e0b1f014380cb4065209f50338815ec14a504df844a8224c108e083b07478293209af101d080a8208c112a089303f78229c09070bcf0144c20ec14950103800180484088a101d080a8208c0205) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2903dd815dc14a607d7026f8293c04de079d03cd81e540f2207af047a823cc1ce6016f0456822c4086e01c7069d8160416a2042102488121c13f60a3303e681f54192e09f5012080fd407ee0ed1052640906043601f9000a806e41d1a024101304086e04ce025f010d809060d6a0ebe80e3c23d411e60893044a8293c1ce608b10456800bc0fe6) (ReplayFast.packedGroup 1 0x71e03520a4b0806817c40a0604f90795405be112a0893001781fcc202a082304098000c024201bf06418007413f2))))
def a1 : List (Nat × Nat) := [(23,0x2820b005180d805c01f), (128,0x14106082c014601f), (129,0xa082dc1600a3017007c018008), (183,0x5041fe0b005180b803e009), (223,0x1600a3030817c05c01f), (227,0x14108003f81f20d806b834019c0c9058028c11008604202000fe05e028012007c030014808003e00e), (269,0x16007f83e41b00d7068028010006102f01600a0020), (288,0x1600ac03fc1f20d806b83401680a004a821010007803081780ac05002400d4040018), (324,0xce04302100c2051), (406,0x1f808604201fc0f6073), (445,0x7c836016e0a004c8258110018), (546,0x78828c032009), (577,0x2820ce04302100c20300100038018008), (619,0x50415e0a3047807c018008), (623,0xb005181840a202e), (781,0x1d00d70678324132048)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x847052681acc1f6101b984498225414a60581080e840541046026f009e81e6c0f2a079103d78097c04c209eb00dc828dc03f209af064b81f34081f00470031401e6112a089301fb827e409220079055d827d207ef0895044983dfa00f307d5080a8208c005207e9080e8210c179e07e300018201c05b2013d03cd81e540f2207af044a8224c1f4e09ab02488008c01c6004b05268254400ca02c503d9801e4132a0c9a8123c00bc202a089504498207404460a530123809fc0faa10150421800a40fd20003080e8208c05b2013d009d8225411260bcf03f1805bc1f4e09ab02488038c00960a4d04a880194058a007901f7c2b1c07030f670661405be112a089300b7409fe1126089501118294c13ea057b02fb8226c1f410247844982254202a022705258088c14a6002f001481fa40006101d04118204c05b2013d009d81e5c048e0a4d042380e0404fe0bcf04fa83dec0af60f1f01f7827e41d2a00f705608079c146e03f7077b83e8416b60f95066140fde112a089304fa8244c149a0ab7016283a74131608ab04d140fbe112a089304fa815ec1f4e0cb7066483bdc16650381880a8224c112a024705268211c044e0a4b01118294c103a002f0001800a40246101d040680b64028a013d03cd81e540f2207af047b81f5c0fa207cd03e381f5413f20c9304fa83e9c0b020f1f05998038c0096040d058f8034401b20061055b82d5410d6088b0052801241d110247844982254202a022305298194c044e0a4b0117808ac000600290091804040d660917030881a940d56090f0123811140faa09f907a8827d2048f0893044a84054044e0a4b03088245c0d660223052982074005200030411804f402760381076882c8413ea0b1f012340e060d660893044a8405404460a530329808bc045602270525818440d4a002903f4840741046081303cb8211c179e0f7b013f827d41e3e05f10722811541d2d027f844982254202a0223052982074005200030411804f4027602870123c33241f4e016f84fc803dc12ad002f8001800a4024607e9080e840541046081303ce82254112603f301fa80fbc07ee0d3b05268330c005e0c8301238089c14960917030883a0c0c6e0ed1059d81e640c0e09f504fd828d40faa00cd83f082f3a005f0893044a8000c202a03f5052681e7407e60d3b0017827ec129a0fb7023b80e041bad002f8449822540f3a0003080a80fcc1a76100905298194c07de0cc30409804f40276079703c9823dc11e6002f04fb83e9c081e09f904fe8117c0fa200f70236811dc098a0a330594828dc0ae609cd059582344163e0baf0512822741ecd002f844a8224c0006101501f78330c07ea0a4d03ce80fcc1a7603f700148048c0fd2101d04118050401c60ebb0768827d40faa084305e783ec40fc6091d069483d9a00530003080e840541046081300a0804f40f3a08f504798225411260a4f001780484037e016f013f834ec019a0e730456822c4115607ef045483edc190600e3000e827e41e5e04910243828cc005203f501f78293419860ebb04e883d9c02070b1f05d7400a6112a0893001784054037e082304098000c024208f504798293c019a0e7303f78320c003a09f903ce809fc1a7608ab045683cbc090e0a330248800a40aee0a5302c08108400460fb70071805bc09ae08a904588137c203a026f009e81e6c0f2a079103d78086c0206045704fa80904192e07db03d983d9c00c60f9906614115e11260895052680b64027a0fa501438330c175e0f668081c09bc202a0823026f806fc11ea08f3044982254149e00cd0739822c4115a00030017804840fde0577052981e7404fe0d3b04098320c003a09f902c08086c11560f2f0243828cc0052042103298008c1f6e016f026b840740282079b03cb81e540f26079103d783aec1eee0f65064b8131c048201e3051b82734133100cd8449822540f3a027f069d805bc202a01bf0001800bc024204df052780404203a082304098050c027a08f504798330407d2010307dc82a74179e0577064181f8c1eee0a53000e800a4004609f902c0826ac13f600e300668185c087e0f650456822ac16a20421022b8121c136e04cd0519826f4118e010b00208266c00c6047382038388a019b0893044a827ec14960cc101e5806a4027a079b03ca81e440f5e03b701dc8067c019a03230193821f400c6005d0198c217413250103880a8000c11260895066080fa402de01bf00178048409be101d04118204c05b20a4d07e283b8c1986010305e78320c0fc6002307b381f6c066202a707ef40cc611260895052683304079602d903cd81e540f2207af01db80ee405920323019380aee10b2087504c94040e112a1015026f8000c11260cc101f480b64203a0a4d077183f1402de01bf0017804840202080d04078204c0796079b03d781fc40fde010304af83e24099a03b701dc80b24121e032301938216410ea0d40813fc05bc202a04df044982254149e0003080e8208c05b208f5047983dec07e604d705e7839cc1f720cc105268071e1eda0ee280b7c4054037e00030017804841046081301e580d740f36079503c881ebc112a089303f98320c0f76001d04fc805bc198203e900e381e7c1fa209eb018a80d140776034901db83db410ce1011043c8216c110a0a4d04fa8264c0f9a09e680e3c405400060893044a805bc198203e9001781fcc104608130090806fc1906001d04fc815dc14a607d7026f8407405b2026f02c083edc0faa02bb04fa809fc13d6100d012f824840d8601c6815dc224c112a10150001800bc024207f302bb8294c1046081300df8320c003a09f902c0805bc198203e903dd81f5c09be101d016c809bc0f36079503c881ebc0f9a07d5064b827d404fe100d015d82484038d02bb84498225414a609f902c081aec0d860cc3012f80984040a01f8813fc2254112609f5054e82ccc149a0b1f07714071e112a089303ea827d4202a00030017804840fe6057705298208c102601bf06418007413f2058100b78330407d207d7026f84074038d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa4d07b382724137a0c9b06618269c021a0f9c822ac224c112a002903f4840541046081300018048c048e0c8308048294c1f4e002f003c804f408aa07d5066480a1c150206b305264115600520893044a81fa4202a082304098000c0246024706418402414a60fa700258038c0046001d065f800bc00f2101d04fa832dc1a120b0f045f806e41002) (ReplayFast.packedGroup 1 0x86c320c0046101d0403804f40f36079503c881ebc112a089303ea8210c14f60cc9003182f3c163e02870023801040fc6))))
def a2 : List (Nat × Nat) := [(20,0x141058028c05c01f), (23,0x2820ff058028c10201f), (60,0x2820f906b82c01520a304000a403e017), (102,0xa0814009a030016808001c008), (129,0x12807482a014603801a80b4052008), (134,0x2820f606c02c01500a304f02000c205e024810407c03801b80d405e029013008003e00e), (183,0x2300a304c0184092041014808002c008), (220,0x14107c83801500a304c82000bc0560280120070029013007c030006), (227,0xb803c01600a3043021010007f03c81c40a0030), (291,0xa083fc1f20b0051817c05201f), (319,0x3e41520a3030817c09001f), (349,0x1ec0e406d0348198084022009002800c004), (408,0x1c80d4069033010804a022009002800c004), (448,0x2c014608c04302100f802c), (503,0x58028c11808604201c40da02c), (507,0x1f20a9051807c032017), (519,0x12805400e006a0300148098010005), (554,0x14107f83e41700b0051826405201f), (569,0x9a035416809904a80f007003701a809c048017)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3b07c8801e402e209f9000d807bc03ce00330623828dc1f3609cf002382c7c16fe09830278828d4076707dd0634405c60afe0fa7044c83324163e017105994091e005207e9080a8208c1026000300918224c112a002f0660808ac190603e9012081ea40516101d009e804ec0f3a079703ca81e4c0f220247069d83e440af6007901cd83e9c1132004b00118018c188e07b3066482f3c163e0843059940e6e048207a9014581e5c0f2a079303c882254112609f9078b800ec00360efb04fb8311c08da0fe68123c13d41226002903f4840541046081300018048c1126089500178330404560c83012081ea40516101d009d81e5c0f2a079303c883dec179e08470421820fc03720a4d051a8091c163e032f04fc800ec00360c470002828dc1cd6034f82b881422065f057d07aa4091e11260895080a8208c005207e9080e83dec179e08470526820fc146a0fd500dc8204c0006012300178330404560c8301f480f2c06ba013d03cd81e540f2207af012380d14077603b701a7801e410f2088504d88016c0633005d0437834da048f0893044a840541046002903f4840741ef60bcf042382934107e0a3507ea806e4108604f504898204c0006012300178330404560c83012081ea40516013d009d81e5c0f2a079303c8823dc11e60317018a827dc1582046100a281efc188e0d89044a8224c0bea089b0234811d40a0a0e87073540516112a08930032801740082010d8234828ca005f000300148048c0fd2024103d480a2c203a1015041180d740282079b03cb81e540f26079103d7822541126002f008681e7c1ef60fd104f58091c0632045505e782014108e0843041d820fc149a09f50525828d40c220fd5022f8010c008a0c47002680eb414a609a100a28229c068a034300478025c110603b30173c21ec05830cb1016040516202a002903f48000c02460795044a81e4c0f2207970449809040f52028b008681e7c1ef60823080e8091c08aa0bcf042382934107e0a3507ea82014108609f5041d8292c0c22045f00218311c075a004d0022801040632002f04f583f44101a035d00a2804fc0276079b03d7823dc163e0e61059682e2c198609a70087801f400d6032f01a480b9c05de0a23051b80294073600d704fb40eb6104608130111800941905039b844a8224c14a605d9027a82b040ae20337832b815a2065f0029044982254202a010d03cf83dec104607e9080e809040f52028b012381154179e08470526820fc146a0fd50001820ec149606110402839841986010f058f82e2c027e0b2d04d3801f400d6079503c981e440f2e084304fa8117c00860c47002280c64005e0123040980e6c0f3607af055f80cdc0712038f011d80eb411120c8306598008c004a032e822fc224c112a0a4d07ea83f44027e013d023b8016c163e0e61022f82cb208ef0893044a829341faa05f5072e8275c08bf0b8b06618269c08af010f003d411560f2e079503c981e44112a089303e6811360f8e0c46818cc091c005e010d03cf827ac00060fd100148048c0fd2101d080a8208c06ba0141009d823dc11e608950449809e4009e0345055f80c6c0632086b04fb8294c011e04c9022f81034200e0ac08120c24ec12720937049a81eac04820b71042980bde18720855061f40a2e17ea07a305ff83014100e080d040781e740f360f5c8123c00bc021a079f04f58000c1fa20f7b00148048c0fd20101080e840541046081301ae82254112609fb00dc82f3c0fae0fd704ad80a2c13ea05fd01238294c1c76022304fb8320c08ea001f04fc40a2e0f3e080704068203c0f3a079b03cb81e540f260791049d824dc126a0895044981f4c0f9207cf0145827e4188e034501a18121408ea0bf50441828cc13ee07a3061f80bcc06360bff061b83d7a048f010d03cf83dec202a0823001481fa4203a01b905e781f5c12b60fd704498225413f6002f04f58000c1fa2012300808204c06ba02d90137823dc11e209e702fe829341dc60ab7057f83f6c15ca0343016280aac055e0cc3052582684196a0b0d04548229c13120e7d056f828dc19ae0f6f017b828cc13ee0b3f026781214121a10050226406e6112a089304238210c1ec20a4c8086c00bc00060029009181fa4202a0823040980b6402fe013b044a8224c021a09fb07c883edc13ea08bb03eb822ac1bae08970421807bc07ee09570641803f404460227011782c74129a0a53052582adc02ea0a4d027d83a6a021b002f0001800a4024607e9080e84054104608130137804ec0f2e0793047b823cc112a089301238320c20120a530329801e4021a09f903e8803dc003a09df000d827dc1df6045f023681324098a0a330594828dc0ae609cd046881154108601ef05e783d5c037205c70474815a404360915065d41156112a0893009d84054000609f9007b81f4416520a37001481fa4203a082304fa806e4179e08050423820ec107e0a4d0525828d40be204f504c1406e6000608950449827e401ee07d10014840541046080d0407804ec0f3a079b03cb81e540f26079103f1806e4009e024103d48307c182a0c0f061382d9c180a0bff03d182fd4188e07b103ed800ec1ece0fa306614090612760939049b824d40f560b71061b830f410ae0c3e80dcc1f8c00060029009181fa4203a0807040680504027a079b03ca81e440f5e08f500318023c012e00470020821ec1c9a0c9a8086c00bc005207e9080a8208c1026000300918091c19060893044a8402414a6007903298407404de079b03ca81e440f5e0cbf07d381604003a002300718012c08aa048705198043413ea0cb7022b81fe4100207cd00dc8325c11da100105078086c13d60240822bc00bc048e0893044a800a40fd2101504118204c0006012306418402414a60653003c83e9c0b0204550243828cc021a0cb704fa8012c01c60023000e832fc203a026f009e81e6c0f2a079103d78332400c60b1f002382ccc192e0a4b041d806e4179e08ed05078247c1ef602408086c00a400960003007181fa4202a082304098048c0219) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x101504118204c00060123044982254005e0cc101158320c07d2024103d480a2c203a01a903ce81e5c0f2a079303c8800cc1496083b06b182f3c0f820f7b0623834ec1eee100d07c8400ce005207e9080a8208c1026000300918224c112a002f0660808ac190603e9012081ea40516101d009e81e740f2e079503c981e44122604f50123815fc13d6) (ReplayFast.packedGroup 1 0x2478011805c61f4e09f8803cc1f8c112a089307bb81f6c0fba0a4d04ba828941d4209c88019c00a40fd2))))
def a3 : List (Nat × Nat) := [(23,0x14107f82c014601f), (25,0xa0835c1920b005180e003e008), (60,0x6002c014607f0280104070030017808001a005), (134,0x1720b70548218108034), (162,0x4a01720b705181a007003001680a404c008), (184,0x3e41ae0a3043021006c018), (220,0x5181840a2028), (288,0xe060a3), (291,0xf906b828c10c08400f806002e007), (325,0x377165414601f), (352,0x3b80fc07203801bc0d40660320138084022), (371,0x3b80fc07203801bc0cc0640270108056022), (379,0x1c0c1e40ea07201a80ce064), (396,0x12805401c80de06a034010807003001680a404a0220090028010006), (407,0x78835c19e0c905182640f2069), (411,0x7f83781b00d706302dc12c056), (423,0x74035c1aa0d00648318188048), (461,0x2300f905182600b0038010007c02e008), (470,0x5040c205701f007c01c007), (473,0xa0821009a0440120050010005), (550,0xb2809204502181080290090028012004), (554,0x2ca028c052009), (555,0x12c05601f40d804101800b404800c), (559,0xa083fc1dc0d006683241600a303c81c00820300148090018008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x905047f8289c13f60799052783dc408aa00e30025815dc12d6008f004b8294c1f02058105e78210c10760f9f04fa4009600260003012081ea40516101d080a8208c027a0895044981e7c1ef600250077806a41f72090b0484823fc144e09fb052783dc408aa0a7b02bb82f3c199209f50529820ec028501a9800981e7c004a00ef0001822e41182101500d48225411260a4d0423809bc050602850808827ec198e09f5047d8289c149e012103f4815dc14a60f5307c2815f414960fa1015ec27640a05026f83cf8405411260895052680fc413d6084707bd8000c115e08c1012081ea40516101d041180d7405b2079b03cb81e540f26079103d780b14058e0b55056480d0c068a0a5304418217c10d603150658809bc179e045504fd823ec149e02af04d18072613ea012783e48039e0f9e0c468012c1e7c1ef600130001822e4048207a9014584074202a082301ae80b640f360937049a81ebc112a0893075b827ac024e00e7001280724149a0847055982adc058a0b55052180d0c068a0a5304418217c10d60cb1013782f3c08aa09fb04c2823ec0c0a0f850527409be11260895066081fa40fd60a4f0111c1864057d01c980098007c1ef60003012081ea40516101d080a8208c027a0895044983ee412120ac5047f815dc08aa0a4f052982f3c16fa0a7b041d827d40287032f0525400960f3e001301ae8000c11260895080a83adc13d6012700738007c062a03450559829341f720ac502bb8009414a5012783cf8225411260a2705918242c198e0edb066082934024b031507204007e112a08930090804d41d690013880a80b64112a089304fb8004c003e002703cf8019c1e120a268033c224c112a0eb707b883eec149a0847055982ada004f0895044983bcc144e0125009383b02003f0893044a827dc00260003045c840541046081301378009c1f4e0a5301118019c13f60cc700dc83ac4158a08fb0513827d4149a0a4f01fa8075c0fd2025f06418007c1f7d0067880a8224c112a002707d38294c044609f700098000c117a024103d480a2c203a0823040981e5c0f2a079303c88115400ce0fb904828320c075a0799065f8007c188e07db058782f3c01e3084304fa4019e048207a9014581154202a0893044a8009c1f4e0a530111827dc0026000304118204c149a00f106418019c0fd20fc88078c4054108e0003045c822f4203a08230137822541126081b065f8007c20120bcf020d83bd419810067880a8224c112a0a4d04238009c1f4e0a530111827dc00260003045a82304048207a9014584074104608130137804fc0f2e079503c981e44190607f103f481f940fd60a4f06238292c11fa08f9051381e6407ea0043007c83f0400ce0cc30078828cc135e0a6304a9828dc093604ad003d8365c03a608d1014d828d416be025e8033c224c112a09f700098009c202a0823040983e9c14a60223064181fa4149e00f9066081e540f26079103cb809040f52028b03f28311c000608f903cc8010c0fd60a4b052681154117208c1080e804f40f5e08f3002d8018c17660ab3077b809dc04fa005504fa816540a0604f70033403e61126089504fb813241d710067844982254149a101500018208c10260a5301118320c0fd20a4f047e8289c07ea03cb00e881e6c0f5e0fc10661800bc077603b700e4821e40067088d0654400be164a0da70015c19440ce5002784498225413ee00130001809040f52028b080e8405410460813009e81e5c0f2a079303c881e7c004e0a5305558088c00560c8303f981fa40fca0fb905278311c149a08fd047d823e415660a2704fd81e64005300f906c44009e11260895080a827dc0026079f075b80f2c11ee08f3020682f2413fa0461066081964045603b70013827ec158a098705264009e0f3e0003049b824d4112a089300128019c01f20a270485823f409b20a4f07658241c0c050025812081ea40516045503cf827ac1ef6101d080a8208c06ba0895044980d141c820edd0526827d41f72032f02414004e0006024103d480a2c203a10150411804f4112a08930238811ec08d60479023a8289c1466079f04fd83dec08aa002505e78211c1086083b0526827d414960f7104828004c0f320a53019782eba004b0893044a827ec048207a9014581e5c0f2a079303c881f941f720c47052680a0c139d0013812081ea405160893044a827ec08aa0f7b05198000c1172101d080a8208c0286013d03cb81e540f26079105e780eb4108e0843041f8311c149a09f5051a8273c008e0cb9048281e6402160e590503828da0007024103d480a2c203a101504118204c079602d903cb81e540f260791044a8224c0006002903f48048c005e0cc101f4808ac1906046900198294c004e0025000f800ac13ee0c4704fc8040408da00130235811e41466079f07bd80c4c12860bcf015e8201401f2079f04f580d74027a089504498273c1c820349052680cae05e20e6106614004e11260895001481fa4202a082304098000c0246002f0660808ac1906003305298009c13ee001f04fc804040f2a079303c881e5c048207a9014580094188e002b016c80fa408d2101d01e5824ec126e08f7047981184065603b7032f80aa4149a0f7705e78210c107e09f5065b828d40b2a05f107ea82814083a0def0021828dc02b200130634411b61126089504fb8294c1982093b049b823dc11e60475023080cac076e065f04c3826ac14990101844a8224c13f6047504a3400ce05b2024103d480a2c00520893044a800bc19821015000180fa40fd2082304098048c04560c830234804040065046983cb81e540f260791044a8224c0fae0801022a81eec1fae09fb062381f3c13ea09e702fe8091e19f20a4c8080c1e74112a089307e8834ec00f209f9000e803f41df500798449822540f3a0fd1069d83e9c092600e304a3400ce005207e9080a8208c1026000300918224c112a002f0660808ac19060101012081ea40516101d03ce81e5c0f2a079303c8800cc13ea084305e783dec1a76007906238006c048d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4cf02dd8116c13520ab107f2807bc1d910077844982254202a00130097815dc14a600ef05268211c0006024103d480a2c203a0823016c80504027a0455002582f3c011e009707a583e14144e09f501fa8038c050e02c5002e801dc035309010512403be004a00130001822e4048207a9014584074202a082300a0804f4112a089307dc8242c1212) (ReplayFast.packedGroup 1 0x9be198e090102488289c0f320f2f07588261407ea0c8304fa817ec0456022f016280b1c1a960cc1014d80a64055e0cc30329828d40d5a0e7d03558243c1c6e))))
def a4 : List (Nat × Nat) := [(1,0xa082c014601f), (9,0x141051826406c01f), (15,0xb805180fc06e01f), (18,0x14107c028c13201f), (19,0x1f20b805180fc06c01f), (20,0x2500a803c81a008203001680a4010005), (21,0x8083f41f20f60740360170078), (23,0x1fa0f907403601700a303f81e00ee057), (25,0x9381ec0d4066032014c084022), (51,0xb802e0146079030810407e01f), (59,0xa082b814609901780a403e00e), (60,0x1ae0b00518264082039), (115,0xb2809204502181080490090028012006), (119,0x141078828c13201f), (120,0xc804302100c2051), (124,0x1fe0f905c02bc146036), (128,0xb7058028c132028), (146,0x17807c01fc0f207102c00e006e029), (147,0x594049022810c0840248048014009), (161,0x1e20d7064828c13208604201e40d204e), (212,0xb1054821810802c), (228,0x59406402481140860420048014009), (273,0x16e07f82bc0fc06f035019809c02e), (291,0x170078021810808003f81a00a002f), (311,0xb805202820f907803601ae0d005882b81520a30500278132092046022811008604201c40c205001f00dc06002f014008003e00e), (350,0x29c0e806c035c1a00ce06482200dc05e028013c09000e), (405,0x3c41dc0d0058021810807903a81a406a029)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b01008083c042202050105828dc146a09af0323824740f3e013b009180f6406be036101b3804fc005a07fb03ff8209c1046023d00a08404403a2057502c48294c02ea015d06f58292c02160a9d01c282efa03a3035f01aa80ea4112a0893051a82474146e0cc703cc820ac1986090b047581e740f36079703ca81e4c0f2207af020c822ac1166089905ca83b240aae051f02928269c1266007d003d80e3c02160d390034801ac008a036d00bfc058c16850141847582254112609f5065b8336a027f089504498082c146a0205051b8120411d60843041d808ec13ea0cb705258276c01fa058904f8838f40a0e0a5304ef804f609ee01ca807ec32dc0aea0f348016c224c112a0a2706638128419860205051b826bc0f3e04810591833040276012301b483c0401fa002c809dc23dc11e60895044980c5c062a031304fb8252414a50123871880d3201fb079f044a8224c144e04a106618082c146a091d0102828dc0422049f024a8120416460cc104858331c11d6079703c9808fc0d9205870090813940bde08e506868177c125a0a5302ab80c4c1cd604f304fa81f5420220089866c805ca005b089504498128419860205051b826bc0f3e020b051a80844040204a3024f81274092a0481047581e5c0f260bd1012f8294c044a022d02ba8292c005a041f020582cdc0a760b148016c242c11260895012f8089414960a9d0102828dc135e079f05e88294c0aea0f5501158082c146a020f066381e641056048103e88251401fa035101a980d5406ae0089063981f6c005a004d04d8801940ec60bc70038827dc026200968044c209c0f3203dd044a8224c1466048104a28331c0fa2082903f881fdc0fd207ed03f38292c0242025d05e883724041e0a5302ba800b400860065001fc02240105002d84498225414a60cc703e8828cc0902079b03ce809040f520c1b060b8304418520c0b03d38300417f6079703ca81e4c0f2207af0623832341fa60c33001f8102c005a0e3d044b8364a0243091d047581e5c0f2606c902d4835840223058702f74042e06aa03a903cc8225411260cc3003d80e3c07120043010783b4a01fb079f06638225411260d23056680d0a01f708950449828cc144e08f704788138c16c2045104738401201ef08950449811fc08ce0da504fd40396112608950526823cc11e205f30319822ec0859009185498017614ba048b06c9400f61526048b002e400ee07ce0dc08012c225411260a3704fa81e6c0f2a079103d780104008e0fd505e282dbc13ba0a34800dc0f9c002702a901644001611ea08f1044a8224c144a04a7021a4000e048207a9044a8224c202a0823080e80a2c0006001304fc8043c000a0a2707a58242c11fa0a4d05278211c0fd20bce8002c09040f52028b044a8224c002609f900878000c203a101504118203405b20141009d81e6c0f2a079103d7823d4000a0a250482823e412020a4d0527827ec108e03f503f48048c01ee0bcf000d8076c03de0f870529827d41f0a0db7004880b24156e08770726801bc10b20ea3015280a8a00370893044a81e741ef60d3b012081ea4051609f9008780e6c1ef10005812081ea40516089504498004c13f2010f0001822bc117208c1080e8405410460813016c805fc0f3a079703ca81e4c0f22000503f881ff41ef607db069d8311c00360025007b8039401fa09fb0013825341d62098502fd8320c149a09f501158089c045e03f500f78395c19820a4b058583a740a6d0025844a8224c002609f903ca81e4c0f220797012081ea40516000503ed8311c003607e1051a81e741ef60d3b03fe8043c000608b9080e84054104602d9009e804ec007a095700fa8079c13ea0a37073583df41bde05f902fb8293413f6005b01fa83da2000b024103d480a2c112a08930009827e4021e0003045c84074202a0823009e804ec0f2e079503c981e44004a079f01f9827ac01f600e305e7800ec1ade003d00858211c1086083f00dc8294c00360a4d04fa828d4188e090900028016c146e0cb905714043e0f2e079503c981e44112a089303e281f2c188d010b844a8224c13f2024103d480a2c0f2e079503c981e440076003d03da803be00360c468071c1fcc1036003c8012c000c048207a9014581e5c0f2a079303c882254112600e303f481f94004a0a4f06238010c11f609fa8071c22541126001304fc84074202a082304098038c149e01230077827ec037203f705e78320c0fa6027e8077c22541126001304fc8000c1172024103d480a2c203a10150411804ec08aa00f705e78211c1086083f0526827d4146a05f10570828dc03ce039b001e4038e0006024103d480a2c203a1015041182254112608ff047d8293413f60847022a82f3a004b089504498004c13f20003045c84074202a0823009e804ec0fe607e903f58206c1f720a4f05258293411f609fb007b805bc007a005b04fa807d403b60ef70011c2ccc14a500138001822e41182024103d480a2c203a1015040680744027e013d03cd81e5c0f2a079303c881ebc11ea089504498004c004a00ef05268008c0fe207f303f481f940fd6081b05278311c149608fd047d823e4144e09fb03cc8038c0086005b05d983bdc04ee027d04fa816541666050302808294c09ee00770041801ec1b2e08770036828d419560e6b00e98334a00ef089504498043c0222010b0661828cc090e0a628011c405411260895007782934108e002500098000c1172024103d480a2c203a08230409804f40f2e079503c981e4400ee0a4f047e823ec11f20a2704fd81e64024200e3022a815dc179e0a5303ed81604188e002306858320c1dee028707d0827d200ef101504498225401de0a4d04238004c0006024103d480a2c203a082300a0804f4025e05770529801dc11fa08fb047c8289c13f6079900718115400960b7d003182f3c050e007104fa83e140131007780128224c112a10150009804bc0aee0a5302c0803bc149a08470001822d4117208c1045e8407410460813016c805fc0f2e0793003b809bc13f5) (ReplayFast.packedGroup 2 0xc2d06eb82e5410e6016300fac33ec188d01db848e81e5c0f2606c902d483c4203a30893044a82c8c1982013f042182474144e090b0475824e4126e022105cd81b240b52012102f7813940c6e0b2707c583862027f0843044a8224c0aea058705cd8294a005b0893044a8289c198e049d03cc820ac09420cc302258111c0946049f024082c8c1982))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcc102508330c06e60c23060381e9417f2013b0663812740f32082b024f823ac0f2e079503c981e440f5e08430808804fc03a20a5300ed80974104e0823041281064168a) (ReplayFast.packedGroup 0 0x746182e0c1106148224c112a0a27024a812041646))))
def a5 : List (Nat × Nat) := [(1,0x50414601f), (2,0x1fa0ec06082c014602c), (9,0x17007802000fe071036014006002f), (13,0x17007801fc0e206c030814006002f), (17,0xe806c033c19208804302100ac048), (18,0xa603c41600a303e81b00c806102a01400900350148094018006), (22,0x3d41e20bd05a828c13208003081740b0040), (29,0x17003f81c40d8068030814006002f), (30,0x4a01f20f106082e414606801c00c004c008), (31,0x2580ac01e00c005e02d013809001e00c), (46,0x2500ff07c83041720a303400bc052019), (59,0x1f20a304c810407a02d), (68,0x7c032010007903b01d00d00580280124088008), (72,0x2500ff07c83c41820b905181a005e019), (113,0x8c02600b0038010007c03200f), (114,0x8003e41d80b805802a4146070), (119,0x165012408a043021003e01900b8048014004), (123,0x9403041720b505181a005e019), (125,0x8002f01700b00518260080034), (126,0x35c1aa0cf0668324132048), (133,0x5e41f80ac05182000fe07403601840780300148078018006), (135,0x2ca028c032009), (136,0x8003841bc0dc06a8340140099), (144,0x1e20e106a833c19a0c105d028c138099), (145,0xbc03e010007903b01d00b0029), (157,0x1700a304c81fc0f2077), (158,0x2ac0d6067832418e07602f01600ae016), (159,0x2c00d906a828c13208003f81840b8049), (160,0x3541820b50518264090018), (191,0xe406a032016809204702100e804401e00e0048014007), (232,0xd8c17e0b005202500f1076035419a0c205e82d414609904a02000f607903801900c205c02c0124084040), (237,0x3c41c20d806b835419a0c105e82d41460a0), (250,0x16502500a8049022810c08403400c005a0290130048014006)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f9032681afc12160ce304fb8138c091204e70663825640082064b02ad8400c01ea0043065c840441ec60f55078d825bc13ea0f8b0490828140a02050307938257413c2054302a681a14030e018904f7813041d76004b0704406260f3e0cc7044a8224c19820b27018a82a9c1772012280c3c3e2c1126089505138242c11d604e70663809040f52079d03cd81e5c0f260939049b81154088a028b0210823740ac60c31053b82fe40f4a0c0706dd8287c1b9e061c8021c331c12160959002081afc2006079f007a823ac048207a903ce81e6c0f2e079503c981e44112a089301a180d4c06d2036b04e78016c00c20ffb068583ffc188e07ff0400829bc00960cc10145827d4149e0a9d059380c54124204b90525830c4044a0bf907868097c0f4a0f8b02f78301c12ee05c106dd8345a005b0893044a8289c12160cc70475824ec126a0481059183304005a04e302758280c0d9206c505938330c1492079f077480c0c02760eaf03278048c07b2035301aa80da4008600e901128088414960a53054e83d54027e010b07ea82ab4146a09f1041382ad2027f0481047581f5c154209f08085c331c10520481044a8224c12f60baf05e3827da01d3089504498292419820aa901dd83d5c0416038501c3828d41faa0b2f07d94010e0f3e012301b480d7c07b2089504498292419860cc102ba8162414a609f501108396c10861011009f80eec1eae08030411837ac0416038501c38042c165e0a348016c224c112a0a2702408242c11d6079703c9824ec126a04a10016829241f5e0923036481e7c1c220cbd02c38193a005b0893044a8289c093a079902508330c0896044702518120416460cc10485823ac12760935001680744146e0301032781b14151e022f042180b24123a004302c8816040cd20a5305cd80e9407120aa500db4010e112608950513812840946049d03cc800b403a20a37066180c0411d6048105918111c08960935049d8193c0d8a090b0547808bc0592091d04218331c0faa0cc10593826ac1056079d03cb81e4c030e0fa700c48010c04ea0ea9059280c9c064606710157832e40be20173075280544029e00e9020c8107c11660e0d06f182a94074a0f250554403a60f36079503c881ebc104e026701ea809a41eea0d9d04c94010e1126089505138128403a20935049d8330c146e030103278061c1f4e04a3024e81e64005a08eb024082c8c088e044b03628242c151e022f016482474198e07d5041583304044a022d052582a740096031300748010c074a026901c482a9412d601b78563818ca00870447044982254144e04a100e8824d412760cc3051b80c040c9e06c5048582a3c0946049d03cc800b411d6048105918112c045e02c900c383304044a022d01898292c153a0221059383e9c0312091d042181e740f2e079304a781ddc0ee205ef07528167c1c1a0e3d04598010c07260aa50319818dc0a4606610295815a20087084304a781ddc198e00e9002581f54121609ab0362820ac1b26096b003180a040c660043055280e5c07b601b68189c224c112a0a4b048e8289c09020b23066082c9c092a090b047581e5c0f260419020f822ac1c1a08dd020681434099602d9830a814e2036f0cc700258210c0faa090b04d581b1410560893044a833040f36079503c881ebc01d20d9304a7825ac14f6027b03b6819c41d960b2501de80db41cd90189844982254144e04a10251812740f320a3701648210c198e07d504158330c09020b2306608242c0f36079503c881ebc0fc202a105e68051c072a039f01d180e9407b601b300db82f0400fa019303da80114109a088100c480b6404560225052580614153a0c95003481f9c19460825063740b66112a0893051381284198604810591833040f36079503d7809d404ce0fa901938209c104a001986538006205930843044a8224c19860a3503f080a84179a02bf80a380a4e073e018e813ac224c112a0a2702518128409020b230485823ac0f2e0793048e809fc04ce0aa9041383434083e05ef02cf83832030f0893044a8289c11d6048105918111c089604a100e8824d412760cc3051b80c040c9e06c5048582a3c045e0843066082c9c005a0cc7024e81e64105604a305298061c0cd6027505638269c05420633048e828d204eb0893044a8330404420cc3048580e24074a03a701ed82aa41d22094307c582d02030f0893044a8289c09020b2306608294c04420843066381f54121606c5054782c9c093a079902508330c0946049f047581e6c0f2e079503c981e44127207af011e809d4064a0da7019480c84197209f706c68296c149e0817015280abc02ea017306f582db402ba015100a783254146a0993028683dd40526036f0159801ac030e0c8a8157c225411260cc303cd81e540f2207af01ce809c40712038d013380a7c175902a5844a8224c1496015d00ba806ae03560d628151c210c12460917048e82e6c04e20e48813ac224c112a0a5304218289c09020b23066080a8c11760923048b838f417360a4b065f809d4172502a3844982254144e08eb024082c8c0d8a090b0547808f4050a0cc105298088410860cc703ea82c9c0946049f0250812540f2e0793013f8099c15520827020c8107c198a08ab070682374082204590338832e41c960a4b06b0836ac0bdd028583ce824dc112a0b12813fc225411260cc3066080e9407aa0389055280edc158e026f87c5818da047b0893044a8294c1982093b049b817c415ee0da70338808ee08b2065a8117c224c112a0cc1049d824dc13ea0cb702ca824840be20af7020c8140c1d660671059281164044f0567032d40746005a0893044a8289c093a079902508330c0896044702518120416460cc104858331c135e064703cf804ec024603a901ec80d4c06be036101b380da4179a038901c682a94146a0ac7014f8247403a209f5065b8050413b60589071e8141c13be02270529829cc0442013c8113c0504104e08950449827d40b1208eb00ed803f41d320a4a80e8c1e6c0f3a024103d48306c03a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcc704ac801042006064b007a8010c14a6031d009180d4c06ae035b01b480dac1ffe0189002d801841ff60d8103eb81ffc10020a6f00258330417a209f5054e82c9c12460a7304f48141c0a9a042080c4c1e7c12160cc7044a8224c1972101107b1825bc13ea0f8b049080624030f04c1075d4010e112608950513823ac126a002d049d828cc0f3e) (ReplayFast.packedGroup 1 0xe8c0c740faa1011076e806de06a6005a8021c224c112a0a270475824d4005a093b051981e7c05f2064d035f8242c19c609f702718122409ce))))
def a6 : List (Nat × Nat) := [(12,0x9403901a80cc06402100d004401c00c0054024004), (22,0x7a83c416a0a304c82000b0040), (33,0x1f00f507883601780a304c82000b0040), (116,0x17e0b004b01fc0f107002f01600a304001f40ec05e02c00f806a029), (133,0x12806b83541820b505182640d003801a80bc05a008), (159,0x6c03541820b5058028c132009), (195,0x9703fc1e20ef06082fc14608604200dc060029), (196,0x4b82000f8078830417e0a304c82000e8069030816006e030), (213,0xa483380fe05e028013c08c02f), (219,0xbc82a00d003801800a4048008), (232,0x1f00a80518264100079030815c09203801b80c0052024), (275,0x7f03dc1e40e606382d812e076), (279,0x2000fe07c83c417e0b805182801320940400184090034), (285,0x7f03dc1e40e606b02fc12e076), (286,0x2000fe07c83c41b00d606482fc1700a30500264128078), (311,0x8003c41d80d0058028c0e006f), (319,0xb084001fc0fc078834017a0b005182000ec07402f017007c03c), (322,0xd6064031c146049), (329,0xbe83300d805c028013408800c), (337,0xf106a034419008003f81a00c205c02c015c092008), (338,0x67032014607f03401780b0057028012405e008), (351,0x17d06601b00b8055028013409200c), (356,0x3f01980a304001d00c205c02a812407802d), (364,0x7883781a00cf06502bc11c04e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a102528063415b204ed02a383b240a42017b06c082ebc083e0979046e827dc1f4e08d106c68294c0a1a02a50527406361126089505138331c11d6079703c98147c1bc60dcb02d48364414b60aa90527827dc04d20ddc8090c0004126a002d044a8224c14660303049d8289c0d8a08eb04858123409c6068f03248162c00aa0fd5008b8331c0082082b07d78210c0faa0b23066080c5c069a04e5059382a241356079703c980e4c072a039d01d280f6c1bc20baf07ba825e413ee0fa706c68294c149e004f00268029c1b6203b904448369c0be20ec900ba80a940382018d00dd82284094a0a5b009080fcc1bc501bb844a8224c14660a2702718045c17960bc1046a823641561018d844a8224c14660a2704758242c09c60117066381e740f36079703ca81e44127607af04d3810cc17960d5704648234c11b20f23029f8155a014f0f8b01548022c0c6e09a702198020200ab000107d78210c1126089505138331c0faa06c504758242c091a04e3059183304062e034d05ea82fcc17e20bef027282c9c1356002d051981e6c0f2a079103d7823cc146a027302c88029c0c86063b066182be4036601bb00a58052407ea017500c68200c104e08230412810741166034901c980f6c1bc20f75043981f0c168a0c8f04c980fa41f52005481f4c224c112a0cc106ee83e9c14a6032105df40d26112a089306618082c0691018d842181f5402ea014900a58225411260cc3010581e6c0f2a079103d78099c074a03d5013f80e24071a0f750444821c4031a099303de82dac18ea03e9052541076112608950513823ac09ca079703c98106c083208dd02a5837e40bde05c102e180fde199e0a5281fac16440f2e08950449822640be2078d03b8827cc1cde0671014ec32fc11ba0567022c8104203770591042183aac02f201730585817c40ee2050b056c810620367089504498330c0416084303ea833040f36079503c881ebc073a03cd0138805ec154a038901c68099c158e029d04018208c104a063706f082d141f160f968053c1644112a0893051a83ebc10860a27066381f540d8a08eb04858123409c609ab051981e5c0f26093b049a823dc11e20a3704e980c140406014703248400c12b20b4f025481a34008207e1071f817bc18b20bd706ec8347418ce0bd9052581704189a0a53053982f7c02ba01790631806ec02f60c6100d982ebc17c600a7062e409ce112a0893051a8210c198e07d5066080d340d8a0a330485824ec126a03f3051b80c140406014701e581924155205f104ac81a2c04e60d79031940fce10860cc703ea8224c112a0cc101a68242c135606c5024681e6c0f2a079103d78162c0c86063b066182be404160aa901d280f5404d20271013f80e24071a0f75075482c94053a08890338817c402ea017304388052c13260b6b03e18292c1bc203e9841482a72069b090b044a8224c116e0923048b82484123a0a4b04fa828d4044a07d501e5828dc0c86063b066182be40416034c81e5c2db406cf020301aec09c415510317844982254144e0001024682c8c1982090b0362823ac09ca04e307d7800b414660cc703ce81e5c0f26093b049c824dc126a0cb9018980a1c062e059102c581604146e0a530182808840c9204a9034581a340d0e0dcd031983e2c122e091d030e8278409720d9b02f083512062f0893044a8289c198e08eb0016800041f5e048d036282c8c121604e30272832e40626027b014080a1c20220cc1059382a241466079b03ca81e440f5e08f5033882c94062e08bb0790818cc1f16068b066180c0c15f2035101db80ef404560225011080dbc06da037305a28292c14a60cab04088083c153a0e8507d3812bc154a08290025810cc072e006f004a40d46112a0893066182be4134e090b03cd81e540f2207af01ed80f0c154a038f01058083c146a0b4507ea83a041e960fb2818bc224c112a0a2700008123416460cc1065c81b1411d6002d07d78242c09c604e50189840440ce20b25066380a1c10860b270544828cc062e0425020c832fc11ba04590413803cc13ee04cb07428292c044a09ed01a883c840c660e2d034582354085e0cc3057c82f2a06a30893044a8330411ea08f304588248c087e025f07c582602062f0893044a8289c0002048d059183304197206c50475800b41f5e090b02718139406261011033882c94198e028705448234c16320967066a8190c0a960cc3078082be41dae04af051a838bc0416031704918245c1496022501a6c2aa4074a0349855282f3413910317844982254144e06c504758242c091a04e3057c8331c050e0cb9027282c8c19820b2703cb81e4c127209370790818cc11860e2d07c582a9411c2061d01ed837e40a6a052d070d8166a062708950449827d4196e05950490837bc0a060ad9057b810641d7a023d0021c159c0ce10001844a8224c005a0a3305138242c198e093b049a81e7c05f2064d032581afc008604a902558129c0d16000108088257404eb092104fa40006112a08930519809d4144e0cc70485825640082100303cf803d411d6079b03ca81e440f5e08f501a180d4c06aa035901af80da406d600b7005883ffc080e000104fa832dc055e005b04e7801841b0207f903e3826cc0106007b0648827dc10ee08310180c012c00d902af824482af200030893044a8289c198e090b04ac80104200600f5047581e6c0f3a024103d48306c182e0c1106148302c0f4e0c0105fd81e5c0f2a079303c881f5410860baf003281224112e0abd0591833ac1c7a041900ba837b4198208dd03b3824f4000207c30623808ac18650275844982254144e0cc70485825640082100303cf803d411d6058702ba8162414920a5304fa81f541086101101a180f6406a6035501af80da4175e006500ba8122402ba0b2306758292c19820a9d05938088412860f5700e8c022c01050043844982254144e0cc70016828cc12160935049d81e7c05f2064d04ac801040d7e10030325803d411d604e306718122413ee004302c3815d40b120a4905298074413e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70b038a83b240e46072500bd805f405b60d8106f082ebc0dca041f04bc803d4197e06fb04fb83e9c0ea606e106c6811640e560a53014281bd4149e075103888029c054a074506f38143c0e920637038b814bc0e3e06d680c6c24d4112a0893051980c0c12760a2704758123409c6068f03248162c10860cc703ea82c8c198204e5054481e5c0f26) (ReplayFast.packedGroup 0 0xc6c06340de20bcb046a8234c11b206df03998147c0a420a6902768150c0a9e))))
def a7 : List (Nat × Nat) := [(0,0x7c03d41e20a304c82000b0040), (33,0x10007c83a01b00d706382e012e078), (42,0x1ea0f1066028c13208002f0160092040), (83,0x4b02000f106802f41600a303f81bc07803001780b404e024), (144,0x5f41ea0f1051826410007d02f0160092040), (198,0x10007f83f81fa0fa07b03d01de0ec07303801be0de06e03681b20d506a034c1a408003f01f20f507883b01b00d506803341820bf05e82e01680b0054028c140099043021010007f03e81a00c205e02c014009804902000f006a03001680a4048008), (217,0x29210007f03f01e20d005e82c01500a304001d00d006102f016009a04901f00f006a029), (221,0x12c08003f01d80d006202e01680b0056028c14007d02000c005a024), (232,0x2580ac03780f006002f016809c04800c), (314,0xf10688218108048), (334,0x7b831c17e09904b824810c084), (343,0x1e20c906082a4146099), (384,0x2540aa03500e806e02b014809c04400a), (393,0x4001fc0f907a83c41d00bf05e82e01680a305002640c2048), (395,0x7a83c414609904001a40b0040), (420,0xbe03f01e20bd058028c11808003a018409a03c), (422,0xf907a83c41a20c105e828c10007f03401840b0029), (424,0x2fe10007e03c41da0e806082f414608003f81d00e0066032018406a029), (430,0x5241c008003081780b8058), (435,0xa4838010006102f01600aa04d), (485,0x38019008003401840bc05802a8134092008), (507,0x1ac0ce0430210092047)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65b06c6812dc149e0829076580edc078a03cd01ea8097c155207f50104808140406008f0661828d400b20adb048e8181c024100ff847b823cc112a08930333803ac01ea09f705198347c082a04608059c000400aa0faf044982254144e08eb024681b14121604e500168210c198e07d5059183304164e04e303cb81e4c127609370337819e41d52101100598294c0cb60221022e83634096e0459052783b94054a0943048b80f6c078203cd01ec83b24062e00ff007a80d040836041f051982a54153e08b306fc8128c19860a3701a480814146a0aa506f140c5e11260895024683aa4121609ab066383d3c1986095905d782a6a01670893044a8289c11d6000107d7812340d8a090b0272800b40cde10110591833041d520cc703ea82c9c09c609ab07d38252c016608b1045b8245c123a0a4b051a8089406320959054d82ebc078203b7079b80c161f1609768059c224c112a0a27036280004091a066f04a583e9c11d60faf048581394005a10110591833041d520b270271826ac198e00b303b781de40efa0633031a8269c1f160ecd052582a741d0a082906c98365406a6008703f883d3c19860959054d82d3c138500b3844982254144e048d000081b140cf2065503378252c1f4e08eb07d78242c09ca002d080882c8c19820ea9002a8331c0faa0b2705448138c1356079703c980c5c116603f3051a83f54082e0305005983b14083e0cc305d7823740952060700bd823441d920de2820bc225411260a3508088210c198e07d50485823ac044a022d01108292c153a0d6b05be832fc06a6017b020f83d3c1d92017504698330c161604a10303815b412ce0541055840fce12960fa7044982254144e08eb000083ebc091a06c5048581394005a10110591833041d52005504218331c0faa09ab03cd81e540f2207af01f9808ac044a0221052582a741ad60b7d065f805ec02e6017500a581f0407eb0c8d001840fce12960fa7044982254144e08eb000083ebc091a06c5048581394005a10110591833041d520cc703ea82c9c09c609ab018c8400c12b20a9b05a7812ac00820baf01e08021c076e0d9701a6c3e2c0c6903198449822541982090b06638330c15f20f4f005980ea41e2603490178828ca062f0893044a8289c091a00010362819e40caa066f04a583e9c11d60faf048581394005a10110591833041d52005504218331c0faa0bd505f982fc4164e09ab03cd81e5c0f2a079303c881ebc0832041b05a8823740aca0d6b06fc82a74102e0a4b01128314c18aa0c6505f582f9c18be0305051a80c5c19860f4f010580f6406be0369013380eec02e60b6b04118209406e60b4a818bc225411260a35051381b1411d6090b02468138c198e079304788400c12b20a9b05a78316c0fc20041071f82f8417a60c4f05ed40c1611260895051381b140002048d03378252c1f4e08eb07d78242c09ca002d080882c8c19820ea9066381f54164e09ab07ea802cc19860607076a818e40782029d87c580eda0167082b0449822541982079b03ca81e440f5e0f4f01ec80d4c1f5203b707ba8016c1a160318802ac224c112a0a27047583ebc091a06c5048581394005a0b23066082c9c151204e303cb81e4c0b2a08990490817c40cde0679075e81e3c08320b0f031983b4411a60cbf046e811640996041107168159c0fc6042f01fc814740a15002d83cb82254112609f5065b81654124205f10281819bc0cf20ebd014e82c3a00030893044a8289c121608eb0016800041f5e048d036282c8c09c604e5002a827d40be20312802ac224c112a0a270663800041f5e06c504758242c091a04e3059183304062e034d027282c9c151209ab0016828cc0faa00550112808b404420a4b052982a741f4e05810414825e41bba004b01c9809a40136017b00598190c0c760cc3057c80c1413ca054b052b817bc00820fd5051a8082c156a0aa501c480e340fea0ac701d782e0c011d030584d58224c112a0cc101128292c153a0a3303ea8088414a60fa706ee805ec01b603930025825e41052058101168210c02fa0305021282374081a04cb03b580fa61cc601748182c224c112a0a5302c083e9c108607d504d5828cc11660b95020b80d2416160569051a82c940caa0fd5006880104006a0a5680bec1064083e0b95046e810341cc604ca8059c331c0faa090b04d581234112a08930519823ac12760935051b80c140c9209590254812ac0d16068d00208259c031a017d020c83b2416da08b305574015600020faf04218224c112a0a27066381f540d8a08eb04858123409c60b23066080c5c069a04e50544826ac005a0a3303ce81e5c0f260935002a83f5410560041008b802cc1986063b031f812a40d16068d051b8259c02fa018d013983a9402f60baf04bc827dc1f4e0d8d052d8294c149e02a5028682e5c079605910181c35840bdd0273844982254144e0cc703ea8123416460cc1047581e5c0f260ec905b68147c11660419059881604197e08dd05298104415b6012100e0c3634149d018d80798359a02fb0595044c828ac0ee604188090c210c112a0893076482db4054a050d0293402ce112a08930016828cc144e00010362823ac1216048d0271801541faa011706638010410560faf042181f54062e0b23066082a241356024103d481e740f36079703ca81e4c0f22093b049a80c0c0d1e064902c580484031a09a70552810cc071e0ddf010082f2c06e608c504648234c183e0c1506078309c16ce0c0505ff81e8c17ea01c1003d8021c017e017d06c083784175e041904bc822641d560b95043981f0c188e015306f6826d4016501c183cb81e540f260791044983d2c0fb60c2f07008310a031b0893044a8289c1216005507ea800041f5e002d051981b1411d6048d02718045c0606068f009082f340e360935049d819240b16075b03a582c8c19820ba103818331c0082082b039a8210c0faa031701a681cf409ca0b27038281d7c135606eb038081be40e5a07610384823dc0dee08f50376823cc0dd208f1037381d0c0319) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90b044a8224c1f160ecb054e825dc149608b1015382c8201ff06c5048582254112603c101ea82aa4040a02030661828d412b20a9b048e8181c00820bb30319401661f5e0893044a8289c091a0b230660802cc0b020a5301108162c146e059100008015411d606c5048581394005a0843066381f54164e04e303cb81e4c12760937007f819dc164a) (ReplayFast.packedGroup 0 0x2cc294c04420059007f80484128603b70592819da0243))))
def a8 : List (Nat × Nat) := [(0,0x3d41e20a304c82000b0040), (22,0x4001f20f407882fc1700a305002640c2048), (42,0x3e41e80f1064828c132040), (44,0x8003f81f20f407883a01c00d606082e01500a304c821810808003f81840b0055024810007c029), (89,0xf907883a01b00a304c82000b0040), (144,0x4001e20e8060828c0fe06f), (190,0x5201fc0f106c035c19e0bf05d02e014009904a01a00be058028012407c018), (198,0x5a02a00e806802a80f006a0300148090032008), (224,0x10006082e016e0a0043021008002e), (313,0x29010007e83e41d80dc06803341900bf05e828c13209403401840bc05802a8124080018), (334,0x2fc0fe07883bc14608003f81d80bc03e), (385,0x4001c20dc06c034019e0ba050027012408a), (386,0x1e20b005182380de02e), (395,0x2f012807c83c41820a304c82000fe0790340160070008), (422,0x8003c41d00d0058028c0e006f), (500,0xa403c41ae0cf06402bc0d005f02c0140092008), (506,0x2580ac0420110078030017009002800c004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5590499824b41711046b84498225414960a2703cb81e4c1bea0467849482e2208c3055104938154a087f08d3046c8154203670893044a8289c1216048d05918330402fa0f8b036280aa40c6e0059065c8000400aa0cc7047583ebc09ca002d03ea8138c0366039300bd82db4146a06070135c330c040a02ff0552406ce1126089505138242c0d8a08eb024681394035e08e1059183304164e0a89015c8292c114e04cb0455805f400b20cb90000801541f5e002d04218331c0faa04e304d5837741f4e0a530110809ac0b22041d04ac83f5419860a35017f806cc15cd041d85d78360401ea041b018cc11640ce9026b844982254144e048d05918242c0d8a08eb027283304164e0117007f80eec02fa0059065c8000400aa0cc707d7800b40faa04e304d580f2c146a0fd5018c8116c0363026b0554406be1126089505138123416460cc1015c8292c1216017d07c581b14055206370663820a400b20cb900008015411d60faf0272800b40faa09ab047b823cc035e0a3700d883774083a09f707d3816440cc60a530142811840442053706f282ec2036309a700be83e2c108607d5044a8224c04d2008700bd805d416da0b0b051a8397c1faa060703058010400f60f230661406be1126089505138123416460cc1015c8292c1216017d07c581b1405520637002c832e40002005507d7823ac09ca002d04218331c0faa04e304d581e5c0f26058b020e80e4c02f60ec900b9805d41616053706f2823941bea0df9056d81544198601b100d782a92083b0893044a8292c144e0cc7041481f5411d6048d02728138c0f2e079306ee827dc1f4e04b701428379414b60df905818016c01ea00f3033a80f3608b2041e80bec3e2c112a089304588245c1dda0976808bc016419720001002a83ebc112608950513823ac091a06c5048581394005a0843066381f5409c609ab01ed80f04078603cd01ea83b2402e6017500be810fc146e09af02c58107408ce0baf06c0803d412f2067504fb81164022e045b0234c22ec0835046783ea8242c0f36079d012081ea418360c170608830a4181607a7060082fec0f2e079503c981e44112a08930512825641faa04a50661828d4084a0ab500a582334100608230412830cc1bc207c306234116e11260895059183304144e08eb04858138c198e082b002082ebc1bc2097900538070413ed043f842181f5402ea086d00b98224c112a0b2306608289c1216079b03ca81e440f5e08f305b680544029e0a35048e83f541056042d00208045c175e0de104bc8029c0f860d048216c3e2c11260895059183304144e079b03ca81e440f5e0a33054a8128c19860205010480e2c075e0bad013340826121609a704b1818da02fb0faf044982254144e08eb0000812340d8a090b0272800b410860cc703ea8015400b20cb901e6805d402e603c501e082c8c19820b2705448138c1356079b03ca81e440f5e0209010e808ac044a022105258294c153a0e6307d38160410520db706c9837740096017d051982a54153e005f00478025411a6049d02518101419860a3703dc81fc40fea07990102831ec1a290209844982254144e08eb000083ebc091a06c5048581394005a0843066381f5400aa0059065c80f3402ea0b0b00b983b2407aa03d301e0803fc09c609ab03cd81e74048207a9060d8305c18220c29060581e9c18020bfb03cb81e540f2607910104828dc135e058b020e8097c15520803040c8209c10460b7306f0815440ab207c304698100c084a08cd0496824cc0a76053d06198294c188e015d00e68052c14960cbf051a8394c11520e2b0292410960f2e0793044a8224c14b60b7b020b41076112a0893051b8289c121608eb02728138c198e079703c98248c064a08d902ce833fc14b6041785278377413ed0325844a8224c146e0a27027281e5c0f2605ef02a88156411ca092d06fc408261f5e0893044a8289c11d60001024681b14121604e500168210c198e07d5002a80164197203cd00ba805cc1d9203d501e280f6c16460cc105448138c0f36079503c881ebc16da015100a7828d4123a0fd50415808240b220325013381fd41046082501a08330c15f203f301d28269c07160ed3020ac058c168903f3844982254144e0b23066082c9c198e08eb03cb81e4c11b2059f06c88296c149e008f01d5c012c13ed03a5844a8224c146a079703c9817bc1562052704728235419e90341844a8224c146a091d05138242c09c6079703c9812a40c0e05af0293817bc125e0d1c8192c24740f2e0793044a8224c0b66020502f78330c095206070139c28740d310209844a8224c144e0cc70475800041f5e048d03628242c09ca002d03ea801641972005501e682db4146a091d0421805cc07aa04e3012f82aa4104e02090102806bc198604a102548181c12ce0272807fc016419720001002a83ebc112608950513823ac091a06c5048581394005a0843066381f5416460cc105938138c0f36079503c881ebc11ee08f3075482c940cea059102c581604146e0a53011080ca4079609f7051a8363408c20fd505278105410560ec5008b80c9401fe03c501e680f541b6e0173012f82aa402a207f5040c8208c03fa0dae8192c2474112a089307c580eac0552063704d38181c19860205055480c86074a038a807fc224c112a0a27048583ebc00b20cb90246800040d8a0b23066083aa4164a067502c88015411d604e500168162c146e0cc703ea8160414a6022101e5828d41faa04e3047b823cc065209f70230810541d8a01170020820ac1b1a0a4f025b80c94064208430593826ac0f36079503c881ebc077200ff06f08013406320aa90135809c402e6015100a78264c1eea006b043a8330c169e0080818cc1e5c0f260895044980824040a0cc3056d8181c150d00ff844982254149e084303ea81e6c0f2a079103d7809a40136017b012f836dc02e60b470059c0544029e0992802cc224c112a0a270475800041f5e048d03628242c09ca002d059183304164e09ab0663802cc0b22058b02c080164146d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c50272800b410860cc703ea82c9c151209ab03cd81e540f2207af041480aa40572063705258269c035e08ab04708229c099601b3051b8162c08da019b0138805ec1bba0de1020e83e9c009a095907ea8294c19860a3501108082c0776026701b982eaa08db08950449828dc1496084305138139409c6079703c983b2402ea0b0b021f8296c08d6) (ReplayFast.packedGroup 1 0x1af851a810940416101b05544066e1126089505138242c091a0b230660805f41f160117007f8016419720001002a83ebc11d6))))
def a9 : List (Nat × Nat) := [(44,0x7c83c41d00a304c82000b0040), (89,0x1c80d406602a812408a0420110048014006), (127,0x7c83c414609904001dc0b0040), (139,0xbf83e41e20a304c82000b0040), (190,0x1e20d1058028c0fe06f), (205,0x3e41e20a304c82000de05802000f006a02f), (215,0x58025010006c035c1aa0d0066030417e0ba054028c14009e04e021810808003e81a00c205e02c00d4052008), (216,0x4b41c008003081780b8058), (260,0x10007883b81a00c105e82d414606d), (309,0x17c07e03c41da0bd05182181080800308154078035), (313,0x4001fa0f4076037c1b80bf04e024811407c), (396,0x10007c83d01b00bf05c02dc12e078), (400,0xb083f010007d03d01b00b803c), (402,0x10007a03841b80d806803101700b005182800a8040), (416,0x4001fa0f107083601880b80518280098040), (466,0x10007603841b80d8068031017e0bd05d028c14004c), (469,0x16c08604200bc052027), (486,0xf706c02fc1700b70500264128018), (505,0x25c100070837419a0bf05e82e0146099037010006000e), (522,0x7f03e81ec0c8049023810804401e00e0048014007), (523,0x2500b605702a010c08403400d4052008), (526,0x12808003e41e80d805f82e016e0a8050026411006801a80b4052008), (530,0x4a01b40c105f82a014609c03400d4052008), (534,0x2f816008003c41a00bd05c028c10006f03301900c205802a8140080034), (543,0x3d01b00d506202f413a054), (557,0x9604a02000f106802e01500a304c81bc0d004001e00d405a008), (560,0x3d01b60d806a8310128054), (563,0x3b81bc0dd06d833c18c04e), (564,0x3601a20b8050026412c018), (565,0x4001dc0dd06d83181700b0051828009c040)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bb00cd8330c06e603710178806bc0d9204d30074406be131a0893044a8289c1216019b06618271c149e0f650258812e4198e08eb0271818dc134e01a3007f829240b0e0a5480d1c1e540f2207af047a820ac008204330040801ec1ae6006d07a58327a03370893044a8289c12160cc704758400c0d7e095907128280c0956063700208269c1e2a007a80b1c1e7c01ea089504498048c06560344808bc01140f3e0893044a8289c198e0001054f803d416460cc105258033c0276090b047580edc1e1a03c301e880f6419721011078d8048c13ea02f104908162419860503080181afc12b20e250501812ac14e6095d002083b7c14b100a5844982254144e0b2306608242c153a0a4b0067801140f3e013b066380294076e03d9009180bbc05ea0a9506614033e112a08930112808cc04620f448052c224c112a0a27048582a7414960a4f002281e7c16460cc1009d8331c1f16017d015383d94131a04b902588016405ea012301ec8224c112a0a270663801140f3e0b230660804ec1f16090b00be80a9c00b202f5009180da406aa01a301dd802940d9206bf0269803a4198500a5844982254144e0cc7002281e7c16460cc1009d80bd40246035f01aa80d4c075202b1015a80a9c1216017d07c5823ac09c60121031b8046c197209a700528033c055e00ff04158010408660ad5022d403fe121608950449825641faa0349051a4033e112a089304fa81f54062d00a5844a8224c14920a5505778163c062e09f4802cc01140f3e0893044a82c8c1982013b00008289c12160cc7047581e740f2e0793049c824d411ee08f1051982a54153e044f024e8128c166e0cc3026980bbc0c6e02090091818340752038901028372c04260a4902f583c9c125e058f075281492008b0001044982254144e090b0663823ac1f5e048d036282c8c09c60a89027283304164e002d03ea8210c00aa0059065c803fc022e019b051982a54153e0d1f024e8127c094604050661828dc0f32004507c5805f4014a0a9d052580894054e02b5015880eec0c6e0163018b402961126089505138331c1216000107d7812340d8a0b23047582a2409ca0cc10593800b400aa0059007f8045c09c6019b05198127c09460d1f020282a5419860a9f051b812740f320045065c8210c0faa079b03ca81e440f5e02b701598058c02e6015100a78029414a6022106f58343c077500a5844982254144e08eb000083ebc091a06c5048581394005a0843066381f5400aa0059065c8138c03360a9f051b82c8c15120cc10593803fc022e0a33024f8128c1a3e0405054a8330c093a0799002280adc02c601750585805cc029e0151015c8292c02fa0f8b0154818dc0566082b0102826ac0f36079503c881ebc1f4e05810025806bc154a039301cb80e6407460b7d00da83b6c03860675032a82bd411260895066081e6c0f2a07af047b81ef40f8200cf04488288c014a096d07458398c177d01af83cb81e540f22089303c98310c188a0895059183304056602b70513828cc093a0799054a8330c093e0b27036281e740f36093b049c824dc126a07af047b80bbc05d60675061f8264c14460655061d81ef40f820c35060c83054181e0c2706048301c0f4a0bf900d780e5c073200cf005282024101a0e8b025c82992035f0893044a8289c12160b230660805f414660f8b010482a5419860205025180e2c085a096d01368033a02c70893044a8289c12160b230660805f414660f8b010482a5419860205025180e7404e20389017d810b2008b082b0102832e4108607d5044982254198209ab03cd81e540f22093703d780edc1c3603bd011580894045a022101b680dbc14960a53054e83e9c009601af00b1805d41912017b002f801141a6e0b4503f381f7c1ca9016384498225419820221052980894149603730115820ac040a084303ea809040f52079d03cd81e5c0f2a079303c881ebc1cc604cb04668307c182a0c0f061382d9c180a0bff03d182fd408ee0cfb002f8311c008a016306db82d14104a07df0640411de0faa079703ca81e4c0f22089504498026c02f60db7023ac05cc08db01510623406be112608950529816041f4e07d5032a810340cea0569007582c2c1c41019b808b803fc00b20cb90000801541f5e0893044a8289c11d6048d03628242c09ca002d04218331c0faa0b23066082c9c151204e304d58046c033603b7070d80ef4044a022d01108292c14a60a9d048b83e9c0b02082906ee8012c01c200db00438026c02f60e2100b982c2c1cc60db706b4802540fe207f503f7820d41cbe06210315806bc19860959025082d3c0952030f0196c195413a9030f8020801ec10c2079703ca81e440f26089506208311401c20893052981f54048207a903ce81e6c099600d704668237401420c1f02b4830540cca0c0f061382d9c180a0bff03d182fd418560c4700a88052c00120a2d052b809ae061e030880d7c1e5c0f2a079103c98225418820c4501a98160411260cc1012081ea40f3a079b07a7819d40caa04cb046282334183e0c1506078309c16ce0c0505ff81e8c17ea0c2b06238083c00120c7e808dc22541126011b02558330a03370893044a8289c1216048d05918330402fa0f8b008b803fc00b20cb90000801541f5e08eb036281394005a0843066381f54164e0a890271826ac03360a4f054e812e41b1a0a4b04fb80894054e02b50158803840776063700d7828dc062e039d00bd82ebc12b2026a818bc1e6c0f2a079103d7822541126017305b682dac065901af84498225419820b27011280eec13ee08eb024681b14005a0843066381f540f36079503c881ebc0b1601af0764805cc02ea0b6b00ae8294c062e0b6d0196c0544029e0a3504c98181c065903178449822541982079b03cb81e540f26079103d7810fc11a2053b067b81564198605a307d4828d40367014905da406be0b160cc704498225413ee00e10475812340d8a002d03ea83304121609ab049d824dc06be027100bd80c5c175e06750512825641faa065b0252806bc1985) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa9f051b80bbc040a0ba30091406be105608950449829241982079f03ca81e440f5e08f5017880104024603d901aa80da4077e0aa907ab8097c105e037101b780e14041e0823054580212014b0893044a8289c16460cc1048582a74149600cf002281e7c02760001066380294146e0a9f008b83e2c02fa02a7015883d9402c603a901ec80d5406d2) (ReplayFast.packedGroup 0 0x1c386758257c1eca06c9066183e2c0c460a49057c82624035e))))
def a10 : List (Nat × Nat) := [(34,0x3e41e20a304c82000b0040), (44,0x3c41dc0d005f82e014609e04c823010007002c0154080034), (82,0x1e20b80518264100058028010007c02e), (103,0x3c41820a304c81fc0be04f), (127,0x5f01e20c105e828c11808003a018407802c), (139,0x3c41aa0ce05c028c132080037016008003e), (141,0xc105e828c07a035), (177,0xbc03e01e20ee06802c014608003b016006a029), (205,0x4b01fa0f107703401700a304c81c0080035), (209,0x4b01da0c105e828c0fa06c035016807803a01a80b805a029), (215,0xfe07c038014608003e81d80dc05e02c014007e03c01a80b805a029), (217,0x1c80d4066026812408a0420110048014006), (225,0x10107f03e01e80f106082f817a0b8058028c140099043021010007903b01780b005002000fc05c029), (309,0xb683d00f807803a81c80c8054), (391,0x26c12c07f03e41e80ec07483781b00c605f82e816c0b405702b01500a304e01f00ec07003401680ac04902280f807803a01b80d406002d0148098018006), (406,0x7c83781b00d706302dc132056), (566,0x165012408a04302100aa0490228048014006), (570,0x2ca0520190092045021810806802c01540a00490090028010006), (571,0x16502520c8057028c0dc06802c01540a004901f00c005e029)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3704fb82f2402b20205002c8355419c1000b844982254144e0cc70052820a4008a079f059183304027600010485823ac09c604e505938002c1492000d00918082419860959054a8389409560041007a80d141dba0cb904fa804841242095d05538269c1e2a0a4080a7c0f0c00f5000d844a8224c00160a49051382c8c1982090b047581394164e0a8902718331c014a0829002281e7c000203a901b280d5c06d2014f066182be40412000d051982a7c1a3e049d0202828dc0f320a45010282f3415520aa501c480e34146a0225011080ebc158e091d05258294c17060db70051827d4196e04f502be8080609de05068051c225411260a49010282aa40456084300a880974104a0ed28006c225411260cc3057c80da406ae035501a980f6407520a49066082c9c198e082903cf804ec121608eb007a80034093a044903cc82f34146a091d00518269c12ba023f01de8250c070a0a53050482ebc12f6089703b2827dc0387040d02114028e0f320041044a8224c1986082901c7835cc00f607f907a581f6c1eae0ed301d7801341b6e07850031400360f3e0cc7007a8225411260cc3057c80d6406ae035501a980f6407520a49066082c9c1052013b0485823ac0f2a079103d7823dc001a081105818129411aa00b703cc80d24146a091d00e18269c154a038f06ef801ec0402037307a581f6c19420ed3005180624022d01c3807a820a411260895066081e540f2207af047b82574022e023f01db8386c077a0d6d011580db41da60ca103e6825ec0145000d844a8224c1986036901ab80ea4149208290660812bc02c201c3051a83f54123a0893044a8330412ba000d011fc3e2c043b02a9031b4003606a600f500208045c06b20fcd01ec8224c112a0cc1009d809040f52079d03cd80edc1c3603bd04a1835b404560a5306cf80034180e0a3703d2815d4080e0bf90763810640fae0dd705d74070e112a08930661829240f2a079103d7823d4107e020b05e682ad404ca038901c681fd410460825010e8089405220ac701d780dcc193e0a4b05c182e7202c30895044982a940c160f2c80a7c0d54112a0893000582924144e090b04758139409c600a5059183304008a079f000082a54095204ab02508053c02fa024880a7c0f6411260895066082c9c027603b7070d80ef41286022501158294c1496091700a7832e420220aa680a7c331c01ea090b04ac80d6c027608eb044a8224c001a0a3702ba8053c0fae0aa1020d83384197e0cef04fb4053e112a0893051b8242c12b2004101af80d4c1052079703c98016c12f60abd04fb83b2419ee0a5a808bc20a40f8e0d708006c010401ea035901a9820a40f36079503c881ebc11ee02f5072c802c4016e000d04198223c19420b49005181f1c12f5000b844982254144e0b2306608242c11d604e505938138c014a004503cf804ec00020cc703cb81e4c124601c3008b80ea407b2035501af8002c1c22058702c7815e415de0a3704fa8294c20220b6d06f5805cc02ea0a3500a88053c02c2023f0124816bc1775023f8449822541982090b03cd81e540f2207af066182be404120237068880ef2046f089504498330c0f36079503c881ebc1f1602a90159818dc132609a70108c0db4071d000b808b80d8406be035901aa80f64075201c304918224c112a0a270485823ac09ca0a8902718331c014a0829002281e7c16460cc1009d80004046e0cc3057c8082400160f8b076580aa41972063704d382a94040a02110105828dc146a0a9f02c383f540c16032500208276c1eb6007a8005c225411260cc3057c80d7c06ae03d901d48248c19820b270663820a40f3e090b0475809040f52079d03cd81e5c0f2a079303c880edc1c36094306b680894045a022b011f8093414a60d9f052582a9407120579060383d54158e05ef03d2818dc170608d905fc836dc18820c45012a8250418620a65051b8311c0fb2000b063e4095611260895052983304164e0937046e812dc1a7e09f7027a813ec009609f5050c805d2046f0923044982254144e0b2306608242c11d604e5059382a2409c6013b066381e5c0f260959054a812a4095604a10020808dc049209430529815e40bde0cd102d582374146e0967017a8354c083d0249844982254144e0a950591833041f1602a900cd408de11260895066081e5c0f26023706b083bba022f0923044982254144e0b2306608242c11d604e50593801140f3e013b00008331c0f2e079300918082419860a95017a8058c146e0f8b02c3816ac022e021586ec817ba04130895044980bbc160901c384918224c112a0a27059183304121608eb027282c9c09c60cc70052820a4008a079f009d800040f2e0793040081fdc0386083b04238210c107e0249012a8292c13ea0a3501578163c041203b701e280f6407e6012302f7823940b860dd906fc8330c05e20ec48104c224c112a0a27048583f5411d604e30052801140f3e0b230660804ec00020cc707c583b2c0c6e0cb904d38181c19860af9010780e4c072a03a9022d808240245020f844a8224c1986038906a88082605de0aca80e1c1fdc0ffa0923044982254144e08eb048582a2409c60cc70052820a416460cc1002281e7c0f2e079307088161c0b1e0579051b827d414a608390422820f414960a3507ea8070c1f16063704d38181c0c160cc3057c80bbc1c6603a901aa80e2400f602150581835840bd501c3802281e7c112a089303c981e5c144e090b0491823ac1c22058f04fa840440af20a5302c3828dc16460cc1027282c9c09c60cc70052820a4027601c305ab80f6406ae03f305dd4070e1126089503c981e5c144e090b0491823ac1c22057905298161c146e04e505448138c198e00a5041482c8c1982004503cf828cc152a049f0661835841c6605eb01ab80fca014b0893044a8289c121608eb03cb81e4c153a0a4b005282014107608390524827d40d92058f07084029611260895051382c8c1982090b054e8292c019e0a4f002281e7c027600010663823ac014a04bd02758070c09c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89505138331c008a079f05918330402760001000581afc19860209009180f641c36024103d4802941ada0d9f060381e9417f206c9052480edc044a0a4b048b8250c14a6022b01b080d5c06ca082903cb81e540f260791047b823cc13ea0cb70553813d40afa06310313818b40a0e0e5f03f7822a4114e08a504c48023c1b6e0c3104ed8012c188e) (ReplayFast.packedGroup 1 0x956096a04b706708134c1b6e0c3104a282ae4049b09cf06234056601d60b7c802cc23dc11e60895044982f2413ed000d83ce81e6c1126))))
def a11 : List (Nat × Nat) := [(5,0x8003c41700a304c82000b0040), (6,0x1e20b8051826410006e02c012008003e), (44,0xd705f02e0146036), (81,0xb0038014608003f81f40f605802a812408a006), (82,0x7882e0146099040016008002e), (139,0x4a00d003801780a4048007), (167,0xbf82b00d803c01800b404800c), (172,0x9402a00f206801b80bc052008), (176,0x5f01e20ed05e82b414608003e81d00c203c), (225,0x6b82e016e0a004c8250110018), (256,0x6c034019a0c90630220090045), (260,0x3d01820a304c81f40f2075), (263,0xbe03f01e80c10518264100079036017007802d), (264,0x17c07e02000fe07d03a01cc0d803c), (266,0x2000fd07083701b00d006783041700b00500248114040), (270,0x10007883b81d80d005801fc0de02f), (283,0x17c08003f01e20d0058028c10007f03a01bc0cc06401e00bc00c004), (287,0x10007883b01a00b005181fc0de02f), (292,0x2580fd07883401700a304c81bc08002f), (294,0x16502500a8049022810c08403400e006a0300148048014006), (298,0xb7c12e09404041e80f106c035c1820bf05c02dc1500a304c824811408804302100f206e03400f806002f014807802400a)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89505138002c08e209f7066080c5409020a3302478000412160cc7008580a44105202eb00748048c068a020908088330c13ea06bf04ac8248412ba0041018b82b0c134e0f1500a7403a6112608950238827dc198e004b066080c5409020a3302448123c121603a901ec80d4c06ae035b006b803a40656091700be8292c06cb00cf01db403a606d2035501a980f6407520893044a811c413ee0cc70025820a4198203150240828cc0912090b036481afc09ba0a49066183c14041200e9002082b5c179a0e47065c828d4123a0aa68175c224c112a0a270005811c413ee0cc7000080114021602910025820a40f3e0cc1018a812041466048902478242c11d6079b03ce809040f520c1b060b83044185208f7047a822dc115202eb01d480f6406a6035501ab80d6c06d20cef006b832fc013e032b036481afc09aa04dd05248330c1e0209e300748308c019e081d0110808b4180e0a4b0529810a40f4a0bf90618811541bba0a7b0197827d20657009f06638012c10520893044a83304062a090b03cd81e540f2207af018b8056400c209cf04d882b5c0fe600ad00248324412b20cc3019580adc046d032b8449822541982079103d7823d4077a009901b7801ba062f0893044a8330411d60cb9080883b2c13ea03b7006782a9c14960a4902e782b3a05d708b3045b81f8c11260895051380004008a000b008580a440f3e047104fb83304062a048105198123c12160cc7047581e4c0246034500b18082405ea0cb908088330c146e09f5035f82b0c0b120a0501fc838fc118e08c5027380ace087604ca8148c1e7c112608950238827dc198203150240828cc091e090b066382a74149600cf014881f8c116e08a904c68257c1f1604d501db83c34078603d904ae8048c134e020906618400c12b20ac304e140a461126089506608242c153a0a4b006781e7c08e209f7018a812041466048902478331c11d60271009180d14041202f5065c840441e360cc3051b827d40d7e05890490804840a060a05046180edc14e604f9051a81fbc07a2083700ce409c611260895048582a7414960cc103cd81e540f2207af047a80f6406a6035501db80eec1f16017d043c80a9c1eca04d1026a83c1402420637041580104197209a705d78273c1a1607f9064880214106a006c8085c01140f3e0893044a8289c0016047104fb83304062a0481051981224091e000104858331c11d6079b03ca81e440f5e08f5008d8042c149e0a9d05258033c04aa04d50258809c41986100304ac80104020a0291053080acc07b2035301aa80edc07760f8b00be821e4054e063707308269c1e2a09cf068582a3400fd02b383cf8242c198e08eb044a8224c068a0e41065c840441e36096f04fa810dc124208c28148c331c112a089303cf827dc1982031501388330c2006090b054e8292c019e011b047581e4c1276093903f1822dc1166098d07c580edc1e1a03c901eb80f642022095d05618048c13ea0607017a802ac07f20a37006a823240b7203ff02c4832fc0d2a042107ff81a040ef60ecc8138c224c112a0cc1048582a74149600cf03cf8331c041209c700918263407b2029c812ac224c112a0a27008d8242c09ce095f035f822a41e71010b844982254144e000b0240828cc0236004503cf811c413ee0cc1018a8123c0002090b0663823ac11ea08f100258042c09ce06c9035f829241986020904e380454024608b7051280f6406a6035501ad80da4086a00e9006b818b401520e4705534042e112608950238827dc198e004b041481e7c198203150240828cc0912048f026a8029402460345010480bd401560cb908088330c146e00d70090827d40b1203c9016b80edc12420aa707ff402961126089504fb8012c10520315048580d4c06ae035b006b802a400c6006103f9832e41ec6012104b7800360876008e8005c01140f3e0001044982254144e090b0663823ac11ea08f3047882c8c1982013b00528002c0d9206bf05248330c0412012301ec80d4c06aa036101b48028c001a0af9027582ae401d209c7008a80894045a07e3045b822a4144a0fd5052582274086a0a3503168269c0c46083f010582ad413220aa7029c806440ffe101102888109201470893044a8330412760937047b823cc0262013904fb8011e00b2065f0231400361126089505138331c008a079f05918330402760001000581afc19860209009180da4075206c90524802941216000d00be80ae41496010b0102828dc153e020b051a8028c008e0cb9080883c6c13ea05890115c39ac0a0100a3844a8224c149207ff0400829bc17a209f5007e8294a008f090b044a8224c0d920a49035f8330c19820cc703cf804ec024603a901b48042c04160a3507ea803d406a60baf03cf8331c01ea0893044a8330405720a4b0485805f41f16013b009180da406be06bf066181b24149208f3047882644157a062d04fa8210c02ea0b0b00238028a02170aa90027c0ebc0719004783cf8048c06be08950449827d41492084300ba83304057202b701b480d6406aa035301ec8011c0082011700274028e112a0893052483f5413120a35072f8022e04160aa88027c2c2c112a089305248210c1982079f012081ea40f36079703ca81e4c0f2207af05798311c02d6028b01108396c173603bb040c83b4a008f08950449827d402e6082907bb8011c02960ded0032828d40162008b07ea81e040105000d844982254144e0cc7002281e7c16460cc1009d80004001606bf0661808240246036901af80d6406ae035301ec81b24149200a504148242c048207a903ce81e6c0f2e079503c981e4411e608f106b680edc1c3603bd04a18367c044a022b01b680dbc14a60c07052581e94122e0bf9000681f5410861011012a805cc02ea04fb0731836dc01460a37054f803d4009e09910313818b41cbe08a504c4830c40082010b0623809b61bda0b588027c20a40f36079503c881ebc1bc209cf002d8013c1b1d02558663820a40f2e079503c981e44112a0893044c80abc0afa015904fb8095400b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa2706608242c0016047104fb803a402620a9d05258033c164e0f6507c58293c12be08a303f7822ac116208eb0240828cc04aa004503cf80c54091e000106638048c068a0209017a832e420220cc3051b827d4200606bf04ac82b0c0b12095d0273801040a060a0504d383c5409320a73051a801ec14aa04f9041f8069c033900e9802281e7c1126) (ReplayFast.packedGroup 0 0x1a7848582574134e100304ac82b0c1e2a09c28085c224c112a))))
def a12 : List (Nat × Nat) := [(5,0x3c41700a304c82000b0040), (6,0x12e07782fc0dc03e01800bc04c00e), (35,0x7f03e01e40e605f02e016e0b2053028c0ec036), (39,0x2f80fc04001fc0fa074037817c0b803c), (69,0xb0038010007d03081780b004d), (81,0x3f81f00b805181d807e02f), (82,0xbc84001e20c105f82d81500a303f81e407c03d01c00d405e029), (116,0x7f03c4146099040016008003e), (133,0xbc03f81e20a304c82000b0040), (211,0x9604001fa0f1068030414607903480f006a029), (277,0xe806c034019a0c904402180a8048), (298,0x7882f81460a002000f406a02e), (310,0x5202680c805a01f40f206802c014009203c01a80a4048005), (312,0x2f20fe07883041720a8051823010007602f00f807803801b80d405c029), (345,0x7f03bc17e0ba05b027807c02f), (395,0x2fc10007f03c41a00c1051826410007903b01a407c02f), (434,0xbf03f81e20c1051826410007f03b01b809e03e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x829002580054023604e70099812cc003a0cc301048271c022a0107008c81f8c116e0a2507ea8308c086a089d051a8301c134e0a1f010981e94102e0bf906168115415d20cb907b183dcc04f2101101aa8371413ea0ebb03508292c06ae019700d781fb41076012300c8831dc062201830062c208c1685001d8259812fc13de0893044a827dc02660cc70025820a41216079b03ce809040f520c1b060b830441852095900208041418460c0703d282fe4018a001d00318115405160c30800ec242c12b2011300828331c008201150259812fc13de0893044a827dc0266011b0025820a40d72079f047581e6c0f2e079503c981e440f5e0353006d809a4010e009b075d8398402c60b5701a182afc063a031b0188828dc05e600ab0529803640aea0a85065f82734143e05b901ff81a4c0d2a0b5d021382d34134e0f15034e828d411660e39003f820fc0842006b0413824f4003a038c8085c212404b900c580208224c112a09f70025820a40f3e079b03ca81e440f5e080504918245c1242091d05248292c13ea0a3503f681f5420220e4703f082ba406a600db00bd8297c01560ac900b982dac104e0823006c8052c191a009d865f800c2002b0893044a8289c198e00e904f7820a4001604810519811c413ee04890247801140f3e090b03cd81e540f2207af000a8330c12b20041008580ba405e6009d04028245c1242091d0525827d4146a07d508088391c0fc203530043805ec068a017305b580c6c02960993003580a540109009d844a8224c144e000b0240828cc008a079f02478122408e209f70074800541986010b017a828dc05e602e906638242c12b2004104f78012c105206b903cd81e540f220937049a81ebc013a09f503ea840441c8e05ff01a98021c013600bd00bd80b3c068a031d018d8294c0aea0a850421805d415320399031c818cc1f160613030883aec059a009305258031410ee0b6b005c837b413250399848582564134e0f1501cbc182400f5009d844a8224c144e000b0240828cc008a079f02478122408e209f70074800541986010b017a828dc05e602e906638242c12b2004104f78012c105206b9047581e6c0f2a079103d781624013a0e6107fd80d4c04d20087004d80b3c068a0fff055f80c54063a031b052982a5c06ea04d10099812ec012e008f0745821ec058607fb03fe83d2c1e7607df07ab80e3604ba084905a140b0e070a02c304d1801ec11520a6081c2c18dc167a0a5881bac224c112a0a2703cb81e4c09ce0e7d0354812a406d305dd071b40276112a089305138002c09020a33002281e7c091e04890238827dc01d2001506618042c05ea0a3702c4824ec05d20c3f01798331c121609590020827bc00960829035c823ac0f3a079b03cb81e540f260791049c824dc126a0f8b030981844149607ed004e83fec06a6009b005e80d141d760e8b004982afc063a031b02608032c018a006b0273802e4187604990254830d418320c1506078309c16ce0c0505ff81e8c17ea045501b481eb400120e15062040da617ea0893044a8294c0f2e079503c981e4418860c470622831b419e604f901adc1774042f040b02b440276121609590020820a40f36079503c881ebc04f201a700438027400c6009303e682b4a02170cc7044a8224c1466090b04ac8010413de0829035c81e7c0216012301a18404406aa09f504908069c013a00bf053883aea002b0893044a8289c0016047104fb8331c01d209ef0025820a40d7204890247801140f3e0001048580824002a095907ea828d4042e0355049f82ba407520a6f04fa8248404260389010cc269c16010213844a8224c042602190105828dc14920587079340d5619720f6304b74085e1126089505138242c002a09590000801140f3e02090005811c413ee0cc70074827bc0096082902448123c0f36079503c881ebc11ea0f8b030981844149607ed010b824fc15d203a901ab81f340f8e0ebb00498324402520e9f003780cae10fe038e810bc224c112a0a270074827bc0c220a4b03f68184c1f16090b000a83f54146a0959051280004008a079f01048002c08e209f706638012c105206b9047581e6c0f260791049d824e40f5e08f5065c83d8c1ee60279080883c6c13ea092104eb8269c031204e7024b810bc118603fb04668238c035e00ff01cb80ea41d7600930091804c402520abf018881a9c0d060375077c406be112a089305678292203130829044a8224c026606a1075d80e5c071202190105817ac14910015844982254144e0001002281e7c04120cc70074827bc105206b90005812041466047104fb81224091e090b047581e4c0216012301a180c7419720f63080883c6c14a60dc504b7827d40afa0613049082a5c0a020a8504eb8269c002a04e700c4812fc032e03fb04ed8230c026b051d04e9400560f260939049a822540d2204330306814741cd604ed02778230c040a0e7f01fd8001c002a012b846d81082021708950449828cc0082004b041481e6c0f2a079103d780d4c06ae0359056b8018c016e0cb907b183dcc04f207f303e681f1c0142096f04c983e2c0c260d828074c225411260a270005812041466047104fb801140f3e090b0663823ac198203150074804c4164e0a9d04af83d9404aa0a4b045483e2c019e010b036481afc09ba0a49066183c1409be01ae8085c224c112a0cc105138002c08e209f70074804c4164e0f6507c5801140f3e0315048582a74149600cf008580f64077e035501a980ea4149e095f0451822a4116208eb0240828cc04aa0135009581224091e0001066381e6c0f2a079103d7823d409ce021701958330c20060959078c8129c139e0d0b0020801ec01060c91043a801b20657090b0663823ac048207a903ce81e6c112a0893010480dc41b3e0c0703d282fe41862045505d7828941faa09c9007f8125c146a0aa5052482954042602eb82c3828da042f090b066381e6c0f2a079103d78225411260f73013c82574134e01a706618082406e2036f05a282a94034602170148c3f541469) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79103d7823d407260353004d80e441d7600970047819fc06aa087f01d8834b400de0311000ec0df406f1001583c981e44112a08930005c31040f5a0c428000c224c112a0a2704858331c11d6079b03ce809040f520c1b060b830441852079703ca81e4c0f2207af047a823c40002004503cf8002c08e2048102478122413ee0a330074827bc0d72) (ReplayFast.packedGroup 1 0x8b004500318377401520355019e83aec01be00d68022c205c0f3e004b044a8224c1986))))
def a13 : List (Nat × Nat) := [(0,0x1e20a304c82000b0040), (5,0x568045021810800a), (10,0xad00a3), (14,0x9583e80fc07b03901a80b403a), (34,0x10007f83f01f00f106d82e416c0b005702a014608604202000f207403601700b203e01e80e807003701a80c005e02c014809801c008), (78,0x11604c82100ac01e00c005c024006), (98,0x7203501980c806102d0108074022010807002400a), (133,0x16007002000c205f02d81600a0020), (149,0x6c028013e09904a023c110018), (154,0xed06a031414608d), (196,0x2000ff07e03c41de0d005f828c14008003e81d00d804d01e00dc05e029), (215,0x8003781a00c90518280132060), (265,0x8003401820a304c81f40ba04d), (267,0x7b03781b00d7063027c132056), (268,0x8003c41dc0d0058028c0fa06d), (328,0x3c41600a3043021009802c), (353,0x4b02000ff07e83c41dc0d706803241780b005181bc07803001780b404800c), (373,0x1c20d904c8218108054), (405,0x17c07e02000fa07403601ac07802b), (426,0x4001e20ee058028c0f2069), (429,0x7f83d81b00d7063027c132056), (436,0x7f83f41f60df06b827012408a), (442,0x8003fc1fa0f6077035c17c0b005182800fc040), (450,0x4b02000ff07e83c41dc0d0058028c0e003c01800b404800c), (459,0x2580fd07883b40d803c01800b404800c), (460,0x12c07e83c41da0c105180f0060024)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41f06fc82c6406db05d502b5408be11260895066082c9c11d608c3011e823840995014d844a8224c13ea0cb702f88140c0a6208c2803dc00041126089505138242c11d6007b0455805341f5e048d03628166401520b2305448139419820b270470810e40996023d04fa800b40be2031302238112c045d023d844a8224c03de01d706708294a03e708950449827d4005a05f105998111c0479014d803d81fbc1156010700228225411260cc300008289c198e079f00a681b240d720a490660807cc03da01d900f88079413ea0a53051b80abc19ba014104fb828cc062a0131015b832e41eaa0503055382814149604f9051a820dc05db02b9050640ade0f3e02f100758353c06a6017680a6c1e7c00f608ab008380114112a0893066180004144e090b0663823ac1276093501aa8053403e601ed00ec807c403ca09f50529828dc055e0cdd00a0827dc146600eb01788193402ee039300ca802f404f20fcd04ed8101c0a0e04210150c15840aa50279807f83c1202ef004b044a8224c146e09f504148242c0f36079503c881ebc15ae0ddd00308273c13620fd507828272401fe07f9040080124178a0a3504d380e7c16de09dc80a6c224c112a0a270663820a4020e0cc300008242c11d6079703c9829240b260e11023881204091e048904fb828cc0096008d01a982b5c144a0d650782402360f3e02f1044a8224c1a9e0d3d066082a1414a5008183cf82254112607d500ef82df414a6035305428353c1981007b844982254144e0cc704148041c198600010485823ac0f2e0793049b824d4118607d7044c832dc112e007b03cf83c6c03da01e900fb8077c0bfe0a4905ba828dc14a606c905a08171c1e520e11042283304146a0471024783e3c13ee0b7d016782de200f70107044982254144e08eb04858230c112e0cb7044c81f5c198e082900228330c00020faf024681b140b3200a90790807b403de0f8304218075c03c60b23054782a2414a60cc1059383e9c1bba039301e08036c010e017b016780534146a0fd50020809e4134e0433003d835cc010207db07a5801a405420b2500468046402ed02a1866383e9c01c208950449828dc091a089703eb8330c0f2a07910548825f414ae038901c78101c10960017864e8005a011b0893044a8289c198e0fa7002580384091a0b23066082a3c164e08eb054482c940caa03b7006880234197e04cb020f8231408920bca80bbc224c112a0a4b00f1828dc03ae0a53042183e0c03da07d7011c808b412aa0e5f029c805dc14d20aa5028a8190c12fa029582af8156204f30637011f8379a029b08eb04858230c0fae0cc7065b83c84112e0f8304498225403ae0a5307d38377402f60269006d80f040726004b00708330403c60a370421807bc03da059903628123411320cc303cb81e54002a0c4503d082fdc17fa0c0303cd81e74048207a9060d8305c18220c29049d8082c0692064304be80bf405da0b25032a830fc1ad600d7065f8027c083e0c2306108234c180e0c2503d28303417f20c13008c8292c04f202450116825541cbe053900bb8157c029a055904948145c0b7d027984498225414960cc103cb81e54002a0c45049c824dc126a0f7501dd80edc06e202b7061d830d4183a08cd02ea8299c0a72026100c8c24a40bdd0119844982254198200cf06ac4041e008a089504498330c00020a2704858331c11d6079d0458822dc11760923048b826941242091d05248292c1a7609f5051a812340d8a0599005481f5403de0f8300eb8078c1646041b020c8294c146e0cc1065f81034089209e507d38033c01c200bb0083825dc13da004b0592825f40ce2034901c9825aa020f0895044982474146a0cc3049182924041608b70312818a413920ba70020803a605420b9e805dc22dc116208290415825dc0c4a09c88022c225411260cc300008289c15f200a903cf82694112a089306618289c15f200a90037804640f2e0795000a83114121609c7008a82894113a0c2b03d182ffc180a08f50478810d4134e0fd5051a8041c0176079f0663823ac0f3a079b049d824e4126e09350022820a4149e0a9d04f780954131a04b5025e812c414960cc107c58188c13ee0b6700678084c062a0c2701db8303c07b603d9060a80e441a9e0c1901b680dbc1ee60279006fc30fc014b0c3b061a40116112a089305138242c19860af90054801bc022a0fd5051a8271c144a089d03f180464020e079f0663823ac0f2e0795000a831140f36079d012081ea418360c170608830a4008a0a4f054e827bc04aa098d025a812f4097204b10525833041f1609f70611820dc019e0315060380edc0f4a03d101ec82fe41a9e0c2d0532811541f720fed0411831c200df08950449828cc09020ee88022c224c112a0a27066182be40152079f04858331c11ea08f104e380454008a006f007a822cc144a04890052810d20153090b0475812340d8a04e28037c224c112a004506608330c022a0a27057c823d411e2090b0512810d41faa09c7045981f8c00020cc7047581e7c01ea00a50238827dc009600a90098801bc09cd00a9844982254198209a7051a81b240c5a0a49041f8082c03ca01ed00f980764154e0a3704fa814040a060a530278813d4031e0a4b01e783cda014b0893044a8330400020a2704858331c11d604e3009d81b240c5a0a4900f8807b403e601d90553827d408360503052983374197e04f504fb827b41495006f866381e7c01ea0893044a8330419860115057c823d411e2090b0512810d4134e0fd5051a804640176079b03ca81e440f5e0471026a827dc014a0213018a8353c19720f73013c80d54062e0ecb021d80f6c078a039105e18023a008b089504498330c022a0a27057c823d411e2090b0512810d4134e0fd5051a8271c113a01190083802ec00020cc7047581e5c0f2a0015062281e6c0f3a024103d48306c182e0c11061481e4c177a0b23035c827dc091a048f02448139c0426004b03cf804cc097e04bb02598287c18460c0703d282fe4185a0455053283ee40089) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f7047a81bb411e606e9047881b9c15f60ad9058c8152c0e96070d0391815ac0ada073302f782c940cc20b0b0299814ac0e76074f039f81c3c0e3e071901be80a1c1dae0749031981c74134e0741036640df601c2082906ee8295c07260041013c40de61126089505298289c091a0b230660823ac09ca0b27054481e5c0f2604cb032a810340cea) (ReplayFast.packedGroup 1 0x6fb0cc703ea81bd419820b2703828330c1742075f0397826ac0dd6070103a2801140e06075b03b081c2411ee))))
def a14 : List (Nat × Nat) := [(11,0x2500b405401d007803801800a8048014004), (34,0x3f01e20a304c820008003d), (55,0x3f01f00c105e028c132034), (61,0xfc07883b8146099046020008002f), (64,0x1f00f106c03401820a805182000fa068030016409203801b80d405e029), (70,0x2f00f807883601a00c105182000fa06803000e006e035), (82,0x3a11bb41d40e607201a80cc064), (84,0x1f20f106082f0132040), (93,0x1e20d1058028c062029), (111,0x6ed07903a81cc0e403901a80cc064), (116,0xfc05a02000fa07402e013407803801a80b4048014), (131,0x3f01e20d10518264100040), (140,0x5f81fc0f1060828c13208003b013c06e02f), (166,0x7c83c41de0d8068033c1600a30500264118048), (187,0x4a01e20c1054028c11808003e81d00d006102a012007803801b80d405e029), (200,0x8003841bc0db06c03401960a0), (249,0x10007f03e41e20d806782fc17a0b805a828c14009904401e00c2048), (279,0x3f81b00d006082fc1740b0057028c13208c04401840b2049), (286,0xd806082dc14609904401840b2049), (316,0x2f80f1060828c11808003a018407802c), (330,0xf707a03701b00d706a831c188054), (336,0xf406c035c1aa0c7062025c128054), (347,0x1f00f106082a014608c04001fc0fa068030815009003c01b80d405e029), (374,0x7f033810007f03b01780a004f02300f805e00e), (438,0x7b036c1b00d7069033c12c056), (444,0x2000f906c033c17a0b0057028c13c09903c0158080018), (446,0x1f80ef07583a81c80db06d03301960ca04001fc0fc07c83d41e20ef06f03601ae0d5068033c1820bf05e82e81700b405802b81460a004c825812a08c043021010006e030815809204001b80d405e014)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cc8189c2254112609f505138242c11d6048d0547817c400aa0b230189802a2056f08950449827d4115208b303f18242c0f2e079305258268409ea00fd0599833040a6e0de502f880de4056d018980a6801ec115208b303f18041c112a0893066180004144e090b03cb81e4c0d8a06b903cf80204198201d900f88079413ea0a53051b83374028209f7051980624149604f5007e80adc0a6e0de501bcc38fc11aa05db06a64062611260895035c83304019e0188815bc2254112609f503cf822cc0fc60ced0197803f409e20d4f051a80d84107e020b04dd8063a031306c503cf8331c1126089504fb803ac0d720cc1018a804c4009608290485823ac11ea08f303f680ae413da0119065f80f140836008f026a8110a029b007b04598041c00020893044a8289c121608eb07c5805340c260615021d83304149600cf03f6820ec0452079f00f88076414a600810670827d4031209f70273804c4062a062707034062600020893044a8289c029a043b011481e7c03e2061505258184c198200cf003d822cc198e08eb04fb80624062a00eb026e827b4197e041a8114c242c0d8a0a8e80c4c224c112a0a2700a6818541496061306608033c0876007b00838330c0002090b0663823ac151e04e503cf8120403ca0f370519828dc07b201f306a7405361f16007b045981f8c1126089505138331c105201070022800040ec2090b03cb81e4c12720937037a805341496061d03f6820ec177a0b23035c827dc091a048102448012c0f3e008105198076403e201e504fa8294c146e0189046a807cc056e022902eb8177411a2049703cc80fe415ae0cdf00d28276203130893044a8289c1646048d03cf8330c09020a3301788020413ea0cc705de827dc00960489035c801ec11660829008380114121608eb0273813041d76009b00c4828d41faa0a05065c82b5a0313089504498330c13760188815bc1cdc126a0893044a8289c1646048d0240824ec0f3e0cc3051980bc40c9a074b051b81c940dca0a530394827d40e260489037581be40eaa0cc705de827dc0096048f037e81ae41496083b039083e2c0e8a072f0454822cc0fc60829038181d6c121608eb0384823dc0dee08f50376823cc0dd208f1037381e5c0f2604d1046a81c1c02ee01f3039e80adc197e0413037081b7c06f2071d051a827841c7e020b038c810c4085e0497039881bbc0e8608d1071c814ec08c2073b03918155409e2092b038581d5c071a07110281839ec0c560abf034f81d240e9e075d036740e3611260cbf044a827dc0d720a4b0663813e40ace06a7006780c541bed0379866f839ac054102b7839e8224c112a0a270475822a414a60b230268805dc091a079f0240828cc05e2074b0372827d40e26048903758123c0dfe06f903aa82ef413ee06fd035c83e2c0e8a08b303818242c198e042104f281b74056e0621031581d0c0e92037903cc83f34017a0ad681bcc1b8c16460893044a8289c09a20707046a81cdc14a60729039081cbc115208b30384823dc0dee08f50376823cc0dd208f1037381e5c0f260a2902188125c0e3a0a3504f081bbc11a20e39010581c64139a053b039d81cc4157e069b034f81c8c0ada074f03ab81d7409f20357838781b42056f08d504498225414a609f5045981f8c0f2e07930280828140a92054504f0838fc0ad60497034d8096614ee08d080f9c2254112609f50459824e4126a0cb904ae8281415d901778409839e2029b007b04598225411260cc300008289c121608eb00a6807b403de01d700408294c091a06c500548106c0816037880a6c184400020893044a8289c02ee01d900a683d5414a50177844a8224c13ea0a270485823ac0f3a0d3b024681b14015205f1002a8139403e6031280a6c2254112609f501578184419820cc700ec807c403ca0a53051b833741666014104fb817c41466004b00988353c06a60357050c8056200f7010700228225411260cc300008289c12160cc70475801ec029a079f0040827d4196e02af02cb8230c087a038d01c78076403e201e50529828dc19ba014104fb828cc02ee0611019780adc19810177844982254144e000100228041c00f60f8b00a681e7c010208eb0485832dc1186043d01c6809640e760cc304fa8165c071e01f100f2828dc02820a33017881d2c198e01d905298337413ee00eb037f81be40dfa0725037281bd40fde02af037581d540e8a070303ad81d840e120793049c824dc07f6061d04658231411c2040b035c81c1c09ce04210257827940dba039100bb80e4c017a039d87e6809e2072306e303908224c112a0a53039481cdc0e5e09f50389823dc0dee08f50376823cc0dd208f10373832e41ec6095d019e81cfc140a0501028181d24134e043303a781c7413c204f102a48151409f20741037781c640e1607330391815ac0e1e06db05c381d7204b3089504498330c13ea059701c7807c403ca0a3700a0828cc05e20cc7065b8076414a60cdd04fb803ac11d6090b046181fbc055e0245012c8094c0d9205ef02d4828d4138a038901c980e8402ee0cb907aa8140c13b20a4a81c7c225411260ed881c6c1fbc0f2608950117c14d403ef08e301fd402060f3e0107044a8224c1986000105138242c198e08eb03cb81e4c03da101100fb829240d920e11023881204091e048904fb802041465014d803d83e2c1126089505138331c1052010700228330c0002090b047581e540f220939049b83ebc091a06c504d58166401520b23027283304164e043b030e805340faa01ed00f783e0c03ae01e30529828dc1f4e00e1002580de4118a0813046e812dc083e09e50117819bc0cea0cb904b582c941ad20d6b01e081fc40fea07e700188356c1ada0e1b011c80df618fe09c08117c00041f5e0893044a8289c11d6090b0083801ec0b32048d0591824e41f1609370362813940876061d00a683e0c03c60a3700f7802a403da01d701bc82374083e09e5036e811240df208e5039b812dc0dfa06e30544808bc11320715052983e9c0e4a0729037281d4c06f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b7041d8331c009609f5015781f8c1052090b049c824d409a204c1025d80e4400920b8d031b8269c032e089f044e81832032f04b3044a8224c146e0a5303cb81e4c143e09cd02eb8104c1cf604fd02304012600960829047a823c4112a089300cb8026c15ae006104d8828940092002504d3810d20723063905908385c134e038d85c680de605a6) (ReplayFast.packedGroup 1 0x24c23ac0f2e079306928353c063e0cc10591801240d4a04e703548175c0bba08d504b040126112a089306618294c146e))))
def a15 : List (Nat × Nat) := [(36,0x5e02000fc07c03d01e20ee06c035c1a00c1058028c13208d043021010007d03c81a00c205602a012008003801b80d405e029), (61,0x7e03c4146099046020008002f), (64,0xfc07c03c4146099040012408002f), (166,0x1f80f10778360146099040018408002f), (187,0x3781ae0be050027c13208e), (196,0x2020fc0788360146099040018408002f), (249,0x2000fc07883601aa0d005e82c014608d03c81a4090029), (251,0x37c19c0ae047822810c00e), (276,0x1f20f106082f8132040), (279,0x3bc1be0ae047822810c00e), (300,0x1f40de06e03481940ba04f027012408a), (393,0x10007c83c41680a304c8184090040), (427,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c00df06f03701b60da06c835c1ac0d506a034c1a40cc0658328046), (444,0x9782000e206e03601a00a0030), (446,0x12908b82700b805a01e00e804001e00a004801800a), (454,0x5702000e206e03601a00a004f01f00c005e026), (455,0x1e20de06c0304146060), (462,0x5f02680f106082d014608c04001f40f207403080f0052014)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f700708242c07b603c101e480f54175e00d507ea809e4015a0a3504f08016c0416059b04018167404c1002d84758190413e201ef00164079e1126089505138242c11d604e500f18079c196e03130568800b2027f0893044a8289c00920a4f047580004008a0107004080adc1b1a09f70663803841216097707c581e7405720d3b04d581394097a09ef066082a74149600cf0661809ec0c820a91009f812740cde0b2503cc832e41b6203c105d7409ee1126089505138242c0092097707c581e7405720d3b0527823ac00020045008380204056e04e5025e827bc19820a9d05258033c19860cc7018980b34197202870140809ec0ce20ba7031982c9406a20db08166c224c112a0001004081e7405720d3b01898075c14a60a27066381f5400920a4f047580114020e02b706c6827dc01c2090b04bb83e2c135604e5025c812f4151209ef066082a74149600cf066181e5c0f2a0015062281e8417ee0bfd060181e6c0f26093b049c824dc059a0e2d044c832ec06c20db107d483dd407720b250193830fc1876037101b9819d412fa0671061081884184a09c90606820ac00820baf060980e4c010e034901b1839ec0ade04a502a1806ea06c708950449828d413920cc3051381e5c0f26093506fa814841eb2092f0129830740712029f814f830d206c3090b01ed80f04175e027904e481884174d02cd839e8000401020893044a81e7405720d3b01898078c0e4a01d7052981ca403de06e5037c8289c00920a4f047580114020e02b706c6827dc198e00e10485825dc1f1609ab037581394097a0705037e812e4151209ef066082a74149600cf039a8330c1742075f037981c0c0eb60761038481e6c0f2e079503c981e440f5e08b3046a8106408360b5105e5834e4080e06e10450810bc08620817029d81b740e3a0a3504f081d0c0dde0723010581c640e6202cd0592815941b620e3901e080f2407aa0e9900688035410060823041280144013e0d488166c3e2c0e8a0893044a81e741a760753038081cbc0e4208f7037b823d40dda08f30374823c40dce0751033a825f40ce2054d03a5817c40c56070d038a832ec0e920711036b40ae611260895051380124149e08eb000080114020e0081015b8363413ee090b0272812f413de0cc1054e8292c019e0cc30663807b403e201e5009d832dc08320a3702018101c14660313015c8230c12ee01f307c58353c07b20db0815cc225411260a3301788242c1152043701aa8353c0752035901ce40ade121604df04498225413de0cc1054e8292c019e0cc306638123408e20481026881e7c13ee0a3304af83d9403da01d900f280c5405e208ab03f7822a41f1609f50529828dc03ba0a3501a480e840752019d0692813e41972050280eec337c140a04f9065c8067406c60d4e80cbc1e64112a0893066180d24011b039505e0402061126089505138012413de0cc1048582a74149600cf039a8330c1742075f03908293c0de60107002281c0c000207610663823ac0e12079703c9824ec126e0739052483ebc0b2606c902f38384416ea079f023881204091e0489049281bf413ee0d21051981bfc0dd6075101788020409a208d903838257c1eca08ab0451835940bbe06f103cc820ac00820189051b807a40119018983cc8225411260a4903648330c1e5205ad051a827141782014d81ca80e22011b08950449827d40e260f8b03a28330c146602f103a581be4124a0593039781d6c11ee06f7047a81bb411e606e9047881b9c0e4e0a3706d48259c03d601d50398816f40dbe0421037281ca4197e056302ae81b840e220507028181c8c0a32051b02778144c1972062b03a181c6c0e160719039e81d240db10081844982254144e004904f7833041f5e079f03c981e5c12160a4903648041c0002059304758384408e209f7018a81204146605e705ba824940912048f054e8292c019e0a4f00228331c09ce0dcf025e833fc11ae05b1051b809c413a601e906a3827d4196e007b865c814020093010700228225411260cc300008289c121608eb03cb81e4c00f60049052483ebc0b2606c902f38384416ea079f00408235c08e2048102478249413ee0a3301788053414a601d5018e828dc031204e7009982394143e0fab01d480f6c062e008c80c4c1e4c112608eb044a829240d9205e7046b81f8c1e5203f904fa81e7c16ea08a904598330c12160cc703cb8125c03e60a55073a83584011a05d3052580f641e6d014d844982254144e079303cb8242c00920a4903648041c0002059304758384408e209f702f382dd4124a048f003d8235c1f5e079f04598331c10520045066182a141e8e05cb06608292c02620315015c83cdc13da03c501e3800dc1f960ecf07148289200930001044a8224c0092013582c28077414a50049803d822cc1126089505138331c1052010700228330c0002090b04758053403120219002481f5403de084300eb8078c01020a53051b81234135600a907c183e9c1e4209f1059182a2411aa0ddd0660812bc059e042f001d818da0093018900a6801ec1166010700008224c112a0a27048581e7413ea0049051b807941a7605f106f7804d40c710049844a8224c13ea007b045980004144e08eb00cb817c40092079f0519807c413e1019780c480534020e0893044a8289c12160b2104238065a00930893044a8289c055e090b06618041c029a0189010c801ec11660cc704148011400020cb902f881e7c03b201f1002480bc414a603a901a983384071209f701058012c15ae029080cbc2254112609f500cb8289c12160cc300838053403120219003d822cc0fc60939049a81404140a04f1051a818340416042f00c7802a406c2004903cf4065e1126089505138242c1986010700a6806240432007b04548331c10520001031c818dc197205f103cf8076400920a5301b58268c05990049849a8225411260cc305138000403da01f100f2828dc02820a330178824ec0312031303268331c03b20a53003d822cc13ea0cdd04fb803ac1216014d01aa8041c0091) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9ab037581d4c097a070506c681bf40e02072f026f827bc19820a9d05258033c0e6a0ba1078081d7c0e4206f3038181d6c0ec20709047b81bdc11ea06ed047981ba411e206e703a6801540cea0715065d82c940aca071103a7802b41b6202a703a4818dc0866060b037781c74146a09e1010581c640b360731036b815240e1900ad840b8224c112a) (ReplayFast.packedGroup 0 0xab074103a3822a40e4a))))
def a16 : List (Nat × Nat) := [(22,0x2000f907883601aa0c105f82e016a0a304c82200c2059), (36,0x3f01e20a304c820008002f), (42,0x1e80eb07483681980cb06502000fc07c83d01e20ee06d83601ae0d506903401820bf05e82e01600af056828c14009904b825411e08604202000fa07803601a00c205a02a010007803501700a402c008), (61,0x7883601a00c906202200d2048), (64,0x3f01e20a304c82000c0040), (70,0xbe82b00fa04d01e00c005a024), (86,0x2fe0fa07883781b60d506903381820b6054028c11808003e81d80d006102f014007c03c01a80a402c008), (154,0x1b209904302100c2059), (159,0x8003f01e20d806a82f41460990470200080035), (166,0x9683f010007d03a01b00b803c), (196,0x3f01e20dd06c03541820ac051823c10007403000f0060024), (203,0x1f80f105e82c01580a304602000e806102680f0060024), (238,0xf807883601ae0d5067033419208804001fc0fa07903701780a004f02400dc06a00e), (243,0x8003e41e20d805e82e014609903081640aa040), (335,0xe2c6ed07201f40da02d), (347,0x1f80f106c03401820bd05c828c132080030816407802e), (348,0x2000fc078836017a0a304c82000f2040)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x749036940836112a08930475801140102079f00f6807c402820a33065b8076414a60ce104fb8331c121609590020803d4017a0407005c8027c016202f907e68400c010e039904d281afc034e09f501578083413de0a9702ee808fc1ad2024f8451805da041b079f00ec807bc1126089504fb8294c03da0793049d824dc1a42020d02db81504146a056b03f08238c1479020d840982254112609f503cb81e54002a0c45012081ea40f3a079b049d824e40d32068101bb8307c182a0c0f061382d9c180a0bff03d1830ac0fbe0825063f8093c041a0a5f051a81fbc19be0e6b0695810a203df0893044a827dc14a6093b049b816940a7606990498819ec0ad60d210660401ee03d6079f044982254144e0cc70475800b400020045002a8020403da01f100a0828cc01ea090b04ac80104196e01d905298338413ee09f50157826940d7e100303cb81e4c164604e30544813940832041b06608046c09520407065f8102c164e0315003d82b6c099605a500f782a74149600cf011c8115404e20baf052b80f04010e02f901dd80e64150d0271844a8224c146600f5048582564008209a5035f8069c067e0ba8811cc1e6c0f3a024103d48306c182e0c1106148302c0f4e0c0105fd80a2c18620c3305fc8202419d101ef818a803d400960cef021d8036c1cc20ad680f5c224c112a0a270475800b400020045002a8020412160959035f8331c091a09ab054782a6c1c9e063b059180c4c198207d500f68075c164e0cd5033a8294c19720b2507d380384175e03c100f5822c4122e01e7008cc0464149501eb844982254144e0cc70475800b400020045002a802040d7e048d04858393c062607d504ac807b419aa0cb904d582a6c03ae0a5307d380384175e009b00438036c0782063b033a8195416460cc1059282a3c164e01ef0054812a40236100303cb81e540f260791011c8012c1ad6024900f58035c197e03b7070d82dcc0b6e05a5004f8107c04860f41051a83644080e07e106db831fc048b09c10018408e61126089505138331c005a10030485825641536004100548046c11d60001002280154010206bf02468393c062607d500f683354197209ab00eb8294c1f4e00e105d78021c073203c10591833040c760675059282a3c164e0a4f054e8079c149608ab04548033c14620e3480f5c224c112a0a270663800b42006090b04ac82a6c008200a9008d823ac00020045002a802040d7e048d072780c4c0faa01ed066a832e4135601d7052983e9c01c20baf004380e64017a009b006d80f040c760675032a82c8c19820b25054782c9c03de04a903cb81e540f2607910025835ac049200d7065f80edc1c3603bd004f8107c04860f41011c8101c01620383034c819f416f60db70047800c40fe2037c80f3c224c112a0cc1048582a7412ee0a4b07c580d92026b0893044a8289c11d6002d00008011400aa0081035f8242c0f2e07930491816ac0bde01350246802a41c9e04a901898347403ae05c10529404d6112608950513823ac005a005502d581afc124600010022817bc0102024500248331c2006090b03cb81e4c0f3e01ed00ec807c4196e0a5306708171c0b9205c502e0827dc19820adb05258139c164e013501ff8373c149e004b079b83c3c03bb07ed009fc0f14011d01358449822540b8e0cc10593832dc19c209f703cf80c54198e01410519803d40b8a0a4b02e0827d4124608eb03cb81e4c141e0cbf02b18157413da050302aa8293c197202f905bd8349c102203d902138041e166a098c8040c225411260a2f05244015600020045044982254144e002d035f8242c11d6079703c9828dc00920a4907d780e3c12460d2f06ae8179c0f3e048104e9816d41ff201e900f58259c14a609f5065b835f20093000100228224c112a0a27001681afc0f3a01e5069d8123403ce00a88022c22541126096902c6828da005b0001044a8224c0102013500408224c112a0a270024827bc1982090b054e8292c019e010700228330c00020cc70475800b40d8a079f00f68076403e201e5065b8294c146e0ce100a0827dc14660315002a81064080e007b009f8134c12be0f6500ccc188c1311013f844982254144a090b047a823c41e0a043503118263201ab079703c9823dc11ea08d105bd8125c13c5007b844a8224c146609f503cf83f3406b2019906928276c00f50057807080f1c079203d905ac8034400ae0d24802ac1b140f3e089504498330c05e209f504858137c13de0cc1054e8292c09aa04dd04af83d940fde08a907c58189c03ba09bd0280828d4179a039f04ed400b601020893044a8289c009209ef06608242c153a0a4b00678293c020e0045066180004198e08eb0016802a400de0ce302738138c0f3e02f1007a827dc097a048900f680794062a09f5065b828dc00aa0d25065c82574140a012104d3828d41b62020b0056c0f6c0711005584498225413de0cc101ec809c41b620f8b04c6400b60e5e0049044982254144e090b00408137c13de0cc1054e8292c019e0735066182e841e02075f03908293c0de60107002281c0c0eb6000103b08331c11d6070903ce81e5c0f2602b7038082a2409ca0d8d025e812e40dfa09f7038280ae40ea60d3b04d581bac03ce0725051b826bc027e00e10455822a4086e021903a0800b40df2031303ea807bc03ae0f2103728106408360729052981cf411a6040706fc832fc179606dd029d81b840e460055057d815340a96074b038681ccc015a07510338817c40e2a0cbb0388839ec0b82092f039d81c6401aa082d03178295c00820988806ac1d1c11ee06f7047a81bb411e606e9047881b9c0e920637036a810cc0ddd00ad829d8224c112a0cc10592815940cc200ad0090836c200ab089504498000401020a2700228041c009202b703ce80ae41a7601e7051b8242c11d604e504d7804fc1156002d01898075c14a607970527812e40f2601ef020c837e40a760723020d832fc0dc20817020381b7411a60bcb0663810dc1e42073d039481b940faa06f906618086400a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x893044a8292c1076073703a681d640dc6074300438069414a6072904fa81c4c0e4a072f03a2809ec0d32028102a28141c156204f903f08067404860a5e8140c15640ad60a47034d813f40c71027b839081bc40e0608f7037b823d40dda08f30374823c40dce0895044982dcc0b6e068902a0815240e62071d051a827840eae072303868365c0e32) (ReplayFast.packedGroup 1 0x4870cc104f782a5c0bba017704548228c114a06f505258090c1f16027b8155818da0487))))
def a17 : List (Nat × Nat) := [(22,0x1f80f10518264100040), (34,0x6c828c132059), (36,0x3c414609904001840aa040), (42,0x1e20d40518264100040), (43,0x5fc1f00b605a02000fa07903b00f807803701a80a402c014), (61,0x1e20b80518264100040), (64,0x3f41e20d806a828c140060), (86,0xbf83f010007d03a01b00b803c), (106,0x7d03681820af056828c13c09c), (131,0xbf03c41be0af051823410007f03b017807c02e), (140,0x17e07f03c419c0c1051826410c08404001d806e02f), (154,0x1e20e10518264100040), (159,0xbf82b80dc03e01800bc04c00e), (204,0x2020f1077828c11e02c), (238,0xbf82b80dc04f01f00c005e026), (243,0x5f81fc0f1060828c13208e04001d807c02e), (245,0x1f20f10518264100040), (247,0x10007e83e01e80ec06d83601aa0b605182580f8056), (262,0x9483f41f00f106a830417c0ba056028c13e09c04c825812a07f02c8150078008), (284,0x59505d028c13c09c), (289,0x8003fc1f80fb07a03c01c00df06e036c1b40d4066032812908003f41e80f107603601ae0d506803241820be05e82c01580a3050027c13209604a822010c08403f01f00c205902b015009003c01800b4048008), (290,0x2580b405601d007803801800b8048014006), (295,0x3781ae0be057828013e099), (312,0x3f41e20c105a028c0f206902c80f0052014), (317,0x10007883b81d80d005801bc09e02f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79503c8824dc126a07af044a8224c010203f10505818dc0bfe0f8b03088226414960a73010f820ec0fda0b93066f8067c033a01cd0128828d403060165042682d0a02cf0893044a8289c0452000105368331c01d6004b053a820a400c601a5054181b2c1216079703ca81e4c0f220937049a815d4009203f10505818dc0bfe0f8b030882264152e0a4b010f820ec033a015d027c8059c0a0e0c470278806861eee0c6a8049c224c112a0a270114800b400020a6d0663803ac06a60b8f066081e6c0f3a024103d48306c182e0c1106148308c180e07a505fc8026c034a090b04ac8012c10520a830365829d411d6079703ca80054188a0937049a8294c0aea004901f88282c0c6e05ff07c58184c0c220a9700498292c00d6083b012882994185601a1046681e8c0d360bff051d83014146a0b6703f08309c14be0c0f012583054033e0181060f409460fbe0825052f406861126089505258294c0aea0cc103cd81e74048207a9060d8305c18220c2906118301c0f4a0bf900d281e5c0f2a0015062281e4c0f22093703d7829940bba01770353839ec11520689027c813f4190e01a10558807ae03020b42809ac0cd414e100d9844982254144e000105368331c01d6004b041481b2c121608eb006880ccc063a031f06608294c1d760374804fc224c112a0a27000082a0c0d96090b0663823ac026a04e7024c812a400a90075804f804a401b10055811c8233417ea07a305ff830140f36079d012081ea418360c170608830a404a10049844982254144e079703c98340c1491002d844982254144e000105418242c0f2e079300fd8011414920ff906818294a00030893044a8289c12160cc7047581e6c0f3a024103d48306c182e0c11061481e540f2207af0000800b4200606bf04ac8011400aa008100f581e7c134a01ed00ec807c413ea0cb7052980504055e0ce10519827dc0082004903fc811540f9a07c705fa80a2c191a07a305ff8301400ea009d009a8139c093204a90253808e4119a040b02108101c04e2020d002582b5c010e008300348094618460b6706038309c0f4a0c0f05fc83054185a024384058307a041b089504498293c1146095e809ac09040f52028b03ce81e6c112a0893009a8293c096204b900ffc30c404720bf906dd8339a026b024103d480a2c01ea0893044a827dc0f36079d060d8305c18220c290025804cc01ba00d1006c80c54013e007b06604037612160959035f8400c01b600dd00d382b5a013b079504498027200eb024103d48224c112a0a2706638012408aa028b0475800b400020045002a8020403d6079f00f6807c402820a33065b8076414a60ce104fa80abc134a090b04ac81afc0f36079d060d8305c18220c2902558041409ce0097003a801ee097e04b3003d402fe18460072803ac224c112a09f706638293c009604ab03cf8242c12b206bf0801824e4126e0cc1003a82b5c1972035507aa83b2c0c3900978258812e400f70c230618801ce180e005f83d282fe20093007b00f581e7c1126089505138331c11d6002d00008011400aa008100f6807c402820a33007a8242c12b20041065b8076414a60ce104fb827d4055e09a5002481afc2006079503c881ebc11ea00bf02738017c020a0113003983304164e0315003a8018c175e004b065c82b0c1eaa095d026f814040a060a05009082a9c149609a7078a813c409f20a3501db82834078603cf01e881fac00fe018f0734801b403fe0c9e803ac224c112a09f703cf83304062a0b27048582564020a0cc7002081afc2006079b03c881ebc11ea03c101a98021c00ea0a4f054e8079c149608a9021b8033c14c20e6101db8349c056202b5015380ba405e6063706558269c1e2a006d003f401d601b6035301e08224c112a09f703cf83304062a0cc7007a8012c062e00d700558349a00e708950449805041466090b04ac8044c020a0cc7002080114196e0ce104fb827d4055e08eb004081afc2006079703ca80054188a079b03ce809040f520c1b060b83044185209ef054b812fc098204bb02598012c18460063060380654013607a500478025c1d760bf90039801d4026a06370303828d4107e0a5f0533809440b7203ff00c78108409e2055700f7c15840a0d013583cb81e54002a0c4504238268c14be08a90533804660b720996802fc1e7c198e00f504858256400820893044a827dc13ea02af052981afc20060793002f8330413de0a97025f813040976004b00318021c01360399004783aec0c6e02c304d181f8407f600c1807e828d200bf079f0663803d41216095900208224c112a09f704fa80abc14a606bf08018030413de0a970351812ec00960e61002f835a4010e0399011f403061126089504fb81e7c062a0b270663803d4121609590020827d4055e0a530475802040d7e100303cb81e4c12760937069080304175e03c1004380d4c1a660399069380be40d26069702dc81694121e0a1d05bd839ec149e04f5008c403060d7e0cc7065c8069c02420aa7051f402fe00f601eb03cf8224c112a0a270663823ac005a0001002280154010201ed00f880504146600f504858256400820cb700ec8294c19c209f704fa80abc134a06bf08018046c09a20135003182ebc00960cb901aa8069c067a033f07aa827bc09be095f028183e2c017e00b70525833040fde04f900608033c14190135803d8224c112a0a270268823ac005a0001002280154010201eb03cf807b403e2014105198046c198e00f5065b8076414a60ce104fb82694009206bf03cb81e4c06a6008700d3804d40842040b056d816940a760555017c81a1c1a4e034b066080c7c13950135844982254144e0cc700f581e7c11d6002d00008011400aa008100f6807c402820a33008d826940d7e008700d381cf42006090b04ac80104073200bd003d813440e0e04a702548126401ea06ff065b8076414a60ce1037e827d4055e06eb037c81b940eaa0135039d801240ec2070903cb81e4c08260407036e83f3401620339017c81d3c03de0adb010681d740485) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d1009982c8c013f00d1019983302005b0893044a8289c0942000105368331c009600eb05418037400ea009f04148242c12b20041053a8018c010e039903658069c017a009b01a9823ac126e09350114800b401b20131009783304026a0347006980be405ea02e90179802bc146e009300b3805940b0e05890524817fc1415016580e7806940f36) (ReplayFast.packedGroup 1 0x57c0c74063e0cc10529812fc143e0ebb071b8175c0d55002d844982254144e0cc7000082a0c14da004b006e803ac005a))))
def a18 : List (Nat × Nat) := [(0,0xf10518264100040), (22,0x3f41e20bd05d02d81500a304e02640f204001e00d405e016), (36,0xfd06c035c1a00be058028c0c0040), (42,0x59505d028c13803a), (47,0xbf45bf), (57,0xc445bf), (58,0x13605b00ec07003701a80bc04c016), (61,0x1930b2a0ff06082fc07401e), (73,0x9483f41e80f1076035417c0bd05d02a014609c04c81f80f207603901a00c805602000e805e01e), (75,0x1930b2a0c105f82bc07401e), (78,0x8b028c13205600f006002e006), (79,0x9b03f816c08604202040f203e01c00dc04c016), (87,0x4b82000fd078830417e0a304e024811408604201f80f207701f00dc060029), (95,0x32616fc17403a), (96,0xd706a833c1920990430210098048), (110,0x13707e83c41a00c1054028c0f203c01b80d4052026), (140,0x7e83541780a004e826411801c), (208,0x2520f1058028c1080440120050010005), (245,0xe406a033019009e04d025810807402200f007002400a), (247,0xd806b834c1a00c9062025c110048), (255,0x37716541840ba051827808401e), (262,0xbe058028c13e02e), (289,0x3771b141b401d), (296,0x9481840a0030016807401c008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x793027182a2409ca04a9025c82dec011e0a4907d78295419a2079f02c9815e40b1e05eb018a8294c13ea097f00ae840441bf6007e8047c224c112a0a27000081b2c11d6090b02718128409560cc70035825640082100304f7833041506079d01f28137c07ce0d3b01898023c19720f1d0738833540c660a35051b8269c073201470101828e2011f0893044a8289c000206cb04758242c09c604a103ce827bc198203e5069d80c4c13560a8301f3829ac07c204df0544812a4149e04e5025c808e40f2e079305bd82c9c09560e2505368331c00d600e104ac8010420060a9d05258033c14ea079503c882ebc07820087005e805ec0732019b07c5800c416d60173062381edc02a2014b00a983ddc14ae00b90516818fc006f08870135400c61126089503ce834ec1982004500f1828dc0c7605a5033a81a64164a067d01da400861126089505138000415060a6d0365829d412160cc7047581e740f2e079503c981e441052004b0010834ec1f5e048d04d5802a4151e0b230544804cc198203e101f38330c14d6095900358393c095604a904fa8010401c2084300318036c010e009b012480e6403360633021d832e40996008f06db80254102608dd03f8801a400aa0c4700168024c146e063b033a82c9419de00d70050802ac006e01d7020f800c4080e030b052b831ac10c603088055c224c112a0a27000082a0c0f3a0021069d812341f5e0b23066080f8419860a6d0663801ac01c2004b053a820a4121609ab04ac8010400c60087012480f040d960a8f0099808d4015203e70535827d41086019b021d812ac07320633065c823ac151204a9004d8025400d2005500168024c146e063b033a82c94076a00db0677824ec126e065b03ca81e4c0f22079706db8311c011e07f10265823941c16017b013482d3c1c9e0e210764805cc038a0b0b01878052c1096034101314024e112a089304fa8210c105201e3023b400b6112a089304fa820a40b32058b023b828da00430893044a8289c198e0829000082a0c14da0a75048581e5c0f2600eb006e8330c12b2006b001082c8c1d6e0cc1052483ebc062a0d2f02c7827d420220a7d01a9801fa004308950449803741986006b00168289c198e090b04ac8010400020a6d00758012c10520a83053a823ac0912006301a980084198203e301f28292401260cb9080883c6c1ce209f506988163c13a605008049c2254112603e50524829b4062a048d065f8331c01d60a830365823ac00fe008107fb83c9c146e003702da807a4133609f5065b8283a00ff089504498164c0b0e0f0701a3400861126089505138000414da0cc700758012c14ea0829006e8330c00d6090b04ac801040912006301a981234150606cb0475802ac00420a49009a8034c14a6031d001ac0d1c05ea0a3702c3802020043089504498037419860a270000829b4198e00eb0025829d41052006b048582564008204890031802ac0136048d001682a0c0d960937049a80fc40042031d00658294c1d760035031a815f40bfd00218000807ec07e2089504498037419860a2705368331c01d6004b053a820a400d6090b04ac80104091200630055802f401360087006d80d4c0902048d0016832fc150606cb0475824dc126a0347004980bd400fe0021051b80e640c6e0633075d817fc0186089902c4802e4016b04070210402ae0136008700358224c112a0a270663820a400020a83053681b2c121608eb01aa8069c1d7604ab00998139a0127000100fd80fc407ca0893044a8289c14da0cc700758012c14ea0829006e8330c00d6090b04ac8010409120063004d8021c01b60353024682a0c0d9608eb01a380be405ea02e90179828dc00fe0399031b83aec025e0133027381264095201290049401fe095600ab0273804cc01ad0035800080fc407ca0893044a8289c14da0cc700758012c14ea082900358242c12b2004102448018c017a009b024081234197e0a830365823ac0f2e0795000a831140f36079d012081ea418360c170608830a4126e0935019d80cd4063e00c90065802d4016e0ebb001a8041406ea0637031a812cc097e0f150303817fc18460a35044c82a5c180e083f021081e9414be040105fc8299a00d70893044a8289c14660481054a400b61126089505138242c01ba0cc304ac8000414da0cc700758012c10520a830365829d411d6079703ca80054188a07a103cd81e74048207a9060d8305c18220c29049d824e4126e0935001680104095601050501802a409ce048900998018c032a00db00438026c01a2033b019980c740636031106608294c187e04b3025f812ec15d60c23060381e9417f2013501f882cf40c6e063504d383c540c0e05ff003f828d41132057d054b801ac107e0c3b052f8208c14ce0257061782324031e099f03d182ffc180a0b6706138303c182a0c19060f830d40302014900ab833b414950135844a8224c026a0a48806ec224c112a0a27000082a0c14da06cb053a8331c07d603dd01f68330414920faf05918122401a600dd006c80c7414a6013582bc82a1201bb089504498292411d60cb9080883c6c1b8a09f500d78163c0a0605c705394036601d60dfd00ac4034e112a08930524823ac008a0a8501c783c9c1c1e0a5302e8829cc03c201df00ea829fc015f09f5065b828dc137e04208016c224c112a0a270000829b4198e00eb0025820a414ea090b0479823c412b2004100168122413220af1059180194198200db004fc0c5419dd002d844982254144e000105368331c01d6004b054181b2c121608eb03cb81e4c01ba002d04638233c093204e700998287c013d002d844982254144e0cc704148242c12b200410000829b401d6004b053a8018c010e0399054181b2c034e009b006e823ac0f2e0793049b824d4005a04a900548139c026600d1019980c7419820a53075d818dc0c7203f102ff839dc1491002d844982254144e000105368331c01d6004b053a820a41216095900208018c01360a83006e81b2c11d6079703c9800b409ce0133006880ccc015d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90b054e8293c00020a83053681b2c14ea0cc7047581e5c0f260959003580384011e048d024481e7c062a03e505248024c13ea0cb706988163c1b320d5d07564024e112a089303cf80f941492101105d780d4c00fe008107fb807a4146d008f844982254144e000105368331c00d600e104f78330412160a9d05258293c150606cb053a823ac0f2e) (ReplayFast.packedGroup 0 0x23e112608950513827bc1982))))
def a19 : List (Nat × Nat) := [(16,0x1e20b6051826408002f), (22,0xb2812907c83641900ae05182640dc06802800f805e029), (24,0x17e08003f81fa0ec06d82e014609903e01e00dc06102f016409203e), (26,0x17807e83e01e20e1051828013208604201e40ec0680300160070035), (27,0xb683d00f807803a81900a8033), (53,0x1fa0f10518264080034), (63,0x5e01f00e106c828c13207903b01a0070035), (71,0x1fa0f1051826408002e), (79,0x13605b01fc0f203801b80bc052016), (87,0x6e83601a00c6050026412c0860420150090018), (90,0x6c035414009904b0220030015), (108,0x3e015007d03c81d80d005801b80bc052008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9b035e8211c105a08eb03cb81e4c11e608f1048382644112e0f3d03c381da4130e04e3027283a4c0cd6066d04fa81064083604a9059380f5c05b607d500f68259c11ba0943076481e241bf20cf705294001e1126089505138331c153608eb0246836b40f32004100008293416460cc101f381af4108e082d03cd81e5c0f2a079303c881ebc000e0a4f047e836341c9e04e305448139413ee04ab025482c9c09720b7b0070808e408aa006304fa83cfc1dc6001101eb80b3c05a202d504c3801941b2e00510029828d4188e05a703ed8350c0106029b056380a5c051e000901918031c143600b9005b8003c0c7e03088004c205c11260895066081e540f2207af047a80ef4076e067d041a83d040d32006d031f8327c001200b08031c2a6c198e0893044a827dc01c20a4f047e833040d7a048d0526823ac1272093702ca822641e7a0011058f80a1c19aa067104b3829e415ee0dc302b3833f40a0608b104bb40046112608950526820b417020ee28003c224c112a0a27066382a6c11d6048d06d681e6400820001052682c8c198203e7035e8211c105a079703c980aa4002209f5065b816541e7a006306c68001c018605f9016380b3c01260d8105878338408120a5301108074c146e063b033a8368c08b2009b027480254102e0ada8061c225411260cd50338828dc0caa00bd80e98294a00c708950449827d40b2a0cb70660829340552004101f38211c105a09f700708012c01560b1f033882c9414f2006306e18292a0157082d016380286059e0ad68031c012c044a0d5904f680f0416a207d100314001e112a08930008827d40b2a0cb705138123416460cc100008293405520cc7054d823ac1b5a0799002080f9c0d7a002d058f833540ce2066f051b82c940caa063f031e8294c044200ab0413803cc000e00a10082804b4016203c701db402ae112a089304fa81654196e0a27035e8123411d60b0f020c81164176e09668050c224c112a0a27066380004149a082d04238123416460cc101f380aa414a60221004d818f4146e09f5065b800b404fa0277058f8165411d60dad03cc81af40f2e0793047b823cc014203b706bf804e419d604e9023282304116a0499025481a2c197e040902818140411a209670539813dc13a609b3057e81dd4172100a184498225414a6022104fa8293407ce084703cd81e540f2207af01e880f4c07aa03d7013382d8c0036020700fe83bf4051e050305a1829cc09ee0b64804dc224c112a0cc1012081ea405160f4b009b81fa4104604550026c31c4076d002d844982254144e048d047581af41b1a0f3d02ca82c8c19820001052680aa4198e0a9b06d681e64008203e70423820b4058e02cf06c082c3c19c20cbf02048294c04420093001680254026e004c8016c224c112a0a27024682c8c198208eb06d681e6415360cc7000082934108e03e7041680b1c059e0d8106708294c044202e5017080f5c0d7a079703c98205c005a0adb03ff813a404ce0b270425836e2012b079703ca80054188a07a1061781e8c17fe0c05016880b3c0f320041012081ea40f3a079b06cf80084180e07a505fc830c414ca0a67022a8044c0fbe0c79001f83782012702d101698041400d20d8b0047c1fc40105006b8013801360fd208230642400b6112608950513823ac091a0dad03cc82a6c198e0d8106708294c08320b23066081af40f2e0793040b82b6c09d20b27052d810741b72040101ff818fc109e084b00da828da0043024103d481e740f360da08008c224c112a0a27024682c8c19820001052680aa411d60dad03cc80f9c0d7a08470663820b40f36079503c881ebc0faa0f3f016380b94059e02d3016d801ac13ee0fa706c68294c044201d700088162c0b2a0591051b837ac02e6025f05cd8054410460825070f807f416910011844982254144e048d047581af4198e07d50000829341e7e0b23066080aa4105a02c70167801ac13ee0d8d016d80b4c07ae0dad03cc8004402e6008f00168233c119208cd0460808e409ca0b270010400461f4e0893044a827dc059e0cc703ea82a6c0d7a048d047581e6c0f3a024103d48306c182e0c1106148302c0f4e0c0105fd822641e7a0de106c080134161e0419065f810240022028b061882fe40f4a0c0706dd808e41866081504058367a00230893044a8294c13ee02e3016980f5c0faa0cc103cb81e540f260791047b823cc188e07db0008833c402da002100e5804e4164a04628016c224c112a0a270246823ac0d7a0cc703ea80004149a0f3f0591833040552082d016380b3c00d609f706c6800b4011f0893044a8289c11d6048d06d681e64153606bd00008331c0f2e0793049b824d4010e08b90483836040c02041b03388102408b20adb02744021e11260895051381e5c0f2604e30272812dc15b5006b844982254144e0a9b02468331c00020a4d0416823ac01c20031079882d3c144900318070825ea005b08cf04668232404720893044a80004149a0a27079f8331c0faa048d0591833040552082d016380b6c02ea0b0b00b980b4c07ae06bd0475824e4126e061f0010804c402720fa706758294c115e015d06f280a9200430893044a833040f2e079503c981e44076e0db705928311c0cea015107da400061126089505138331c11d6079d03cb81e540f26079104858000414ea06cb053682a0c011e082900258008408e20bbd067183634151204e50660804cc096e045d00498330c12b2006b0255812a409420adb0020803840472009501f280f9c046a0d3b04d580c4c14d60063042180f04010e009b00bd809240732003106db818cc188e0cb906f6800b414ae063f033a4025611260895051381e5c11d6000103658242c011e00210671811c409ca04b703c98024c19860adb05de8330415120a83053a829241f5e0a55066881e7c0b26057902c7817ac1c3a0a5304fa837cc12fe101101524024e1126089505138023c00420bbd0660800040f3a00928047c000411260895051381e7413de0cc100478330c012703dd01f083ebc1a75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb23066080f9c1b5a079900208001c01ea028300048003c117208fd0527836f419f209f707d380b3c14a60bb300ec800b413e9000f844982254144e0cc7054d823ac091a0dad03cc8010416460cc1035e8000409c60a89027280044095204550550829bc047209f5046e82c3a00130893044a8289c198e000105268001c0506048d05918330407ce) (ReplayFast.packedGroup 1 0x3e045a0aa70525814dc0faa01ed027a8002609f601748003c224c112a000105268211c144e0cc70475812341536))))
def a20 : List (Nat × Nat) := [(0,0x78828c132040), (3,0x1fa0f905182640c2040), (4,0x2900d7067832018e06802c0140092008), (7,0x2900ee074035c1a00a304c823810c08403f81e40d006102f814009c029), (8,0x7802c01500a304001fc0d005001c00a4048008), (16,0x62105182740b403a), (24,0x12803400dc06a03001780b4052008), (38,0xfe04001fc0ec06e02f014007c0300100038018008), (53,0x5c41f20b805182780c205e01b00bc03e016), (67,0x10007e83681700b7058028c140040), (71,0x9602b007803001680a804800f), (73,0x5c415c0ac03f81b807603501800bc05a024), (77,0xfe060828c10007603701840bc05001800bc05201f), (80,0x17105401a006e03501800b4052026), (85,0x7802a010007103701a00a003701a80b4052026), (94,0x1ac08604201840b2055)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48d03cf80f8c19820add050f402e6001e0893044a80004149a0a27066381e74051a0287069d827d41e7a00b88065c224c112a00010526803240532000f05138001c01460a4903608331c105a08eb03ce81e5c0f2600cb0793817a414220a37006e8330407c603df05a9834ec05ba0e1306df802e201bb08950449829240b4205b503cb81e4c11ee08f506ea8376c0ba20a1f006dc38dc13c500cb80648003c112a089300038292400020a4d05138331c0b260aef02c88161c0b1e079f051b827d407c60b6d0660805ec1fea0b228064c003c11260895051380004149a00070051829240d820cc7047581e74126a0a3502d78246c1aba0b3906e8817ac0b26057905778163c1d4a079f0529827d41ba6028301f181e6419820b2302e681204091e04890525828cc02ba0b1705d74003e11260895051380004149a00070051829240d820cc70416823ac0f3a09350007802e40faa028700658036c0192059302bc816440b0e0a5303cf828dc1d4a0fef01af80dac16da017501628263c146a015d014d816bc149605eb055881734116a0ee306604036e1126089505138331c00020a4d0007802e4050e07d5000382924105a08b1045b82304122a0f03048d83d9c14960a35014c83ef4059e02d107f98035e112a089300038292400020a4d05138331c142e0a010509828cc01a704ab06a14032601960893044a8289c198e000105268003c0172028700038028c149206c1047581e5c0f260f27050883574142a05a1051b828d4028e00c9066381f54112a0893024681204091e079f051980bd403d203430068c0d7c16d900cb844982254144e0cc7000082934001e00b9014381f54000e00a30524823ac126e0935044c8247c0b1e0d3106ae828dc146a09d300a38032c091a0481024781e7c0c060a33017a807a40a16034305858033e06be01788065c22541126000705248289c11d6091f0698828dc001e00b902c783574146a0147036083c9c0b420a15066380004149a0287005181e5c0f2600c98591838441b220cc104818293c0f320cf90061c0b741af100b9844982254144e000105268001c01460a4903608331c11d6079d03cb81e4c126e093504fa832dc123e058f00d7834c41e4e0d5d02d08274c0a020507058f8180c091a0b230660836d4161e0cbf046f8158c1bfe04108051c225411260a49040282104108a0a3504fa8018e0b1e0d5c8007c225411260007052480004149a0a2703cb81e4c120e0489000782014108a0feb06974003e1126089505138331c0912000705248241c142e0a33050981e6400820a01025582c8c198208f304788264415e206c1000082934105a079d049b824d41dc602d106cb828d40b5e091b06e883c9c0c0a04ff06c34001e1126089505138331c00020a4d0416823ac12760937049a823cc11e20847000381e7c07e2028300078241c09120991044b82c8c19d60605066082c9c130e0ee3009d80f5c06d60063002880edc1286004500f880794044a022d052981064146e0a4b04d6833b409ea065d0030c15140add000f844982254144e0cc7000082934000e079f014180fc4108e08eb000783304164606b102408123c146600610527802e411fa04bb022a80834010608cf0464808e200c30893044a80004149a000703cf80fc4144e0cc701418003c19820b230238827dc091e08470240828cc01460ac9052980184063603110061815f4126e093503018226401920b33052581ac4105a08eb03cb81e540f260791047a823c4009602ab0163802ac059e0a2506858273c120604a704b98311c09ce089d0259812fc047100c9844982254149a079f01f880a0c108e00a305648294c105a07d500f6802e416ae0a7b051b80b3c058e02c504c782b94161100c3844982254149a079f01f880a0c108e00a30564820b40f3607af04fa81f5403da034305ab80bcc01720a7b00bd80b3c02ea0ec900b980b1c058a0b5504c782c2c055602990657832b402d607ad00ad402e6112608950526820b411ea08f30527823f41ce60f33045480b1c1aea0f668030c224c112a000105268001c0f3e03f105138331c0506000f066082c8c08e209f702478211c09020a33005182b2414a60edd0030827d201470893044a82934105a035301b580b1c131e0ad700258293c11fa0f328030c22641126089505138003c19820b230238827dc126e00070000824d4198e0a4d03cf80a0c0c0603f10423820b40afa0b33052580184098204bb06668293a00c30893044a822640afa0937000380004126a0a270663829340f3e0283030182ccc149603f10423820b400c202c7004ec0ab405560f648030c22640afa0937000380004126a0893044a8289c198e0a4d03cf80a0c0c060b33000783304164604810519811c413ee048f035880fc4105a08eb012081ea40f36079703ca81e4c0f2207af01b580b5c059e0ac906a380d1406960d0b04e7828dc03e20c47064682814051609e1004e82e140106004b06728018201070893044a8289c0f2e07930527823f409ce020d056d4003e126e00070000824d41126089505138331c149a079f01418180c07e208470416823ac048207a903cd81e5c0f2a079303c881ebc11ea08f3000783b8c07ae036b016b80b3c0106047102408123c13ee0a3305648342c139e0d27018a80bd414a60c470646839041dba0a37077080a2c03e209f5065b82814013a0b3304f0833bc14960a4f0112802541ce606b105c2812ec11460d5e804ac224c112a0a4d052580a9c12720937067e80edc164e0f648041c22540002089305268211c144e0cc7000381e7c050603f1041683b8c06d603d7047582c8c02760ceb05938018c13ea0cb700288011403b20a53059982e641495005183cf8225411260123002880d1200c7079f044a8224c03da0edd00918014601ea0a330250800b60c8a0ab88007c24dc00020935044982254144e0cc7052681e7c0506060301f88211c127208c10457823f4149e0dbd0154833e413ee03d7016d811c41646013b030f8028c128603b7052980894001d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89505138331c000e0a4900658247c13ea07d5048a8292c116e08c107b38032400020a4d04ca802e4001e00a30416824dc126a08f3047881e7c0c0a03e304c883304164604810247828cc175e02cf016580aac1e6500cb805c8003c1126089505138001c149206c100008293411d6079703c9823d411e200cb05128240c094e097305098139c113a) (ReplayFast.packedGroup 1 0x3e014600c9005c8032c116e08c10781826541ece000f024682c8c01ae0db306604003e1126))))
def a21 : List (Nat × Nat) := [(3,0xfd05182640c2040), (7,0x7e83c01c20c1051826410c0840388180080030), (22,0x3f41780b805a828c0ea034), (40,0x5e01fa0f806082e014608003b01a00b0029), (48,0xf606f03601ae0d5063031412a056), (49,0x7e83841a00cd0648304132060), (65,0x8003f41b40be051828008002e), (74,0x5f81fc0f0067030414608003f81d80bc02e), (78,0xbe05181c40de04f), (97,0xb883300e205c028013408802d), (103,0xbc81a00b00500248118088008), (104,0xbc83200d005802a8134092008), (105,0x4b01fa0c105e82b00e206c01a80b405200c), (109,0x3fc1fa0be05e02ec1640aa04f027012408a), (110,0x7f83f41be0dd0680304146060)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x390153801b4164e04b504fb8016c146e058b04d780104022a0ddf005182924044a0db101dc83aa4164a0327019480dbc06e60a53005c8134c0162006501bf80bf41d320cab03fd835ea00cb00e1016a80b3c016e0065006382c6a016308f7047881904080604528032c038405aa02cf0058802dc080e00c7020c81f4400c900b98663826bc01c2058b016a80b3c091a08eb0548825f4016200b702038031c163600650550810620147089504498001c1986000105268289c091a0b2306608331c105a0b0705a980e9c07ae02e50007800e400b60a3704d7804540b160a4f0036812d413ee04b1059380a9c05b602d101ef823ac0f2e079303638389c19fe0e1102f7808941b6203b9075482c940652037101b780dcc0cea0a5300d182bec0b820bcd01c482dec146a03a50129812941cd60f5b06a14016e1126089505278289c0002048d0591801b4096a09f70258812e419820b27052680a9c000e0cc301ef82c1c11d6079703c98016c0b2206c7071383844023e02250102836c407120ea9059282bec0ce9006d844982254149e0cc10526824e4126e08f50479811041eca08a7067e4016e1126089506608330c0f36079503c881ebc1492006d0112808141bd20d130130836c407720389041182094064e036f01b980bec16850039844982254149e000f000082934144e048d059183304198e082d00038330c160e0b5301eb80e9c07be08eb03cb81e4c14960fdd04538257c164e04b5025c812c413ee005b02c881b1c1c4e0e11008f837a401460a3304d78127c166e0a3706b08205c040a05ef01c480e2c0b3e0afb017780dbc06e60a3504e9819d40fc20039053c827d4196e0cec8051c224c112a0a4d041682d4c05a202cf00208038401460d4303c1810c4175e07d704614028e0fc607f904618225c0021005b844982254149e0a4b04538257c096a09f70258812e4059e02e506618330407be048d0663823ac00da005b03f181fe40ff608c3065b8225c00fa0085807082eba00fb0895044982924135e0f8306e3828da00db08950449829240f2e0795000a831140f36079d012081ea418360c170608830a411ee08f1008a8047c0212011d0519826bc08a20c23051b80ff4180e020503d282fe414ca0a6700df8098200b70895044982924149e0a4b04538257c096a09f7066082c9c1fba02d1016780f5c074e0cc301ef82c1c198e08eb06f48016c1b72038b05298081404160a37051a826bc00fa00fd04fa4016e1126089505278292c114e095f025a827dc096204b9016880b3c198603df05838331c105a08eb012081ea40f3a079b01b880dbc06e60d9f060381e9417f2006d04fa832dc1e7a0f490042801041a8600e1044e8016c00aa04548042c225411260a49017280e9c091a0cc3047581e5c0f2a00150622828cc135e0a37010280e2415f60d1f055c8234c080a04d30533827fc04c20f410532401b60f3a079b012081ea41b3e0c0703d282fe4112a089305248293c149608a704af812d413ee04b9016880b3c05ca03a702468330c160e0cc70475800e4146a007d04d7828dc040a0389057d801b200fb004106a18038411420bb3044b8230a00db08950449829240f2e0795000a8311403c602ff012e828cc15720053824f8299a00730cc703ea8224c112a0a4b016d80b4405ba03a7066182c1c105a079b03c881ebc11ea020b05e682bec0412003906bc8064c0a1e018500c580c3400da0085003e8010410ca078b057380c1a007307d5016880b3c0f36079103d7823d4112a089300a48051c146e09af002080384010a005300324003e11260895000082934144e048d059183304198e082d00038330c160e0b53016d80b44059e02e5016e80e9c07be079b03c881ebc11ea000f0524800e4149609130488827d4146a07d503f08082c1af20ae705cd80524146e0a5304d783e9c0082011506ef803840062008501c58019410fe08350029c01b400a60caa801cc225411260a4904588293419820cc704168330c160e0b53017280b7c05ba03d701ef812340f36079503c881ebc054e02250064825dc133a00a30065802e41b6203b9001c827d4070e0115008e824641226026104d7828d41ac60823051b835e410e200d780aa82d12019703d70449822541982079703ca80054188a07a1012081ea40f3a079b047b823cc026201390096804dc13ee0465023181024164a0c2f01df81e8c06e20bff06cf83014180e002103d282fe414ce0c31022a831e201470895044982924117602cf017281f841eae0a3500518246413e900c984498225419820a4d049c824dc0a520cfc801cc224c112a0cc106618293407be0a4901128331c105a0b0705a980f5c054e03b901b980dc4091a0db1075480b9405be02dd01d381e540f2200b904fa824640b2a0913051a8358c04160bcd0132809841af201ad001c806f4104608250652807e2017307ed04498225419820a490112822ec149a0cc7041682c1c16a602cf017280f7c0f36079503c881ebc0faa0c7904118209401460e050554824641e5900a3866381f54112a08930022808f41f06003104fb4003e117608b704588224c112a000105268289c091a0b2306608331c105a0007066182c1c16a603df0475824e4126e093502c881b1c1c4e091507818247c12360bd505478047c14960cfd04fa828d40c1e0bf3059380a9c12ee099d062581f5418f20c4905ee82f8418b60be305f282fa417da000f0112817940bc6020b012d8314418ad000f84498225419820915052580a9c074e03d7066180f7c1bd2091b051a8247c13ea0591016880b4c059e02df016e820b401720db1005183aa412e2000e805cc1f54112a0893051a8164404620233052982ddc1f4e0d1b00188051c1e9900a3844a8224c123e09f5048a8292c1982079b03ca81e440f5e0db101dc8358c1dfa036f04388057c14a60d5707d381dfc1d9d000f844982254198202a701eb80e9c198603df0337819c415f60b25068c80edc046605ec8003c224c112a0a27066380004149a082d00038003c1491) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8eb03cd81e74048207a9060d8305c18220c2903eb81fcc08aa0aa10537829440132028b04fa801a40b2a0097020c813ac11a60495002a4010600960893044a82934105a00310055829bc1e7a09f4801cc003c11260895000082934144e048d059183304198e082d00038330c160e0b53016880b9407ae03a701ef823ac0f36079103d7823d4149e) (ReplayFast.packedGroup 1 0x12e000e0cc3024682c8c198203df041682c1c16a602cf001c80aa400820a3300988012c05a6))))
def a22 : List (Nat × Nat) := [(3,0x7e828c132040), (7,0xf906882c0146099034014008002d), (28,0xf9058028c132068028010005c02d), (32,0x4a01f20f006082c014608003701a00a003701a80bc05a029), (37,0x7c83c01820b0051826410c08403881a00a004001b80b4052009), (41,0x2df164c1820bd05a82780c2021), (50,0xb883601aa0b805a028013207703a01a007803701a80c0052024), (54,0x1fc0f005f02c014602e), (62,0x5801f20e0051826410007d0280124068020), (66,0x9402a00d003701a80b4052008), (100,0x1fc0f0077834414604f), (101,0x2e20fe07c82e014609904001f40dc06102f014007e03001780a401c00c), (107,0x7f03e81ec0cc055026811408402200f007002400a)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x2dc2fe400e20e55063c8208c14ce0b430205805a414a5004b844a8224c144e0cc700008012c1499
def a23 : List (Nat × Nat) := [(37,0x1f20b005182640d005002000dc05a009), (45,0xbcc5930b8827013209704302100e406a03201840b805a028011c08403c01d00c005a02b01280880280120070028010007)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2067 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2067 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2067 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2067 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2067 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2067 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2067 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2067 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2067 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2067 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2067 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2067 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2067 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2067 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2067 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2067 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2067 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2067 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2067 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2067 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2067 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2067 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2067 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2067 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2067 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2067 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2067 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2067 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2067 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2067 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2067 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2067 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2067 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2067 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2067 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2067 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2067 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2067 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2067 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2067 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2067 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2067 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2067 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2067 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2067 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2067 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2067 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2067 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2067 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2067 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2067 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2067 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2067 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2067 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2067 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2067 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2067 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2067 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2067 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2067 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2067 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2067 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2067 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2067 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2067 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2067 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2067 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2067 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2067 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2067 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2067 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2067 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2067 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2067 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2067 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2067 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2067 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2067 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2067 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2067 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2067 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2067 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2067 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2067 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2067 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2067 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2067 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2067 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2067 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2067 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2067 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2067 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2067 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2067 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2067 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2067 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2067 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2067 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2067 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2067 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2067 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2067 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2067 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2067 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2067 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2067 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2067 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2067 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2067 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2067 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2067 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2067 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2067 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2067 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2067 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2067 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2067 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2067 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2067 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2067 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2067 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2067 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2067 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2067 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2067 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2067 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2067 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2067 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2067 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2067 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2067 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2067 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2067 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2067 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2067 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2067 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2067 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2067 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2067 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2067 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2067 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2067 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2067 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2067 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2067 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2067 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2067 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2067 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2067 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2067 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2067 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2067 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2067 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2067 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2067 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2067 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2067 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2067 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2067 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2067 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2067 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2067 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2067 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2067 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2067 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2067 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2067 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2067 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2067 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<2067 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<2067 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<2067 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<2067 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<2067 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<2067 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<2067 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<2067 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 64, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<2067 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg178 : ∀ i : Fin 64, outRef (11392+i.val)%2≠0 → outRef (11392+i.val)/2<2067 ∧ newAt (outRef (11392+i.val)/2)=(11392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg179 : ∀ i : Fin 64, outRef (11456+i.val)%2≠0 → outRef (11456+i.val)/2<2067 ∧ newAt (outRef (11456+i.val)/2)=(11456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg180 : ∀ i : Fin 64, outRef (11520+i.val)%2≠0 → outRef (11520+i.val)/2<2067 ∧ newAt (outRef (11520+i.val)/2)=(11520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg181 : ∀ i : Fin 64, outRef (11584+i.val)%2≠0 → outRef (11584+i.val)/2<2067 ∧ newAt (outRef (11584+i.val)/2)=(11584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg182 : ∀ i : Fin 64, outRef (11648+i.val)%2≠0 → outRef (11648+i.val)/2<2067 ∧ newAt (outRef (11648+i.val)/2)=(11648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg183 : ∀ i : Fin 64, outRef (11712+i.val)%2≠0 → outRef (11712+i.val)/2<2067 ∧ newAt (outRef (11712+i.val)/2)=(11712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg184 : ∀ i : Fin 64, outRef (11776+i.val)%2≠0 → outRef (11776+i.val)/2<2067 ∧ newAt (outRef (11776+i.val)/2)=(11776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg185 : ∀ i : Fin 64, outRef (11840+i.val)%2≠0 → outRef (11840+i.val)/2<2067 ∧ newAt (outRef (11840+i.val)/2)=(11840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg186 : ∀ i : Fin 64, outRef (11904+i.val)%2≠0 → outRef (11904+i.val)/2<2067 ∧ newAt (outRef (11904+i.val)/2)=(11904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg187 : ∀ i : Fin 64, outRef (11968+i.val)%2≠0 → outRef (11968+i.val)/2<2067 ∧ newAt (outRef (11968+i.val)/2)=(11968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg188 : ∀ i : Fin 64, outRef (12032+i.val)%2≠0 → outRef (12032+i.val)/2<2067 ∧ newAt (outRef (12032+i.val)/2)=(12032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg189 : ∀ i : Fin 64, outRef (12096+i.val)%2≠0 → outRef (12096+i.val)/2<2067 ∧ newAt (outRef (12096+i.val)/2)=(12096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg190 : ∀ i : Fin 64, outRef (12160+i.val)%2≠0 → outRef (12160+i.val)/2<2067 ∧ newAt (outRef (12160+i.val)/2)=(12160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg191 : ∀ i : Fin 35, outRef (12224+i.val)%2≠0 → outRef (12224+i.val)/2<2067 ∧ newAt (outRef (12224+i.val)/2)=(12224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<12259) : outRef i%2≠0 → outRef i/2<2067 ∧ newAt (outRef i/2)=i := by
  by_cases he0_96 : i<6144
  · by_cases he0_48 : i<3072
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
  · by_cases he96_144 : i<9216
    · by_cases he96_120 : i<7680
      · by_cases he96_108 : i<6912
        · by_cases he96_102 : i<6528
          · by_cases he96_99 : i<6336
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
          · by_cases he102_105 : i<6720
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
            · by_cases he105_106 : i<6784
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
        · by_cases he108_114 : i<7296
          · by_cases he108_111 : i<7104
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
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
          · by_cases he114_117 : i<7488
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
      · by_cases he120_132 : i<8448
        · by_cases he120_126 : i<8064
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
          · by_cases he126_129 : i<8256
            · by_cases he126_127 : i<8128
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
            · by_cases he129_130 : i<8320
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
        · by_cases he132_138 : i<8832
          · by_cases he132_135 : i<8640
            · by_cases he132_133 : i<8512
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
          · by_cases he138_141 : i<9024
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
    · by_cases he144_168 : i<10752
      · by_cases he144_156 : i<9984
        · by_cases he144_150 : i<9600
          · by_cases he144_147 : i<9408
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
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
          · by_cases he150_153 : i<9792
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
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
        · by_cases he156_162 : i<10368
          · by_cases he156_159 : i<10176
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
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
      · by_cases he168_180 : i<11520
        · by_cases he168_174 : i<11136
          · by_cases he168_171 : i<10944
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
            · by_cases he171_172 : i<11008
              · have h := routePg171 ⟨i-10944,by omega⟩
                rw [show 10944+(i-10944)=i by omega] at h
                exact h
              · by_cases he172_173 : i<11072
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
          · by_cases he174_177 : i<11328
            · by_cases he174_175 : i<11200
              · have h := routePg174 ⟨i-11136,by omega⟩
                rw [show 11136+(i-11136)=i by omega] at h
                exact h
              · by_cases he175_176 : i<11264
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h
            · by_cases he177_178 : i<11392
              · have h := routePg177 ⟨i-11328,by omega⟩
                rw [show 11328+(i-11328)=i by omega] at h
                exact h
              · by_cases he178_179 : i<11456
                · have h := routePg178 ⟨i-11392,by omega⟩
                  rw [show 11392+(i-11392)=i by omega] at h
                  exact h
                · have h := routePg179 ⟨i-11456,by omega⟩
                  rw [show 11456+(i-11456)=i by omega] at h
                  exact h
        · by_cases he180_186 : i<11904
          · by_cases he180_183 : i<11712
            · by_cases he180_181 : i<11584
              · have h := routePg180 ⟨i-11520,by omega⟩
                rw [show 11520+(i-11520)=i by omega] at h
                exact h
              · by_cases he181_182 : i<11648
                · have h := routePg181 ⟨i-11584,by omega⟩
                  rw [show 11584+(i-11584)=i by omega] at h
                  exact h
                · have h := routePg182 ⟨i-11648,by omega⟩
                  rw [show 11648+(i-11648)=i by omega] at h
                  exact h
            · by_cases he183_184 : i<11776
              · have h := routePg183 ⟨i-11712,by omega⟩
                rw [show 11712+(i-11712)=i by omega] at h
                exact h
              · by_cases he184_185 : i<11840
                · have h := routePg184 ⟨i-11776,by omega⟩
                  rw [show 11776+(i-11776)=i by omega] at h
                  exact h
                · have h := routePg185 ⟨i-11840,by omega⟩
                  rw [show 11840+(i-11840)=i by omega] at h
                  exact h
          · by_cases he186_189 : i<12096
            · by_cases he186_187 : i<11968
              · have h := routePg186 ⟨i-11904,by omega⟩
                rw [show 11904+(i-11904)=i by omega] at h
                exact h
              · by_cases he187_188 : i<12032
                · have h := routePg187 ⟨i-11968,by omega⟩
                  rw [show 11968+(i-11968)=i by omega] at h
                  exact h
                · have h := routePg188 ⟨i-12032,by omega⟩
                  rw [show 12032+(i-12032)=i by omega] at h
                  exact h
            · by_cases he189_190 : i<12160
              · have h := routePg189 ⟨i-12096,by omega⟩
                rw [show 12096+(i-12096)=i by omega] at h
                exact h
              · by_cases he190_191 : i<12224
                · have h := routePg190 ⟨i-12160,by omega⟩
                  rw [show 12160+(i-12160)=i by omega] at h
                  exact h
                · have h := routePg191 ⟨i-12224,by omega⟩
                  rw [show 12224+(i-12224)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<12259 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<12259 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<12259 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<12259 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<12259 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<12259 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<12259 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<12259 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<12259 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<12259 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<12259 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<12259 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<12259 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<12259 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<12259 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<12259 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<12259 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<12259 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<12259 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<12259 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<12259 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<12259 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<12259 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<12259 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<12259 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<12259 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<12259 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<12259 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<12259 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<12259 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<12259 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<12259 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 19, newAt (2048+i.val)<12259 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2067) : newAt i<12259 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_16 : i<1024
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
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
