import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0xe2415b05a015e05700f304503720dc01120db436c0dac0a803740dc03643ed01b836702403660d803930148395013c36a0794c0b2f54bc12ebc13408501362f500ee09ec27c034c27409cc0cf088804708900432efc05d03b006300f00c9043810604140ba02d40b0021c02b00a001f else (if page < 2 then 0x99c262182c609084420b08286070838603084066e08246051810643190860132d4cab3170c513068bde2f1cbb505e017605d4bdd03e0618039c0e6038c61a186460801cc059016005517505d30b982ef11882e30a6829d10a429809b028409fc28309681f20f38422312cc393050bd8 else 0x3080be31a0847c11e047b11e847912304971a60692123c6971d7c67a19f046a19f446d19e446f19ecc49103442c10c843033003e61ce03db0f683e0183c60d1c94cbf307c38e32f8c8a3178c523074be11a043120c583150c50c081b8c28f0a982a10a906d3191ccbd09b8bfa1b20247)) else (if page < 5 then (if page < 4 then 0x203c9d9242c2cc0b382cd0a4096a229024a24c084c24b41d2074c1d407581d523a88e8239c86f230086903f410023188c32308894224c89221cc87b21d087121c083800707091c2877d1c3477e3398cc4319455a15646e71d4853d14fc53c1b687461cec6b91aec72b338ccc13188c53 else 0x2b58560266ca482654a842664a46151c54b15285492610a3725f852f25b4a6b141c9562544a8713884e6138c4e529a49fe29a04812460a092830916113c457114045211448f810689e527888ce2780a250fa48af28988ae2884a200f043c3276c87f27689d527ec85727cc85527c09de) else (if page < 6 then 0x1cc4a192878a1b2870afd2db87071c007031c087012d4498d2620b19262cb4a2c5c6d02d0495e2568afb2570af91ac068524a8924248c927249892924a0b1f2488af32494b122c446611988665199066318f063518d863918dcb052c08b0117fc5fb17e8adf217c85e2ba085b2b84ae0 else 0x1894611178c56e155c51813ec49811cc3fc0f843a60cc83040a9c28a09a423c08481a204780e9026c05b1fbc7eb2d80b622e24b632e287e81f94b901f487d12d4caaa2d38aab2df87bb2a2ca8d2a28a8e2da8a531de07731dd87751e287871e4078c1d64a4d2948b261d24a3b2c7073e))) else (if page < 10 then (if page < 8 then 0x3614d831078d81347833d35f02d835e424e35c81dc3428d7102b8d0935c001b3420582160057c15dc576000457115c051a10e84010eb02b31618376340cd012e2c7a12e1c77b2b18a6112749d40d7c7f21fa87d71f247ae1d8c7531d1c73d1cb070f1bc06e81b6c6ce1af069b1a00650 else (if page < 9 then 0x1d083a517843a30a2423b08e0239044010f0a5c10d09e010c09d4256095008b08a001409400bb01280271fa4daf1f58dae1efcd5536a8da93540da71cfcd4c36907233524da036787081b44d9a1ac4d413658d9519acd94364c63f3648d9134d8d8d1654d323630d8b14d0d303628d89 else 0x3560d561fd08df22381792a14d0207f47f92db09d33640d8f35d0a2d28c0b1028bcb7d28b8b7b2de4aef2dc097525dc9762d2cb0b2d24aeb2514b35173c986233497b09bc27121f4950253887a24c892f22c48a822988a0227889d226889822548912124847210c83320fc3f80fec624)) else (if page < 12 then (if page < 11 then 0x2c883031b78b58201ca6e1e7479b0d5c18a061812a01ec80a004018d10bc4331c80b92200c38d007476e1d789ba19fc9be0e049c828289ca271ca3e26fcd051138157207404c00780a4073c1d10b64d1d028082e12bc31a01d47b51e487c31eac9c9126884a112486523708ec356cd5a else 0x11b016329c412c36608051da0abb092c19c0f104721ed081b20507fa27188151ff8126049c04d1fe081a1e4481706581e13470da125b0d0626887fb1f046ed19dcd1605208182ae46542908b212684d2126807da351cd15269cd3734fcd3d34e8d431ab8d451a746c31b80b343444d0e) else (if page < 13 then 0x5901590c082e40534a6f091013d04f024c04ec6fe049414e04a017104900ea02c816a162016f048811f119814415c8170030c467080492b219c7fd204090a26287f504dc8ba1b142e80b80b6b21888e11e000fc0bd87f31fd83ca03b46fa0f306991bec24007683012a4071f05402fb else 0x36c012b07ac17c0eac1200f149c4080814c19f80ef161c9c3050016208183e2))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x3704dc13704dc13704dc1098cdc137041543704dc13704dc13704dc13704dc10ff04380bb83d919c829916901422340dc1370412e3704dc10b4cdc1053c5873704dc137040d50484289078c2e8370466c160013e10b02fe15fc471111419411d020737049d937041ec202c0000918598 else (if page < 2 then 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc104f0dc11de8dc13704dc13704dc13704dc13704dc13704dc1370413d370414b026cdc13704dc116041382030dc13704dc13704dc13704dc1 else 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc10504dc13704dc13704dc13704dc13704dc1370477c3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc10c64dc13704dc13704dc13704dc13704dc13704dc1)) else (if page < 5 then (if page < 4 then 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1 else 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1) else (if page < 6 then 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1 else 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1))) else (if page < 10 then (if page < 8 then 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1 else (if page < 9 then 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1 else 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1)) else (if page < 12 then (if page < 11 then 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1 else 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1) else (if page < 13 then 0x3704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1 else 0xdc104b4dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc13704dc1))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x25c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5c0ae03700f805e02a013003a580ac03600f006002d0150033680b404a00dda03d0168097680c405a025c405a025006ed01680ac04be80b4056025c405a02b012ca815406a01d00b00560220056b01780ac017d80bc05600bbc05a02b005f602f01680ae500a803400e00600290130023480c4052025c4052025004f203101480971014809c04b880bc052027ce02f013801f380bc052027bc052027003d28194052025c202100e80463e11d8f84463e10b8f841e3c09e02f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f803e01a00b003a3a1118e02700b803c010007403400cfc07601f00ddb01d807c0376c03e01b005db00f8074037d807c03a01bf807403600b8403e01900bd700f805c00f5c03e01900bfc032017003c442171004801400400110070030011100480140060020008803801910048014006002000880380117807c01e007bc03e00f005cd016807401b3403a011006da01d00880366807401a00be804401a00b85022809402a00d003801800bc4052011004c9014802400f4806401200783021808c02600b0038010007,0xe6e0e0a0da60d420cde0c7a0c160be80bba0b8c0b5f0b310b040ad70a730a450a1809eb09be095a092c08ff08d208a50878084a081c07ef07c00792077c07660750073a06d60672060e05f8059405670539050b04dd04b004840457042903fb03cf03b9035502f1028d02600233020501d701aa017c015000ec00bf009100640000) else (if page < 2 then (0x790308164033840b204900cf90308164093840b2057024f10308144023c40a2049008e10288124023c40c2051024f10288134023c40a204d024f1028813c023c40c2051027d10278124023c40a204f024e1028813c093c40a204f026e1028813c09b4409e04d024d3c29b4f0a4d3c25f4f096d3c23f4f088d3c2174f083d3819c06e02f014009e04a00753819c06e02f014009e04600753819c06e02f013c0940460075342234c06601b00b805002681280194409e04d025eb027812c0176c09e04b005cf026812c017ac09e04d025db0278134097c40d2051024d2019006802c014009204600467027811c00f5c09e047003cf024811c00f9c09e049023d7027812408ffc07e02f00fff01f80ec03ffc07e03b017fe03b017807fe80f405a01dfa03d01d8077e80f407602df407602d00ece817407a01f00f007602a00d7b01d80cc037d80cc05601bfc07603300df901c80a4033880b4052011e203101780a7880c405e02d9784b65e12997847e5e111,0xb870b590b2b0afd0acf0aa10a730a450a1709e909bb098d095f0931090308d508a70879084b0835081f080907f307dd07c707b1079b073706d3066f065905f505c70599056b053d050f04e104b3044f042103f303c503970369033b030d02df02b202840256022801fb01970169013c010f00e100b4008600580042002c00160000) else (0xb8847ee2111b803c010007103701b00d0050b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030f10388144063e208103880c7c4102071028f881c40d20518103881a4063e20710378147c4102071037ff037819c09ffc0de06b027f1037813c05ffc0e206f027f1037819c05fc40de067027f103781ac05fc40de06b027db42576c07601f00e006d0350190059c40da04d016fd03881b405bc40da06b016dac29f6a07501e80dc06c03581280550207903881a7c81a4092029e206902480a7c81c40d2029f20710348127881a40ce049f2071034819ece14fb3847ecc0e603b01b80d0067023009ac214fb084eec212fb084b6c211fb08446c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082ba11b8103e81840bb5c06e01f00c005d02d0150039f40c205d00ee102e813403b840ba05b00efd03081740b7840ba05b026d6c29f5a06d01e80bc05c02d81280355908bc081e40c2059ac03600f006002c81580a8018,0xdb80da20d8c0d280cc40c600bfc0b980b340b050ad60aa70a780a490a1a09eb09bd098f09610933090508d708a9087b0865080107d307a50777076106fd06ce06a006720644061605e805ba05a4058e052a051404fe04e804d204bc04a6044203de037a031602b2029c026d020901db01ad017f01510123010d00a9009300640000))) else (if page < 5 then (if page < 4 then (0x1c80b405602a014a0a20427282b41520a5a104f8264123bc0a004f826812c08e00f6f02f814009f04b023803dbc0be04f826812c08e00f6e02f014009d04d0230039b60bb04f826eec13e09b045ec02e014009904b0220031ae0b704c825edc132097043db827c132097b0050024411c08c0440043401400910470230110010d0058024411c08c0440043401600a00488238110010d0058028012208c044004344162091047e8828412208fb1050824411fa209104782274412208f046c8823c11a089ac04e024011a08a04200333015809c046822810800ccd056824411b9a09d0488236b413a091046e6824411a08bad04882341173a091046822ec4152091044e482a4132089c90548244113920990488226a4132091044d48264112087c6053025811c088043801a040f2071030c081f40e20618103e81e40e30207f03c8186040fe079038dfc2c37f0a7dfc25f7e07f02000fe07a037017807d7e07f02000fe076037017807d0207d03a8176040fa075036ff03d816c077fc0f606b01dfd03d816c077fc0fa07b02dff03e81ec0d70207903a81a7f81dc0ce057fe07903b815ff81e40ee067b88586e214fb884bee212d,0xd950d3f0d100ce10c8b0c350bdf0b890b5a0b2b0ad50aa60a770a4809f2099c094608f0089a086b083c080d07de07af0780072a06d406a506760647061805e905ba058b055c052d04fe04cf04a0044a041b03ec03bd038e035f03490333031d02b90255022601f701c9019b016d013f011100e200b4008600580042002c00160000) else (0x7283341920c5fe06002fc1740ae04f00fbfc17e0b704fff82fc16e0afbf05b82bc13ffe0bf05d82defc1760b704fdf82ec16e0afc005e82e81680ac04e00f3f01800bd05d02d015803cfc06002f41740b404e00f3f01800bd05a02b013803cfd05e82ec13bfa0bd05d82b6f41760ad04efd02f81780bb0550268075760b3055826fec17a0bb059fc03001720b40540260071f20b905b8266e416e0a904cff83dc17e0b7be05c02dc1640a604b00dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f705f82dc1677e0b7059829efc1760b7059f803001620ae0560240061e20b10548247c41620ad054f882c415e0a9b105782a41237c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af053023805ddc0be05782a814c08e0175782ac14e08fec05e02c015a0aa04600b3b417a0ad052de82c415a0a5ad055829411b7a0ad0558296fc1760af055f502e81580ab0510228055d60af055822fac1760af055dd82bc15608beb05782b4157760af05682aee01600a90530290110028e805c02c01520a604400a3a41620a9052d882a414a089b905882a414b620a905382979c16e0af053db82bc14e087e705b82a414f6e0a9053821edc15e0a9053f483941520a5,0xef30ec40e6e0e3f0e100de10db20d830d540cfe0ca80c520bfc0bcd0b9e0b6f0b190aea0abb0a650a360a0709d80982092c08d608800851082207f3079d076e073f071006e1068b063505df05890533050404ae047f0450042103f203c3036d033e030f02e002b10282022c01d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0xf807803a41cc0e406401a3c41d20c9054fc83c41d20a9f10748394153e20e907382a7c41d20e7064fc83c41d20e78003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500182020fd0708377f41c20dd04ef0837419a09dfd070837419bc20dd06d8277f41c20dd06df083741b60cdfa06f03701b60ca04d016a020f90708367e41c20d904cf08364192099f90708364193c20d906b8267841b20d7064fb03781b00d706302580ade00e006883301900900287883841a2091f10688324123c20d10648247c41a20cd048f0834419a091f1068833c123c20d10678247c41c20d1067e8833c192091e1068833c193a20cf0668247c41a20cf066f0834419e0cdde068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013bb01b80d0066832818804cdc06803341940c40460133b01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804ceb06d8334197d60cf066832f6c19e0cd065f403601a00c90630310091d00d8068032418c0880247403601a00c90620220091a20cf064831f9c19e0c7043eb833c18e087e706b833c18f9e0c9063821f9c19e0c9063eb833c1920c7,0xf200eca0e9b0e6c0e3d0e0e0ddf0db00d590d030cac0c550bfe0bce0b9f0b700b410b120ae30ab40a5e0a2e09ff09d009a10972094308ed089708680839080a07db07ac077d074e071f06f006c106920663063405de0588053204dc0486043003da0384032e02d802a9027a024b01f5019f0149011a00eb00bc008d005e002f0000) else (0x65812f240938e047bf01fde80f6e40736e037b1018d780beac05752029a7013d080867c03f3a01d9b00dcc80665c02f220118f007c680362c0171200987003c041fc0fc07c03c01800808083f01f00f007003001010107f83c41c30107f83e41c30107f83e41e30107f83f41c30107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81bc0be03f4041fe0fb07bc001fa0fa076037017807cfd07d03d01d80dc05e01f3f41f60ed06eff83ec1d60bbff07d83ac1b7fe0fd07d82effc1fa0fb075c001f20f60740360170078ff07b835c16ffe0f707382dfe41ee0d705bff83e41ee0b7fd07c83d41cb0007883b81d80e806802c2000f107703b01d00d00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384041e20d1038f883a41a20718083c41de071f107783a40e3fc0f007783a81cc0ae0377883bc19e0afff07883bc15ffe0f1077833ff01da0ea072033015806cf1076833415bfa0ed0758337e81dc0ec075832815406a,0xbab0b960b810b6c0b570b420b2d0b180b030aee0ad90ac40aaf0a9a0a850a700a5b0a460a310a1c0a0709f209dd09c809b3095c090508d508a508750845081507be0767073706e0068a065b062c05fd05ce059f0548051904ea04bb048c045d040603af0359030202ab027b024c021c01ed019701680139010a00b4008500560000)))) else (if page < 10 then (if page < 8 then (0xc185f9bf05e58b015802cbc85d1ba05bb111c440a20115ba2d3c3c09e00f5a62c9c3009800c5682aac2009000855429f882eaa15060a045002aa014ac40f4f8a5703021800d4a840bfc0c003f0103f018007c0207c03000f0040f006001c0081c00c00300103000aa040cc0600130081900c002401030017404001d6002b808002ec00560100059800a802000a30013c04000f600214081ea0b305281d4066025fa06c834bc00d90693ea0f4fa81d3e20f0f881c3820c0d982cb66032d282934a024808207fc0fffa07dfb03dfb81dfbc0dfda06deb035f481a79c0cfc2061df02fee81776c0b7b2059d702be881473c09f9a04d,0x7a007880770074c0734070f06eb06d306af06970673065b0637061205fa05d605b105990575055d052e04ff04d004a104720450042103f203c3039403650336030702e5029c027902560240022a021401fe01e801d201bc01a60190017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 9 then (0x1ec0da06bee067013ef033811f4819c04fec0b601bee05700bd7023805ec815c02f7403a00df403a00dba02100ec201d006dd00e806fa01b006c201d00dd9010806790108066100c8026c806402f1604b015806c01800b801ba019ac01a00b8e017003dc0120079f81fc07ef2477f9f01f807cefc76b9e01f0078ed4755139f563a1f543a0f4239689afa11cbe6a07501ab971c644cfcb0e333303980cdc60e06265e2c703e046ef9801c00609681b405adb46c79581ac056d8c6b112aeb034eeae34dc9c0ce02769c344e9a343c980cc02668833ae86339e5e32489072e19264006001032518d4477928c6f920c6b1d02e80758d8c42237c6c623c68621,0x7ed07cc07ab078a076907480727070606e506c406a40683066306420623060305e205c205a20581052a051804f804d704b80494047c04580440041c03f703df03c703a2038a036603410329030502e002c802b0028c02680250022c020701ef01d701b3019b0183015f0147012f010a00f200ce00a9009100790055003000180000) else (0xed6279eae273a204502181097c0b005782a814c08eda05d027013608a9684ac14e03701780ba059028013c01db305d82dfe01a4b803c010007103701b00c202d008d7828812208f0427003640e5e0028f3a197f391976bf15a7ac1960abfb07582afec1d60cbef07582afec1de0ebed07582afec1da0ebef07683afdc1ce0c7eb073ed832c137be0db04dee836c137f60dd06dee836c197be0dd06def835c18fb20d704bef83641afcc0d6067031c10c046dd05e82777413a08dbd0508276e813c09c04d8228035b40ba04f026c11401ad904c822764142099b9050826684132089d904c825e84132097cb055822f2c13608bab04d822f2c11e08bab047822e6c11e08bcb046822eac11a08b9b046822e3c11a08bc7047821e9c11e08797047821e3c1120878b043eb02580afd81ac057ec0d604b,0x9a4098c0974094508fc08c00841081e08080797075b07380722070a06f206da06b80696067406520630060e05ec05ca05a805930571054f052d050b04e904c704a504830461041803f603d403b20369032002fe02dc02ba0298027602540232021001ee01cc01aa0188016601440122010000de00bc009a00780063004200210000))) else (if page < 12 then (if page < 11 then (0x3fc1be0cfd8e07f02f807ff01ba0da06602700b9fe0e106fda0270130084fc07c03d41c80b4f807a8390168074e001cf80023aa802f008803eaa007c02200faa821c10c04400a0030014808002200eaa812e05701b807c030017803801a009e105a028413e084aa800a003554295813c02200fe8470305a0294144084035019805b3203901680a5051021005bd08e3206a0337d41fa0f9e105a0284122084f807302000f206e034019c0c205702780e004d9e0c9053025812208e043801a000f1077034019a0c905802880e13509980fe071037f883b41cc0ad0514d426603f81bc09fde0e406782bc145cb8e060e607201e40e2069012ff83bc1c80cf05169415a0a9ff07883bc1c80a2f1077839019e0a2d2839415be20ef07202bc145f40e006cbb817c0b705802bc13e08701753819c07203701780a80500278134092022007408084a701b80bc050027812403e007ae037011807c030017809802c00e004001e3405a01d007003600ad0058028012208c0438043401600a0048822c110010aa852b09702b80dc05e028013c07c030017808003f888afe2239602b011c06c02200c005c015cc0ae054029c144086fe06002fc1660ae04f00cf801800a104f02400414806401e40d0057028013c0920088003fc1f20f407882e016e0a903c4e4072fc07d83a81b40ba03d7f03e01ee0e606b01dba81cc0e40515d02d01660a201968033c1600a9050024410fdc0be05802bc14c08604200bba01700b005482901117c0a004f826812c08ed604f026012e08ff2627fefe27d,0x11ca11a81176112d110b10dc10a01064104e103810060fd40f540ed40e980e730e340dc10d690d370d140cd80c410bde0b6d0b2f0af30ab50a790a1309d709b40978093c091908dd08ba085707bf07a8074406ba0670061a05c4051d04f80495044c03f603ad033c02cb02b4026b022201f301b7016100fe00b5006c003000180000) else (0x3a11c640de04f017f4238c955025c0ae03700f806002f014803b800b705ada62aa04400e2050014808002200eddc6b1f107202d01620a505102441090007e83c41dc0e406802c01440840384001fe0f6077036c17d0c03e41c20b80500258110018aa804f017803fbc1ce0b805802a4110028e8471903881bc05f0007c839c1b00b805b82a40f1c80cc06282133c1960c906382881099e0a2048823c109e20ed0730334145fe0ee074039c17c0b705802bc1099e0af051023c1095502c209003881840bc04f017808003a0110074b42560b0038012008003701840bc05002780c004001d008803a9c071037017809e04900f801e8813e0910478213901900c50426941e2071e106e836419a0b4042554027807c01f55023c09e02f00f803e01d00d00471108b4447d00e0700070836c1a00a004dcc81c00d97f837c13f5e0a204f823c109f40f807a82f81760b704d01f40f3b1c0fe06102fec7030817c09f88844621fd3625508f033813c06101f008003e01a0077e83841ba0d905a0212000ff07703781960c705f4001dc0e106f034019e0a0047018009db306f833c1800bf05770837c19fc20df04fe20111ef833c13f0007f83b81bc0be05b826c0fdbbc4c369843b00070837819a0c905064b120e9d127e89126e75124ec712bec702d015b6d896e5402a7c03801b20d60640163f01c00dd06d02700b9b40d6b24219ad0211,0x100e0fcf0f420f1f0eac0e940e310db30d690d040cd20c7c0c3d0bd90baa0b610b250ae90a790a3d09a308d608720836080707e4079b076906f606d106b9066f064b062905ed057d054b051904f40467041e03c7034902ff02dd02bb02a30281021d020501ed01a3018b0173015b0143012b010600ee00d7008e0045003000180000)) else (if page < 13 then (0x1d08e3255409702b80fe03e01800bc05200ee847190b804b81e00ae04001c40a003001780a404a00ed8e06102f807ffc1dc0e407083781800b702000fc05e01fd8e55410f047813c05e01f008003a00ec9460d0e002d3fc1c20c005c02dc152099048814409e04000c7f03381800b805b82b815209f048010003000ed283381800b405702a412006102f010003000ee106482e01520a004c8258031a507f83c419c0c005b82a413e090037010006002000c003a000f1070837819a0a004e8182b812006e02800f807603001780b404001d008803b8c83fc1e20ee067830016e0ae04f02400dc04001f00c005a01d00755410f03f81e20ae04f02400fe071037017807c03b01980c005e01d008803b4a0c005a02b815209e04801fc08003e0076c72aa03c415c09e04801c407c03b01800bc05a01f00e804401de209003881bc07803001680a804001100700336388181ec0b805b82b815209e04781b806002f016808003e01d006002fa11c64aa812e05701b807c03001780b401d800b905b82a411e040d284bc18008003f81b80a004f02000f801db1caa821e057027812007f03700f806002f0168094032011007554057027812006e02f00f806002f016809403e019008803b0015206f027810005f6981e20d1060027812206e027810007c0190076002d015207f037813c081e20d1067030012207f03c81b80bc04001f003aaa09684ac0ae037017809e03e01d80c005e01f00c8038017800b405481fc0de040017c580a901880bc023a505f02ec16e0ab054829813e09b04b7c83c416e0b00548298111f40f107202f81760b705802bc15a0a20478213c41c80b405882bc14a0a20426c02dc1520a004c82581230007083781b00d004eec03401980c906302201091e02f00f803e01a00b003b401600a00488238119b1cb4c07d03081740b31d08d836603f017807ed3018404201fc442230d28397e41c20b8050026412c088f803b81c80be05802bc11dfc0e006002040e3a00cc05802b014009c048822010800cd8e5540a701b80a004f026807f201500980448218109d80e106803341920b4058028812208c04262205400a3d81b80d805e02d814009e04d0070033e20e1068033c1620a004701834a02d014c98248077037819e0a204702100e2051ff07883841a00cf05002380c1698038018d906803301600ac050026412208d0086af13983f80c205f00fc001f20f60740360171d08e2e0e5035019aaa09684ac12f037013c07c02000f803a5a12b017c09e01f,0x1c991c0c1b581b261a9c1a1c19ea195318bc182417c11702169e15fa151f142a139f12d1123a115210c5107c0ff10f230e620e190d7f0d290c920bd10b7b0b3d0abf0a6909d2096f091908cf0879082207d9078d0742071006de0688063105f50578051204c9043f041a039e033a03170298023502100193014700fd00be003e0000) else (0xc946222d3090444621e0e003c41800b705a02bc1500a204f014409e040014808003e0110075a6078033818005e02000a40400110075a6010807c023d08e326c72aa053819c06e02f014009e00ec005b824011e04001455408802400a003001680800320110077883241700b00548298132028ff07883b81c80e105f02dc145e00c002000c4023e00ce06002d015209002f010006002000e803ba11c640e206f027cf823a0d284b01fe0ee072038417c0b705a02b014407101f80c005a01d0066002dc15c0900478102000ff07703901bc0be05b828b63955023c09e02f00f804001f00c803aaa04b815c06e01f00ec06002f014803bfc1800b404f814409e040008e22132088c34a029,0x84c072306a3067105e4059b051b04b80455041903820343024f020601a2012200a2003f0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<850 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3504 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x4000000000400000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000084000000000000000000000010000000000000000000000000000000000000000000000000002000000000001009081044000000000000000000280010000020180024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3505 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3505 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3505 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3505 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3505 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3505 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3505 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3505 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3505 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3505 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3505 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3505 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3505 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 18, refAt (832+i.val)<3505 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<850) : refAt i<3505 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_7 : i<448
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3505, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<850) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3505, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<850
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15782fc8055e0762015782788055e0d02015782198055e0872015781d38055e00a60157802c8055e0a7a0157829d8055e06de015781b98055e0d3a015780698055e026a0157833b8055e007a015781bc8055e06ba015782298055e0a16015781058055e0a220157821a8055e072e015780988055e0602015781ce8055e01a2015781ec8055e014a015780c48055e0792015781ea8055e04ba0157812c8094201a303af0068c17ec01a304e90068c148c01a3032f01354007e06b2001f81d78007e09d2001f82b78007e07ea001f82078007e0b32001f82058007e0806001f82928007e09c6001f82c08007e07d2001f83458007e077e001f82de8007e0b4a001f82008007e0812001f82098007e09ce001f820b8007e083a001f82cb8007e0bb6001f820f8007e0d36001f82fd8007e0cea001f81ff8007e07fa001f81fc8007e07ee001f81f98007e079e001f82c58007e0846001f82128007e0852001f82c68007e0b22001f82da8007e07e2001f83008007e0d3e001f83508007e0d46001f82fb8007e085e001f81f58007e081a001f82b88007e0a2e001f827e8007e0886001f80218007e01a2001f800f8055e017e015780ab8056e07b2015b80ad8057e02be016180b0818ee0762063b82ad818ee09e2063b821981a0202af03af00abc13a402af056f00abc0fd402af05a500abc100402af040f00abc166402af040d00abc102c02af040300abc149402af04e300abc0fac02af03cf00abc162c02af040900abc104c02af04e700abc105c02af041d00abc108c02af042500abc17dc02af042f00abc0d6402af03bf00abc1a2c02af05db00abc16f402af059700abc107c02af05b500abc0fc402af05fb00abc19d402af03ff00abc0ff402af03f900abc0fdc02af03f300abc160402af03e900abc1a7c02af069b00abc10a402af058d00abc164402af060100abc1a8402af06a300abc010c02af00d100abc007c02af00bf00abc1a1c02af037900abc0d7c02af057700abc115c02af012500abc0dac02af036f00abc14cc02af03db00abc0f9402af03e100abc0c2c02af015300abc0ec402af04f100abc0ea402af062900abc07fc02af063b00abc1a5402af052300abc0f4402af051d00abc101c02af003300abc00f402af002100abc008c02af045b00abc0f7402af058f00abc048402af048700abc082402af038b00abc0e3402af023900abc12c402af022700abc08a403e5015381d78054e09d2015382b78054e07ea015382078054e0b32015382058054e0806015382928054e09c6015381f58054e079e015382c58054e0b4a015382008054e0812015382098054e09ce0153820b8054e083a015382118054e084a015382148054e0b1a015382c88054e0b6a015381f88054e0c02015383438054e06f2015382fb8054e085e015382188054e081a015382b88054e0a2e0153827e8054e0886015382e78054e02c6015380a98055e02ae063d81dc818f60c0a063d8279818f60d2a063d8203818f607a2063d8019818f60236063d822d800f2017f0429005fc1634017f0591005fc1804017f0687005fc15c4017f0517005fc13f4017f0443005fc1a74017f00cb005fc10cc017f05c1005fc13cc017f0407005fc00cc017f003d005fc0084017f0023005fc158c017f00bd02c74007e01a2001f800f802fe008600bf81ac802fe075e00bf8274802fe0ade00bf81fa802fe081e00bf82cc802fe081600bf8201802fe0a4a00bf8271802fe0b0200bf81f4802fe0d1600bf81df802fe0b7a00bf82d2802fe080200bf8204802fe082600bf8273802fe082e00bf820e802fe0b2e00bf82ed802fe083e00bf834d802fe0bf600bf833a802fe07fe00bf81fe802fe07f200bf81fb802fe07e600bf81e7802fe0b1600bf8211802fe084a00bf8214802fe0b1a00bf82c8802fe0b6a00bf81f8802fe0c0200bf834f802fe0d4200bf8351802fe06d600bf81b7802fe0ae200bf828b802fe0bee00bf8217802fe0b8a00bf8220802fe088a00bf8224802fe089a00bf8281802fe0a6600bf81ed802fe07be00bf81f5802fe07ce00bf8206802fe09fa00bf8221802fe087a00bf8306802fe06c600bf833b802fe06f200bf8048802fe076200bf8278802fe075200bf8314802fe0c2600bf8340802fe03fe00bf831d802fe0a7600bf8219802fe086e00bf821c802fe0d3a00bf821f802fe0a9600bf8227802fe0a4600bf8203802fe006600bf805f818f60472063d8105818f6091a063d8288818f60a9a063d827d818f6072e063d8248818f6093a063d8117818f60602063d81bb818f6065e026a805fc0d64017f036d005fc126c017f021b005fc0f8c017f043b005fc002c017f00bf00044148e0a76052381b78148e04320523831e8148e04720523819a8148e041605108048c0ebc012304e90048c15bc012303f50048c103c012305990048c102c012304030048c16d4012305250048c138c012303eb0048c0f3c0123058b0048c1694012304010048c1024012304130048c139c012304170048c1074012304230048c1094012300430048c10a40123058d0048c1644012305970048c107c012303f10048c1804012305fb0048c19d4012303ff0048c0ff4012303f90048c0fdc012303f30048c1834012306770048c0de4012300d10048c0494012303730048c15c4012305170048c17dc0123042f0048c1714012304410048c1114012304490048c1134012305030048c10c40123040d0048c13f4012304430048c173c012303b90048c0eac012304f30048c101c012300a50048c02440a47044f0291c00f40a47030b0291c11cc0a4701630291c054c0a4701570291c18140a4706950291c0f440a47011b0291c04740a4704710291c043c0b1d047381ae811ce019204738065811ce08e60523829181a96017a058e8351c0ebc0d4704e90351c15bc0d4703f50351c103c0d4705990351c17ec0d4706750351c0ffc0d4703fd0351c0fe40d4703f70351c0fcc0d47040b0351c100c0d4705b50351c0fc40d47069f0351c0dac0d45) (ReplayFast.packedGroup 4 0x3fb0005c14f40017053b0005c001c0017001d0005c0d5c001703710005c0dbc001705c50005c1104001704450005c11240017044d0005c140c001705330005c0f6c001703df0005c0f9c001705950005c1834001703630005c002c01a3046d0068c004401a305630068c0f8c01a304190068c0d4401a3049d0068c126c01a303050068c08bc01a301570068c152c01a3044f0068c09e401a3050b0068c082c01a305110068c0e5c01a300d101804055e0d36015781ac8055e075e015782748055e0ade015781fa8055e081e015782cc8055e0816015782018055e0a4a015782718055e0b02015781f48055e0d16015781df8055e0b7a015782d28055e0802015782048055e0826015782738055e082e0157820e8055e0b2e015782ed8055e083e015782fd8055e0cea015781ff8055e07fa015781fc8055e07ee015781f98055e079e015782c58055e0846015782128055e0852015782c68055e0b22015782da8055e07e2015783008055e0d3e015783508055e0d46015781f58055e07de015782c18055e0b3a0157800f8055e0ad2015781b88055e011a015782e38055e07f6015782ca8055e000e0157800e8055e0c1a015780088055e0832015781828055e06ae015782998055e07b6015781ef8055e07ce015780058055e07c60157824d8055e045e0157824e8055e0ac6015781a88055e08ca015782368055e06c6015781f68055e0ae20157828b8055e09fa015782218055e087a015782fb8055e085e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x56f0005c0fd4001705a50005c1004001704090005c103c001704130005c139c001704170005c1074001704230005c17dc0017042f0005c16640017040b0005c100c0017069b0005c1494001704e30005c1604001703e90005c17ec001706750005c0ffc001703fd0005c0fe4001703f70005c0fcc001703eb0005c16d4001703bf0005c1a2c001705bd0005c0fc40017069f0005c0d64001705970005c176c0017041f0005c0f3c0017058b0005c1094001704290005c1634001705910005c1804001706a10005c1a8c0017001f0005c17e4001703b10005c13c4001706810005c10cc001704370005c10fc0017043d0005c10e4001705c70005c0fbc001705830005c1674001705690005c02340017) (ReplayFast.packedGroup 0 0x1703af0005c15c4001705170005c13f4001704430005c13a40017))))
def a0 : List (Nat × Nat) := [(5,0x1800b7048023c080018), (15,0x2220c005b824011e040), (72,0x11107883381800b705782780e2050020008003000e), (95,0x70336395504741c00a7047819c0b704f01b80a004f010007c03200e), (169,0xb004781fe0f1077030016e09e03881bc0a004f020008003200e), (569,0x363853819c06e02f014009e036011006002e00e), (657,0x7f83c41c80be05d82dc1600af056828811e084), (849,0x3c41800b705782780a204f02000a402200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5582998015607b6005581f28015607c2005582cf8015600aa006980bb801a602e600698029801a60292006980a5801a600d6006982f5801a60ab6006981eb801a600fa006982ac801a606d200698027801a6088e0069810a801a607ba006980d8801a605fe00698245801a6085a006982ab819b200ab03af002ac15c400ab0517002ac13a400ab056f002ac0fd400ab05a5002ac100400ab0409002ac103c00ab0413002ac139c00ab0417002ac107400ab0423002ac17dc00ab042f002ac171400ab0441002ac111400ab0449002ac113400ab0503002ac166400ab040b002ac100c00ab05b5002ac0efc00ab0007002ac174c00ab03f1002ac13b400ab03c7002ac13f400ab0443002ac149400ab04e3002ac0fac00ab0359002ac0f4c00ab03b3002ac13c400ab0619002ac150c00ab03c5002ac022400ab0597002ac178400ab041f002ac057400ab05fb002ac0ea400ab0629002ac157400ab0433002ac196400ab00a7002ac113c00ab00a1002ac0f2400ab040d002ac101400ab062d002ac14e400ab0379002ac195c00ab03a7002ac10f400ab0395002ac085400ab0369002ac123400ab0207002ac01f400ab04fb002ac144400ab0547002ac0db400ab0069002ac126400ab0335002ac0f5400ab0261002ac156404d1005381bc8014e078a005382078014e0b32005382058014e0806005381d78014e09d2005382b78014e07ea005381d98014e09e2005383148014e074e005381e98014e0bf6005382b88014e0a2e005382d28014e0802005382048014e0826005382738014e082e0053820e8014e0846005382fb8014e085e005382e28014e0882005382228014e0892005382808014e09fe005382068014e02ee005380b98014e0296005380398014e07ae005383468014e0ab2005381e88014e036204468019c0e54006701370019c04e4006703d50019c0f2c006703250019c0d24006702d103034007e075e001f82748007e0ade001f81fa8007e0b4a001f82008007e0812001f82078007e0826001f82738007e082e001f820e8007e0846001f82fb8007e0b3e001f82168007e07a6001f82ca8007e02ee001f80b98007e0296001f80a68007e074a001f81eb8007e0832001f81708007e057e02ec8005c0ebc001704e90005c0efc001700070005c13b4001703c70005c0224001706570005c15bc001703f50005c103c001705990005c17ec001706750005c0ffc001703fd0005c0fe4001703f70005c0fcc001703ef0005c160c001703ed0005c1834001705a50005c1004001704090005c104c001704e70005c105c0017041d0005c165c001705e10005c107c0017015d0005c0f3c0017058b0005c108c001704250005c10a40017058d0005c16440017040b0005c100c001705b50005c174c001703f10005c1804001703590005c17dc0017059f0005c1494001704e30005c0fac001705710005c145c001704fd0005c110c001700e90005c03940017042d0005c0f2c001705570005c19cc0017066d0005c0f640017035d0005c029c001706590005c020c001706030005c118c0071000781ac8001e075e000782748001e0ade000781fa8001e081e000782cc8001e0bf60007833a8001e07fe000781fe8001e07f2000781fb8001e07e6000781f78001e0b06000782ce8001e079e000782c58001e0b4a000782008001e0812000782098001e09ce0007820b8001e083a000782118001e084a000782148001e0b1a000782c88001e0bee000782178001e0816000782018001e0a4a000782718001e0b02000781f58001e0b2e000782e38001e0b6a000781df8001e0ae20007828b8001e09fa000782218001e087a000781f48001e0d16000781b78001e0bb6000782de8001e083e000781f88001e0c020007834d8001e0d3e000783508001e0d460007800f8001e0ad2000782fc8001e06e2000780468001e000e000b81d88002e07f6000b800e8002e09e2000b829e8002e06ae000b83408002e0a76000b82198002e086e000b821c8002e087e000b8005800ce06be003382bb800ce0066005381ec8014e0a960053834e8014e01a6005383438014e06f2005380528014e07920053810c8014e04c60053811c8014e045e0053810581532006703af0019c17ec006703bf0019c002c0067035f0019c15dc006705710019c145c006704fd0019c110c0067043d0019c13a40067056f0019c0fd4006705a50019c1004006704090019c103c006704130019c139c006704170019c1074006704230019c17dc0067042f0019c16640067040b0019c100c0067069b0019c1494006704e30019c1604006703e90019c19d4006703ff0019c0ff4006703f90019c0fdc006703f30019c0fac006705b50019c1a2c006705bd0019c0fc40067069f0019c0d64006705970019c176c0067041f0019c0f3c0067058b0019c1094006704290019c1634006705910019c1804006706a10019c1a8c0067001f0019c17e4006703b10019c13c4006706810019c10cc006704390019c0fbc006705830019c1674006705690019c0e9c006700530019c0154006705c70019c0234006703fb0019c14f40067053b0019c0ea4006700070019c0074006703570019c0dc40067036b0019c14cc006703db0019c0f94006703e10019c1034006702790019c148c006706950019c101c006703d10019c1474006700330068c1a7401a300d100abc082c02af048d00abc08c402af051100abc153402af043500abc13ec02af03dd00abc0e5c02af047b00abc127402af002100abc0c0402af000100abc0ccc02af003f00abc10ac02af0031001e4034604f200d181d78034609d200d1829d8034606de00d182fd8034606e600d1811c803460a1600d1810d80346091600d18288803460bba00d181948034605e600d1812d80932006704570019c0dbc0067012f0019c034c006706870019c00cc01a3003d0068c008401a300230068c116c01a303dd0068c163c01a301210068c121c01a302090068c0e2c01a3038d0068c08e401a304b10068c089c03e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x558201801560b6a005581df80156000e005582e98015607e20055827680156078e0055827e801560886005582928015609c6005581f58015606b2005581e980156076600558278801560c32005582a180156078a00558044801560b2e005582f080156083e005580ae801560bf6005581d4801560c52005582ae801560866005581e7801560b1600558212801560852005582c6801560b22005583008015600160055834e8015601ae0055832c80156014e0055822780156081a00558202801560c5a0055829c8015601aa005580c2801560cea005581ff8015607fa005581fc8015607ee005581f98015607de005582c18015607da005580db801560cae005583068015606c6005581d38015609fe) (ReplayFast.packedGroup 2 0x156075e005582b8801560a2e00558274801560ade005581fa801560b4a00558200801560812005582078015608260055827380156082e0055820e801560846005582fb80156085e005582e28015608820055822280156089200558226801560a06005582cc801560816))))
def a1 : List (Nat × Nat) := [(3,0xc005b824011e040), (5,0xe320c005b82a411e071028810005a018), (15,0x17007803781800a004881b80d0060028010006002d), (25,0xff07083001700b703881a40ce040), (41,0xfa85c02580ff07803b81800b705601b80d005002000fc06001d), (42,0x78030016e0b00478100050018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f10005c1804001703590005c17ec001706750005c0ffc001703fd0005c0fe4001703f70005c0fcc001703ef0005c160c001705710005c145c001705f70005c10bc001705c50005c1104001704450005c13fc0017059f0005c1494001704e30005c0fac001704fd0005c110c0017060d0005c0fb40017000b0016c022c005b06810016c10cc005b002d0039c0f6400e700a70039c17f400e700830039c035c00e701830039c068c00e706030039c1a7400e703670039c18ac00e704630039c039400e7042d0039c00e400e703cb0039c0d7400e701b90039c0b4c00e701ed0039c096400e704470039c04f400e701a90039c05e400e7019f0039c068400e701890039c11fc0ab5002d81d7800b609d2002d82b7800b607ea002d82d2800b60802002d8204800b6081e002d8209800b609ce002d820b800b6083a002d8211800b60bee002d8217800b60b32002d8205800b60806002d81d9800b609e2002d8005800b60d02002d8219800b60bf6002d81df800b60752002d8314800b606d6002d80ff800b607a6002d8003800b609da002d81e3800b60116002d833a800b607fe002d81fe800b607f2002d81fb800b607e6002d81f7800b60b06002d81f6800b6074e002d82cb800b60bc2002d820f800b602ba002d81e7800b60b16002d8212800b60852002d82c6800b60b22002d82da800b60ba6002d81f8800b60c02002d81ac800b60ae2002d828b800b60b8a002d8220800b6088a002d8224800b60a02002d827f800b60b3e002d8292800b609c6002d81f5800b6080a002d8206800b609fa002d8221800b6005a0073834e801ce01ae007380c2801ce0bfa0073833e801ce06f200738316801ce0142007381d2801ce0a72007381e4801ce076e007381da801ce00aa00738192801ce04b2007382ac801ce0896007380d7801ce033600738216801ce02ee007381ca801ce05aa0606802ac0e9400ab03a3002ac111c00ab0575002ac04f400ab01b1002ac06b400ab0265002ac0cc400ab0177002ac10b400ab0399002ac15e400ab033b002ac0cfc00ab02dd002ac0cac0b09002d81d7800b609d2002d82b7800b607ea002d82d2800b60802002d8204800b6081e002d8209800b609ce002d820b800b6083a002d8211800b60bee002d8217800b60b32002d8205800b60806002d81d9800b609e2002d8005800b60d02002d8219800b607a6002d81df800b6000e002d8276800b6078e002d8045800b606d6002d82fd800b60cea002d81ff800b607fa002d81fc800b607ee002d81f9800b607de002d82c1800b607da002d8306800b60c52002d82cb800b60bc2002d820f800b602ba002d81e7800b60b16002d8212800b60852002d82c6800b60b22002d82da800b60ba6002d81f8800b60c02002d81ac800b60ae2002d828b800b60b8a002d8220800b6088a002d827f800b60a66002d81ed800b60a4a002d8271800b607d6002d81f2800b607c2002d82cf800b60b2a002d8202800b6081a002d827e800b60886002d81c2800b601d2002d8070800b601ca002d8216800b60832002d81e5800b60aae002d82bc800b60372002d8169800b605de002d82cd800b605ce002d816d800b60692002d82c2800b60856002d8223800b60aea002d81c3800b603d6002d8195800b6005a0055809e80156076e005581658015603da005581dd80156091e005581ba801560c5a005581ee801560bfa00558025801560106005580428015600b600558228800e2001703af0005c13a40017056f0005c0fd40017040f0005c1664001705fb0005c19d4001703ff0005c0ff4001703f90005c0fdc001703f30005c0fbc001705830005c0fb40017040b0005c100c001703b30005c13c4001706290005c0ea4001703a70005c1694001704010005c1024001704130005c139c001704170005c1074001705970005c0efc001700070005c17840017041f0005c13b4001703c70005c0f4c0017015d0005c0f3c0017058b0005c108c001704250005c10a40017058d0005c1644001705b50005c174c001703f10005c1804001703590005c15c4001705170005c17dc0017042f0005c1714001704410005c1114001704490005c1134001705030005c1404001705250005c138c001703eb0005c10140017040d0005c13f4001704430005c10f4001706190005c195c001705430005c0f14001700890005c1574001704330005c10e40017000b002ac1a7400ab00d7002ac061400ab0659002ac0de400ab062d002ac029c00ab0539002ac113c00ab00550039c083400e702130039c075c00e701db0039c01cc01ab03d1006ac023401ab0435006ac034401ab0547006ac11e401ab03d5006ac01f401ab0559006ac01ac01ab044b006ac06bc02e900d181e98034602ee00d180b980346029600d180d88034607ae00d182ac80f52011b03af0046c15c4011b05170046c13f4011b04430046c13a4011b056f0046c0fd4011b05a50046c1004011b04090046c103c011b04130046c139c011b04170046c1074011b04230046c17dc011b042f0046c17ec011b03bf0046c0ecc011b04f10046c0ea4011b05990046c102c011b04030046c18a4011b055d0046c10cc011b04370046c10fc011b03d30046c0dcc011b04cf0046c0ca4011b043b0046c0934011b01490046c129c011b01750046c05dc011b03a50046c050c011b032d01ea401ce075e007382b8801ce0a2e0073827e801ce08860073821e801ce09d2007382b7801ce07ea007382d2801ce080200738204801ce081e00738209801ce09ce0073820b801ce083a00738211801ce0bee00738217801ce0bf6007381df801ce076600738278801ce0752007382cc801ce081600738201801ce0c52007382ae801ce08660073821c801ce07a6007381b9801ce0722007382bc801ce003e00738019801ce0ab60073821a801ce029200738194801ce02ea00738126801ce074a0073825380baa00d303730034c133c00d303290034c10ec00d3024d0034c052400d301eb0034c05d400d305850034c0e940be1) (ReplayFast.packedGroup 4 0xb6075e002d8274800b6077e002d8003800b609da002d81e3800b607a6002d81e2800b60112002d82fd800b60016002d81af800b60aee002d822b800b6081e002d82cc800b60816002d8201800b60ade002d81fa800b60766002d8278800b60c52002d82d2800b60802002d8204800b60826002d8273800b6082e002d820e800b60b2e002d82f0800b6083e002d80ae800b6079e002d82c5800b60846002d8212800b60852002d82c6800b60b22002d82da800b60ba6002d81f8800b60c02002d81ac800b60ae2002d828b800b60bee002d8217800b60b8a002d8220800b6088a002d8224800b60a02002d82cf800b60a66002d81ed800b607be002d8292800b609c6002d81f5800b607ce002d82ca800b6080a002d8206800b601d2002d8070800b601ca002d8216800b60832002d81e5800b60aae002d82bc800b605c6002d80e4800b60b36002d81a4800b6068a002d8225800b60aea002d81db800b60776002d8279800b60c5a002d8203800b60c8e002d804d800b607c6002d8136800b6093201f28005c0ebc001704e90005c15bc001703f50005c1694001704010005c10240017040f0005c104c001704e70005c105c0017041d0005c165c001703bf0005c001c001705e10005c107c001704ed0005c0f1c001703d30005c0574001703b30005c13c4001703cf0005c162c001704230005c1094001704290005c1634001705910005c16640017040b0005c100c001705b50005c174c0017))
def a2 : List (Nat × Nat) := [(5,0x1e00c005b823c080018), (22,0x7f83c01800b7056023c0a2040), (42,0x9e04c017007f83e01ea0f007202f81760b705a02b41020710370140060029), (52,0x13505c01fe0f0077039c17c0b805b8298132071037014006002d), (70,0xb803fc1e00e8073830017c0b805b829813206e028010006002d), (104,0x7d42e00f006001b80d0061028010006002d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb827e8002e0886000b81d98002e07a6000b82788002e02ba000b81d48002e0c52000b80058008e06be0023822b8008e0aee002380118026e07b2009b80538026e00e6009b81e18026e03fe009b80458026e0d02009b80e38026e0866009b82fe8026e0106009b806b8026e0c06009b834e8026e06ce009b83158026e004e009b81c28026e01c2009b80728026e085a009b83198026e0832009b81e58026e06c2009b81718026e03e6009b81158026e045a061a8039c0ebc00e704e90039c15bc00e703f50039c103c00e705990039c102c00e704030039c16d400e703bf0039c174c00e703f10039c13b400e703c70039c0f6400e700a70039c0d7c00e705770039c18a400e703a90039c169400e704010039c102400e704130039c139c00e704170039c107400e705970039c178400e7041f0039c057400e703cf0039c162c00e704230039c109400e704290039c163400e705910039c180400e7035b0039c0d6400e706750039c0ffc00e703fd0039c0fe400e703f70039c0fcc00e705f70039c167c00e7042f0039c149400e704e30039c0fac00e705950039c15c400e705170039c13f400e704430039c150c00e703c50039c022400e7055d0039c10cc00e704370039c196400e7043f0039c020c00e700d70039c068c00e706030039c1a7400e703670039c18ac00e700270039c0e1400e700e10039c039400e7042d0039c18cc00e704190039c0f2c00e701c90039c0b8c00e701bb0039c077400e702130039c00b400e703d50039c0b4400e702ef0039c0a4400e702e90039c130400e7037b0039c123c00e704bb0039c0e9400e700c70039c133c00e701a10039c12040875002d80d4800b6033e002d80d0800b60316002d823b8163a004703af0011c17ec004703bf0011c002c0047035f0011c15dc0047040f0011c16640047040b0011c100c004704e90011c15bc004703f50011c0ecc004704f10011c18a4004703a90011c0e9c004705a50011c1004004704090011c104c004704e70011c105c0047041d0011c165c004700070011c17840047041f0011c13b4004703c70011c0f4c0047015d0011c0f3c0047058b0011c108c004704250011c10a40047058d0011c1644004705b50011c174c004703f10011c1804004703590011c15c4004705170011c17dc0047042f0011c1714004704410011c1114004704490011c1404004704ff0011c167c004705250011c138c004703eb0011c10140047040d0011c13f4004704430011c00b4004703c30011c07fc0047008b0011c1a04004704330011c008c00e7069d0039c035c00e701850039c17f400e7067d0039c0de400e7062d0039c028400e703a50039c14e400e703c90039c0edc00e703b50039c015400e705590039c112c00e701af0039c066c00e7042d0039c05dc00e705790039c04fc00e703cb0039c0b0c00e702d1031b4008e075e002382748008e0ade002381fa8008e0b4a002382008008e0812002382078008e0826002382738008e082e0023820e8008e0846002382fb8008e085e002382cc8008e0816002382018008e0766002382788008e005a002381e18008e0d02002382198008e07a6002381df8008e000e002382768008e078e002380458008e0bf6002380058008e06be002382bb8008e0c52002382cb8008e0bc20023820f8008e02ba002381e78008e0b16002382128008e0852002382c68008e0b22002382da8008e0ba6002381f88008e0c02002381ac8008e0b3e002382928008e09c6002381f58008e0b2a002382028008e081a002382b88008e0a2e0023827e8008e0886002381c28008e01d2002380708008e01ca002382168008e0832002381e58008e0aae002382bc8008e05c6002382cd8008e05de002381a48008e068a002381668008e0aea002382138008e076e00238011801ce077600738279801ce0c5a00738203801ce0bfa00738323801ce0c06007382b1801ce08ba00738025801ce015e052e8016c002c005b040f0016c1664005b040b0016c100c005b03af0016c13a4005b056f0016c0fd4005b03b30016c13c4005b06290016c0ea4005b05a50016c1004005b04090016c104c005b04e70016c105c005b041d0016c165c005b03bf0016c001c005b05e10016c107c005b04ed0016c0f1c005b03d30016c0574005b03cf0016c162c005b04230016c1094005b04290016c1634005b05910016c16d4005b05d30016c0fc4005b06010016c0d64005b05fb0016c19d4005b03ff0016c0ff4005b03f90016c0fdc005b03f30016c15c4005b05170016c17dc005b042f0016c1714005b04410016c1114005b04490016c1404005b05250016c138c005b03eb0016c1014005b040d0016c13f4005b04430016c150c005b03c50016c0224005b055d0016c10cc005b002d0039c1a7400e7012f0039c035c00e701850039c196400e7062d0039c14e400e703b50039c01cc013703d1004dc18ac013700d1004dc026c01ab03d5006ac156401ab044b006ac06bc01ab014b00ba4026e031e009b807f8046a00e703af0039c15c400e705170039c13f400e704430039c13a400e7056f0039c0fd400e7040f0039c166400e7040b0039c100c00e705250039c138c00e703eb0039c0d6400e703bf0039c001c00e704ed0039c0f1c00e703d30039c0ecc00e704f10039c150c00e703c50039c022400e705a50039c100400e704090039c104c00e704e70039c105c00e7041d0039c165c00e705e10039c107c00e7015d0039c108c00e705f70039c10bc00e705fb0039c0ea400e706290039c157400e704330039c0f3c00e7058b0039c109400e704290039c163400e705910039c16d400e705d30039c0fc400e706010039c00b400e7069d0039c035c00e706590039c0de400e701850039c10f400e704390039c195c00e7000b0039c0d7c00e703730039c0e4400e705570039c15e400e7001f0039c00cc00e7055b0039c10d400e701490039c0ca400e702070039c05d400e7024d0039c0e9400e701430039c141400e704bf0039c179c07a9) (ReplayFast.packedGroup 4 0x9b80058026e075e009b82748026e081e009b82cc8026e0816009b82018026e0ade009b81fa8026e0bf6009b80038026e0b4a009b82008026e0812009b82098026e09ce009b820b8026e083a009b82cb8026e077e009b82f08026e083e009b80118026e0762009b82788026e0c52009b82a08026e070a009b830c8026e0486009b832b8026e0cea009b81ff8026e07fa009b81fc8026e07ee009b81f98026e07de009b82c18026e0b2a009b81f68026e0ce6009b81e88026e01be009b80718026e0832009b81e58026e05fa009b834b8026e063a009b81038177a004703af0011c13a40047056f0011c0fd4004705a50011c1004004704090011c103c004704130011c139c004704170011c1074004704230011c17dc0047059f0011c1654004703bf0011c03a4004700e10011c03940047042d0011c1064004703cb0011c155c004705790011c0d2c0b35000b81e78002e0b16000b81d78002e09d2000b82b78002e07ea000b82d28002e0802000b82048002e081e000b82098002e09ce000b820b8002e083a000b82118002e084a000b82148002e0b1a000b82c88002e0b2e000b81df8002e000e000b82f08002e083e000b82cc8002e0816000b82018002e0b6a000b82e98002e07e2000b83008002e09da000b81e38002e06b2000b82fd8002e0cea000b81ff8002e07fa000b81fc8002e07ee000b81f98002e0bee000b82cf8002e085e000b82928002e09c6000b81f58002e0b2a000b82b88002e0a2e))
def a3 : List (Nat × Nat) := [(5,0xf006002dc11e040), (17,0xff0788300168091038814409e040), (22,0xd8e17e07f01fc0f2071037017807c01b), (57,0x34a0fe06002d015209104781c4080019), (77,0x7f830016e08f0288100050018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13820b8004e083a001382118004e084a001381ac8004e077e001380038004e0bc2001382cb8004e083e001382148004e0b1a001382c88004e0b6a001382e98004e07e2001383008004e0136001382fb8004e085e001382fd8004e01c2001381d88004e09e2001381d48004e0c520013830c8004e0a86001381e28004e0aba001382198004e0d3a0013806d8004e025e001381d38004e0016001381218004e0cea001381ff8004e07fa001381fc8004e07ee001381f98004e07de001382c18004e0c1a001381f68004e036e0013809e8004e07a2001383158004e02ae001381628004e0582001380ec8004e0796001381e68004e027e001380098056e0222015b80378056e0242015b80618056e01f2015b805b8163a02af03d100abc0ebc02af04e900abc103c02af059900abc102c02af040300abc15bc02af03f500abc0ec402af04f100abc18a402af054100abc0efc02af014300abc044c02af03d700abc0d0c0be5014381e88050e023a014380908050e074a014380818050e06320143817d80f52027f03af009fc13a4027f056f009fc0fd4027f040f009fc1664027f05fb009fc19d4027f03ff009fc0ff4027f03f9009fc0fdc027f03f3009fc102c027f0403009fc16d4027f03bf009fc001c027f05d3009fc0fc4027f000b009fc1864027f0243009fc0384027f03b1009fc13c4027f0543009fc0fbc027f0583009fc0fb4027f01b7009fc04f4027f03d1009fc18ac027f060d009fc15c4027f0517009fc13f4027f0443009fc1494027f04e3009fc0fac027f03cf009fc162c027f05a5009fc1004027f0409009fc104c027f04e7009fc105c027f041d009fc108c027f0425009fc0d64027f05e1009fc165c027f041f009fc10a4027f058d009fc1644027f0601009fc026c027f05f7009fc10bc027f03a9009fc18a4027f03c5009fc1574027f0433009fc1a74027f012f009fc195c027f04ed009fc0f1c027f0533009fc0f6c027f03e5009fc0f84027f03df009fc0f9c027f013f00a1c0b14028702c100a1c0f2c028703cd00a1c04440287012100a1c0e24028700f900a1c18e4028701eb0213404fe036e013f8121804fe0ba6013f8276804fe06b6013f80ee804fe0a52013f81ab804fe09f6013f81f1804fe040a013f8245804fe0cb6013f834b804fe0c7e013f831c804fe0656013f81c481622027b035b009ec0e44027b0557009ec15e4027b034b009ec0b1c027b01dd009ec0bac027b02ed009ec17340c1500e1804d80386081e00e182cc80386081600e18201803860c3200e1800580386079e00e182c580386075e00e18274803860ade00e181fa803860b4a00e1820080386081200e182098038609ce00e1820b80386083a00e1821180386084a00e18214803860b1a00e182c8803860b2e00e181df80386000e00e182f080386083e00e182da803860ba600e181f8803860c0200e1827680386078e00e181ac803860bf600e1833a8038607fe00e181fe8038607f200e181fb8038607e600e182928038609c600e181f580386080a00e18206803860a6600e181ed803860b9e00e181dc8038609e600e1831680386080e00e18070804f606be013d8326804f60aee013d809b804f607a2013d8315804f60c06013d8343804f60a4e013d8093804f601a6013d80b6804f6023a013d827a8046a026f03cf009bc162c026f03af009bc13a4026f056f009bc0fd4026f05a5009bc1004026f0409009bc103c026f0413009bc139c026f0417009bc1074026f0423009bc1094026f0429009bc1634026f0591009bc1804026f0571009bc145c026f05f7009bc10bc026f05c5009bc1104026f0445009bc1124026f0501009bc1664026f040b009bc100c026f0525009bc138c026f03eb009bc0efc026f0391009bc155c026f0579009bc0d2c026f0669009bc0bb4026f03cd009bc0e34026f02df009bc0b94026f061f009bc10ac026f044b009bc0424026f0031009bc02dc026f0195008340386075e00e18274803860ade00e181fa803860b4a00e1820080386081e00e182cc80386081a00e181e380386081600e1820280386080600e182da8038607e200e182e780386077200e1831680386048600e181e7803860b1600e1820480386082600e1827380386082e00e1820e80386084600e1821280386085200e182c6803860b2200e182cb80386083e00e18300803860cea00e181ff8038607fa00e181fc8038607ee00e181f98038607de00e182c1803860a4a00e182718038607d600e181df803860a6600e181ed80386082200e1827280386082a00e1820d803860c1a00e181f680386005600e180db8038601c2013781e8804de0c56013782d9804de0c0601378093804de01a601378293804de02da0137808e804de09ea011a8070c0d6c01c303bf0070c14cc01c303db0070c0f7c01c303af0070c13a401c3056f0070c0fd401c3040f0070c166401c3040b0070c100c01c305250070c138c01c303eb0070c0f9c01c303cf0070c162c01c305a50070c100401c304090070c104c01c304e70070c105c01c3041d0070c108c01c304250070c0e4401c305570070c15e401c3034b0070c0b1c01c301dd0070c14a401c302eb0070c0bb401c303570070c0f8c01c305cd0070c018401c303cd0070c187c01c300bb0070c033c0011009b80038026e0016009b82078026e0b32009b82058026e0806009b830c8026e0486009b832b8026e075e009b82748026e0ade009b81fa8026e0b4a009b82008026e0812009b82098026e09ce009b820b8026e083a009b82cb8026e077e009b82f08026e083e009b82fd8026e0b2a009b81c28026e0046009b81d88026e09e2009b83148026e0a86009b82a08026e013600e181af803860aee00e1806a8038607a200e1806f8038601c600e1820c80386079600e1817e80386037600e1818e80386042a00e181038177a01ab0541006ac0e8c01ab0391006ac155c01ab0579006ac0d2c01ab0695006ac19a401ab031b006ac17cc01ab0255006ac0e6401ab0307006ac13540681) (ReplayFast.packedGroup 4 0x1381fb8004e07e6001382fb8004e085e001382928004e09c6001381f58004e080a001382068004e0ae20013828b8004e09fa001382218004e0c32001381218004e0136001380708004e0762001382788004e0752001383148004e0a86001382a08004e078a001382ae8004e08660013834e8004e025e001380698004e002600d581af8035608ae00d582bb8035601aa013f81e8804fe0c56013f8343804fe06f2013f8316804fe0142013f829c804fe0792013f81da804fe022e013f8162804fe0582013f80ec804fe03a6013f81e5804fe079a013f807e804fe0236013f8090804fe074a013f80ce804fe071a013f8085804fe0d12013f81eb804fe0856013f8265804fe04ce01f2808bc0f44022f03af008bc13a4022f040f008bc1664022f040b008bc100c022f056f008bc0fd4022f03b1008bc13c4022f0629008bc1504022f0571008bc145c022f05a5008bc1004022f0409008bc104c022f04e7008bc105c022f041d008bc108c022f05f7008bc10bc022f05c5008bc1104022f0445008bc1124022f0501008bc0f3c022f058b008bc1094022f03bf008bc050c022f013d008bc112c022f0117009fc18bc0235013d82a0804f6068605f2806ac0b1c01a9001381d78004e0ae20013828b8004e09fa001382218004e09d2001382b78004e07ea001382078004e0b32001382058004e0806001382928004e09c6001381f58004e079e001382c58004e0b4a001382008004e0812001382098004e09ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1382008004e0812001382078004e0826001382738004e082e0013820e8004e0846001382128004e0852001382c68004e0b22001382cb8004e077e001380038004e0bc20013820f8004e0b32001382058004e0806001382da8004e0ba6001381f88004e0c02001382768004e078e001381ac8004e0bf60013833a8004e07fe001381fe8004e07f2) (ReplayFast.packedGroup 0 0x1380058004e079e001382c58004e075e001382748004e0ade001381fa8004e0b4a))))
def a4 : List (Nat × Nat) := [(9,0x3fc1800b704781b8080028), (139,0xb4c16007f83c41c00d006002c015207002f0140080020), (155,0x1fe0f107083401800b404e82440dc050027810007601f), (158,0xff07e83c41c80d00580288108070)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x580028023e07a2008f83158023e0136008f81af8023e08ae008f82bb8023e009a008f804e8023e0762008f82788023e0752008f83148023e0d02008f80ff8023e0bea008f82a08023e0866008f80e38023e0d3a008f80978023e01a6008f83438023e06f2008f83168023e0142008f829c8023e0792008f81db8023e04c6008f805d8023e058a008f81608023e03b2008f81e58023e079a008f807e8023e0236008f80908023e074a008f81c68023e0216008f83448023e03e6008f8265810aa009b03af0026c13a4009b056f0026c0fd4009b040f0026c1664009b06750026c0ffc009b03fd0026c0fe4009b03f70026c0fcc009b040b0026c100c009b05b50026c0fc4009b03d10026c18ac009b036b0026c0f3c009b058b0026c1694009b04010026c1024009b04130026c139c009b04170026c1074009b04230026c1094009b04290026c1634009b05910026c1804009b05710026c145c009b05f70026c10bc009b05c50026c1104009b04450026c1124009b05010026c13fc009b05250026c138c009b03eb0026c1654009b04050026c1034009b03bf0026c13f4009b04430026c10f4009b03850026c008c009b00df0026c038c009b03b10026c1064009b03cb0026c13c4009b03a90026c18a4009b06810026c07fc009b05f50026c1504009b013d0026c10cc009b03050026c02ec009b05510026c112c009b04390026c0c74009b03b70026c0e94009b03470026c0e54009b02f50026c0eec009b04470026c10d4009b062d0026c03fc009b008f0026c0134019f06870067c1554019f01270067c163c019f010d008f4026e075e009b82748026e0ade009b81fa8026e081e009b82cc8026e0bf6009b833a8026e07fe009b81fe8026e07f2009b81fb8026e07e6009b82058026e0806009b82da8026e077e009b80038026e0ba6009b81f88026e000a009b81e88026e0c56009b80098026e06d6009b80058026e079e009b82c58026e0b4a009b82008026e0812009b82098026e09ce009b820b8026e083a009b82118026e084a009b82148026e0b1a009b82c88026e0b2e009b82f08026e083e009b83008026e09da009b81e38026e06b2009b81f78026e0b06009b82fb8026e085e009b82928026e09c6009b81f58026e080a009b82068026e0a66009b81ed8026e0ae2009b828b8026e09fa009b82218026e0c1a009b81f68026e013600cf804e8033e076200cf82788033e075200cf83148033e0d0200cf80ff8033e0bea00cf82198033e0d3a00cf80978033e01a600cf833b8033e0c5a00cf829c8033e076e00cf805d8033e058a00cf81608033e03b200cf80ea8033e079600cf81e68033e022200cf808e8033e024200cf81c48033e020600cf807c8033e07aa00cf82138033e04b200cf80f5807b201770541005dc04f401770575005dc0d1c0177031b005dc0c64017702f302a6402760c02009d82e7802760116009d81dc802760c5a009d83018149a01370363004dc0ebc013704e9004dc15bc013703f5004dc103c01370599004dc17ec01370675004dc0ffc013703fd004dc0fe4013703f7004dc0fcc0137040b004dc100c013705b5004dc0efc01370007004dc174c013703f1004dc0014013703d1004dc18ac01370013004dc0dac0137000b004dc169401370401004dc102401370413004dc139c01370417004dc107401370597004dc17840137041f004dc13b4013703c7004dc0d6401370571004dc145c01370423004dc17dc0137042f004dc171401370441004dc111401370449004dc1404013703cf004dc162c01370425004dc10a40137058d004dc164401370525004dc138c013703eb004dc165401370405004dc1034013704fd004dc110c0137043d004dc0e1401370023004dc037c013700e3004dc0ec401370419004dc0f2c013704f1004dc0ea401370629004dc184c01370681004dc07fc013705f5004dc15040137013d004dc10cc01370305004dc072c01370551004dc0c740137044b004dc10e401370347004dc0bd401370575004dc10d4013703b7004dc0134013703bb004dc13cc0137062d004dc101c01370603004dc01dc0137009d004dc0db40137026b0117400160016000581d78001609d2000582b78001607ea000582d28001608020005820480016081e000582098001609ce0005820b80016083a000582cb80016077e00058003800160bc20005820f800160b3200058205800160806000582da800160ba6000581f8800160bf6000581c8800160aae000582bc800160696000581638001605d600058176800160b9a000581e680016000a009b81af8026e0aee009b816f8026e0b0a009b81668026e0796009b806e8026e026e009b81e48026e09e6009b813a8026e09d6000d82a081a52000b03bf0002c0e44000b05790002c002c000b00070002c0b1c000b03af0002c17ec000b05570002c0d2c000b02eb0002c0bb4000b05cd0002c0f34000b05710002c145c000b04e90002c15bc000b03f50002c1694000b04010002c1024000b040f0002c104c000b04e70002c105c000b041d0002c108c000b05f70002c10bc000b05c50002c1104000b04450002c1124000b05010002c16c4000b044b0002c0e34000b03890002c004c000b03cf0002c162c000b04250002c10a4000b058d0002c1644000b05970002c1784000b041f0002c1664000b040b0002c100c000b05b50002c174c000b03f10002c1804000b04ed0002c0f1c000b03590002c19d4000b03ff0002c0ff4000b03f90002c0fdc000b03f30002c0fbc000b05830002c13fc000b05330002c0f6c000b05250002c138c000b03eb0002c0f94000b03e10002c1834000b03ed0002c0d8c000b02d30002c0b54000b02cf0002c15ec000b03cb0002c111c000b04270002c1324000b04c70002c0374000b01410002c14d4000b00a90002c0364000b00cf0002c02cc000b00050006c0f74001b05630006c121c001b00290006c02ec001b000d004dc002401370061004dc0f24013704f3004dc09d401370539004dc16ec076d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15d0009c17fc0027064f0009c0ec4002704330009c0f0c002706810278400160016000581e7800160b16000581d78001609d2000582b78001607ea000582d28001608020005820480016081e000582098001609ce0005820b80016083a0005821180016084a00058214800160b1a000582c8800160b2e000581df80016000e000582f080016083e000582cc80016081600058201800160b6a000582e98001607e2000583008001609da000581e38001606b2000582fd800160cea000581ff8001607fa000581fc8001607ee000581f9800160bee00058217800160a4a000582718001607d60005820280016081a000582998001607b6000582b8800160a2e0005827e800160886000580098001606d6) (ReplayFast.packedGroup 2 0x8f81218023e06b6008f817e8023e0376008f810a8023e0a52008f8246813ea002703af0009c13a40027056f0009c0fd4002705a50009c1004002704090009c103c002704130009c139c002704170009c1074002704230009c17dc0027042f0009c16640027040b0009c100c002705710009c145c002704fd0009c110c0027))))
def a5 : List (Nat × Nat) := [(2,0x1fe0c005b823c0dc040), (6,0x3fc1e20e407082f816e0a2), (9,0xc0037813c08002f), (38,0x3fc1e20e006002d013c091037014409e04001780a403200e), (71,0x3c41a00c905c02a41440a0048823c108028), (78,0xaa852b12d09584742360e003c415c071037014009e02f014808003e00e), (93,0x3fc1ea0f107203401680b00568288108070)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70017c174c005f03f10017c13b4005f03c70017c1694005f04010017c1024005f04130017c139c005f04170017c1074005f05970017c1784005f041f0017c004c005f00050017c0f64005f00a70017c0f3c005f058b0017c108c005f04250017c10a4005f058d0017c1644005f06010017c0d64005f05fb0017c19d4005f03ff0017c0ff4005f03f90017c0fdc005f03f30017c1494005f04e30017c0fac005f06190017c0284005f002f0047c18ac011f006d0047c19dc011f06870306401b60722006d81d7801b609d2006d82b7801b607ea006d82d2801b60802006d8204801b6081e006d8209801b609ce006d820b801b6083a006d82cb801b6083e006d81e7801b60b16006d8211801b6084a006d8214801b60b1a006d82c8801b60bee006d8217801b60b32006d8205801b60806006d8292801b609c6006d81f5801b60ae2006d828b801b609fa006d8221801b6024e006d8069801b60d3a006d8219801b6009e006d8278801b60762006d8311801b6023a006d827a8046a009f040f0027c1664009f040b0027c100c009f03bf0027c0ebc009f04e90027c15bc009f03f50027c0ea4009f06290027c150c009f055d01e2400be0142002f8207800be0b32002f8205800be0806002f830c800be0cae002f81d7800be09d2002f82b7800be07ea002f82da800be077e002f8003800be0ba6002f81f8800be09da002f81e3800be0b4a002f8200800be0812002f8209800be09ce002f820b800be083a002f82cb800be0bc2002f820f800be0026002f8002800be07b2002f8053800be0016002f81e7800be0b16002f8211800be084a002f8214800be0b1a002f82c8800be0c02002f81ac800be0bf6002f833a800be07fe002f81fe800be07f2002f81fb800be07e6002f82b8800be0a2e002f82fb800be085e002f82e2800be0882002f8222800be09fe002f8299800be07b6002f8292800be09c6002f81f5800be07ca002f81f0800be0b3e002f81ef800be07ce002f827e800be0886002f8216800be0aae002f8163800be011e002f81e5800be0126002f81d8800be09e2002f81d3800be0752002f8314800be0a86002f82e8800be078a002f82ae800be0866002f834e800be01b6002f806c800be01a6002f806b800be028e002f832c800be00de002f8033800be00da002f803b800be06d2002f804a800be06be002f822b800be0d0e002f82bb800be08ba002f8013800be0c66002f80178013e03a2004f82448013e09f6004f81ee8013e06aa004f824e8013e009e00ad82af802b6013600ad81c0802b605c602a0804dc0e5c013703cf004dc0f34013700b9004dc0514013700c3004dc185c01370197004dc06440137038d004dc0454013701190296400be0486002f81ad800be0a52002f831f800be042a002f81f1800be088e002f81ca800be005e009b828d8163a012b02c7004ac155c012b0243004ac0fbc012b0583004ac1834012b03ed004ac0d8c012b01b7004ac1884012b0381004d4024e075e009382748024e077e009380038024e0016009382078024e0b32009382058024e08060093830c8024e0cae009381638024e0bf6009382ab8024e011e009381e58024e0142009381218024e0ade009381fa8024e0b6a009382e98024e07e2009382768024e078e009382d28024e0802009382048024e0826009382738024e082e0093820e8024e0b2e009382f08024e083e009380098024e000a009381ec8024e014e009381e78024e0b16009382118024e084a009382148024e0b1a009382c88024e0c02009381ad8024e06b20093833a8024e07fe009381fe8024e07f2009381fb8024e07e6009381f78024e0b06009382998024e07b6009382928024e09c6009381f58024e07ca009381f08024e0b8e009382068024e0b9e009381dc8024e0756009381d68024e09e60093828f8024e080e009380678024e0aee009381f68024e01aa009381fd8024e038e009380ee8024e0a56009381a98024e07ba009380108024e0baa009380568024e01b2009380698024e01ae009380d28024e0d0e009383198024e08c20093804980256012a00e180598038600f600e180b38068201ab0601006ac022401ab005d006ac01ec01ab0647006ac035c01ab05d502b14033e058e00cf81218033e06b600cf81b98033e036e00cf82948033e09f600cf81028033e091600cf831f8033e042a00cf831c8033e049a00cf817b8033e059e00cf81ce8144a014300070050c002c0143040f0050c16640143040b0050c100c014306190050c090c014306570050c0ebc014304e90050c15bc014303f50050c16d4014303bf0050c174c014303f10050c13b4014303c70050c1694014304010050c1024014304130050c139c014304170050c1074014305970050c17840143041f0050c004c014300050050c0f64014300a70050c0d64014305fb0050c19d4014303ff0050c0ff4014303f90050c0fdc014303f30050c0f3c0143058b0050c108c014304250050c10a40143058d0050c1644014305250050c138c014303eb0050c0284019f03d10067c18ac019f00e90067c038c019f06030067c0ec4019f03cb0067c13c4019f02fd0067c06ec019f03a70067c150c019f02150067c0f14019f03690067c01e4019f0067003b40286070a00a1800380286001600a18207802860b3200a1820580286080600a1830c80286048600a1832b80286075e00a18274802860ade00a181fa802860b4a00a1820080286081200a182098028609ce00a1820b80286083a00a182cb80286077e00a182f080286083e00a181ad802860bf600a182ca802860aae00a1804780286079600a1806e8028601ca00a1820c80286076200a18278802860c5200a182e880286013600a182bb80286039200a18171802860a5600a1815080286093a04fa804dc155c0137008f004dc174401370243004dc0d6c013701b7004dc14a4013704fb004dc08140137048b004dc085401370639004dc0bdc013702cf004dc173401370511004dc177c01370585004dc0a640545) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9581d78025609d2009582b78025607ea00958207802560b3200958205802560806009582da80256077e00958003802560ba6009581f88025609da009581e3802560b4a00958200802560812009582098025609ce0095820b80256083a009582cb802560bc20095820f802560026009580028025607b200958053802560016009581e7802560b160095821180256084a00958214802560b1a009582c8802560c02009581ac802560bf60095833a8025607fe009581fe8025607f2009581fb8025607e6009581f7802560b06009582928025609c6009581f580256081a009583068025607da009580498025609e2009581dc802560762009582798025602de009580b580256080e00958342802560056009580418025603460095801c80256033e009580d08025608ea009580cc8163a012702c70049c0efc012705570049c0ebc012704e90049c15bc012703f50049c1694012704010049c10240127040f0049c104c012704e70049c105c0127041d0049c165c012705e10049c107c0127035b0049c1654012705990049c102c012704030049c0ea4012706290049c07fc012705f50049c023c012703cb0049c1744012700dd0049c1064012701cb0049c0c140127052b0049c0a7c0127049d027d4023e06b6008f80dc8023e05a6008f80ee8023e0a52008f80e58023e09f6008f8247818d2005f03af0017c13a4005f056f0017c0fd4005f040f0017c1664005f040b0017c100c005f05b50017c0efc005f) (ReplayFast.packedGroup 0 0x9580178025606d6))))
def a6 : List (Nat × Nat) := [(23,0xc005b823c080028), (39,0x4c81a506002d0152040), (54,0x11f07f03381800b405481b80c205e028010004000e), (71,0x3841a00c905802b41440a004c824411e084), (73,0x6941e20e106002d0150099048823c0a2040), (74,0x3841800b70478144080018), (77,0x5a82980cc06001fc0dc06c03581800bc050027810005401c00d803801800a)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x382018000e0b6a000381df8000e000e000382e98000e07e2000382768000e078e000382d28000e0802000382048000e0826000382738000e082e0003820e8000e0b2e000382f08000e083e000380098000e000a000381ec8000e014e000380058000e079e000382c58000e0846000382128000e0852000382c68000e0b22000383008000e06b2000382fd8000e0bee000382cf8000e085e000382928000e09c6000381f58000e080a000382068000e0a66000381ed8000e085a00038001800c6009200318010800c609e2003181dc800c6076200318279800c601160031804e800c6080e00318323800c6004e00318342800c60ac600318041800c601ae0031801c800c60192003180188012e015e058e8010c0d7c004305770010c0b1c004305570010c0dac004304290010c1634004305910010c18040043035b0010c14cc004303db0010c13a40043056f0010c0fd4004305250010c138c004303eb0010c0f94004303e10010c15c4004305170010c13f4004304430010c10f4004303a90010c18a4004306810010c07fc004305f50010c10cc004301c70010c10e40043069d0010c14ac004301dd0010c0334004303dd0010c0d4c0043061d0010c012c00430021002dc0df400b700ad002dc000400b705e5002dc0dec00b700b1002dc02bc00b70435002dc109c00b702f5002dc0b340525004981d78012609d2004982b78012607ea004982d28012608020049820480126081e004982098012609ce0049820b80126083a00498211801260bee004982cf80126085a0049800180126005e004982cc80126081600498201801260b6a004981df80126000e004982e98012607e20049827680126078e004982cb801260bc20049820f801260026004980028012607b200498053801260016004981e7801260b1600498212801260852004982c6801260b22004983008012606b2004982fd801260cea004981ff8012607fa004981fc8012607ee004981f98012606e6004982928012609c6004981f580126080a00498206801260a66004981ed801260c1a004980248016e09e2005b81dc8016e0762005b82798016e0116005b804e8016e080e005b82318016e0d0a005b80418016e01ae005b8239818ca009303af0024c13a40093056f0024c0fd40093040f0024c1664009305fb0024c19d4009303ff0024c0ff4009303f90024c0fdc009303f30024c0fbc009305830024c0fb40093060d0024c1694009304010024c1024009304130024c139c009304170024c1074009304230024c17dc0093059f0024c10b4009300030024c002c009300070024c0b1c009303bf0024c155c0093002f0024c0dac0093040b0024c100c009305b50024c174c009303f10024c13b4009303c70024c165c009305e10024c107c009300130024c0014009303d90024c029c009303cf0024c162c009304250024c10a40093058d0024c1644009306010024c0d64009303730024c10bc009305330024c0f6c009303df0024c1494009304e30024c0fac009303e70024c15c4009305170024c13f4009304430024c0e9c009303a90024c18a4009305cf0024c184c009306810024c012400b701ff002dc17d400b70433002dc023c00b7069d002dc0f2c00b705d1002dc036c00b700d9002dc034c00b700d7002dc042400b70135002dc19dc00b7067f002dc118c00b7046b002dc11a400b70051002dc016400b70057002dc18cc00b70077002dc016c00c703550031c124400c7049d0031c158c00c700250031c163c00c700630032c0e0400cb0305014f4018e0716006381b68018e075e006382b78018e079a0063805b8018e020e006380618018e0332006382418018e0326006381cc8018e00ca006380a88053a00b7035d002dc15c400b70517002dc13f400b70443002dc13a400b704fb002dc0f8c00b70351002dc018c00b7055b002dc0e4c00b700ab002dc04c400b7018d002dc02cc00b70189002dc116400b70389002dc04140201000380178000e06d6000381d78000e09d2000382b78000e07ea000382078000e0b32000382058000e0806000382da8000e077e000380038000e0ba6000381f88000e09da000381e38000e0b4a000382008000e0812000382098000e09ce0003820b8000e083a000382cb8000e0bc20003820f8000e0026000380028000e07b2000380538000e0016000381e78000e0b16000382118000e084a000382148000e0b1a000382c88000e0c02000381ac8000e0bf6000382928000e09c6000381f58000e081a0003804a8000e0142000382788000e0772000381d88000e09e6000380b78000e02d2000382038000e0c8e000383428000e0ac6000380428000e0c06000380258000e0006005b822f8016a014303bf0050c0d7c014305770050c0b1c014305570050c0dac014303af0050c13a40143056f0050c0fd4014305a50050c1004014304090050c103c014304130050c139c014304170050c1074014305970050c107c014300130050c0f3c0143058b0050c108c014304250050c10a40143058d0050c1644014306010050c0d6c014305330050c0f6c014305990050c102c014304030050c1494014304e30050c0fac014303e50050c0f84014305f70050c10bc014305710050c145c014304fd0050c110c0143043d0050c0ea4014306290050c1a04014301ff0050c17d4014304330050c071c014304390050c07740143052b0050c0d4c014303dd0050c18740143004b0050c00840143037d0050c02b4014305e50050c0284017300cd005cc00040173037b005cc02c4017300af005cc10d401730427005cc0bd4017302cd0149402b6058e00ad81828186a0143037d0050c0ebc014304e90050c15bc014303f50050c1694014304010050c10240143040f0050c104c014304e70050c105c0143041d0050c165c0143041f0050c0f3c0143058b0050c108c014304250050c1644014303bf0050c0f34014305e50050c0304014300c70050c0dec014300b10050c02bc014304350050c109c014302f50050c0b340525) (ReplayFast.packedGroup 4 0x30000c18ac0003060d0000c19dc000301330000c034c000300450000c00fc000303630000c0fbc000305830000c0fb4000306030000c0e440003002f0000c0dac0003000b0000c0d6c000303730000c17dc0003042f0000c14cc000303db0000c0f7c000303e70000c1654000305710000c145c000304fd0000c110c0003043d0000c0e14000300e90000c037c000300e30000c0ec4000304190000c0f2c000304f10000c06e4000303a70000c0ea4000306290000c184c000306810000c07fc000305f50000c10cc000301cb0000c0c14000304390000c17f4000301dd0000c0144000300590000c015c000304ab0000c1294000304ad0000c01dc0003036d0000c08bc000300310000c158c000303e30000c0d440003049d0000c0a740003038d0000c0124000300c70000c0004004b04850012c00940097055b0025c163c009703930025c04c40097038b0025c14840097039d0025c161c0097024d0025c099404f9004981bd801260162004981488012605ea04348018c0ddc006303630018c0ebc006305710018c145c006304e90018c15bc006303f50018c1694006304010018c10240063040f0018c104c006304e70018c105c0063041d0018c108c006305f70018c10bc006305c50018c1104006304450018c1124006305010018c00a4006300610018c1154006303c90018c00d4006302650018c044c0895000380178000e075e000382748000e0ade000381fa8000e081e000382cc8000e0816))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4090000c104c000304e70000c105c0003041d0000c108c000304250000c0d64000303bf0000c001c000305d30000c0fc4000304ed0000c0f1c000305970000c17840003041f0000c004c000300050000c0f64000300a70000c10a40003058d0000c1644000306010000c17ec000306750000c0ffc000303fd0000c0fe4000303f70000c0fcc0003) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3af0000c13a40003056f0000c0fd40003040f0000c16640003040b0000c100c000305b50000c1494000304e30000c0fac000303cf0000c162c000305a50000c10040003) (ReplayFast.packedGroup 0 0x3))))))
def a7 : List (Nat × Nat) := [(0,0x1800b70478144080018), (1,0xc005b823c0c0040), (16,0x1c0cd8e6220e006941e20e106702d0122084037014009e02f014807c03200e), (24,0x8e030017a0ad030810005e02b010007c03a00b), (80,0x34a0f107083381800b4048814408002f014807c03200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f815780a8a004b03af0012c13a4004b056f0012c0fd4004b040f0012c1664004b05fb0012c19d4004b03ff0012c0ff4004b03f90012c0fdc004b03f30012c1834004b03b30012c13c4004b05430012c0f14004b040b0012c100c004b05250012c138c004b05810012c0fa4004b000f0012c1a4c004b05a90012c15c4004b05170012c13f4004b04430012c1694004b04010012c1024004b04130012c139c004b04170012c1074004b04230012c17dc004b042f0012c013c004b04330012c10dc004b043f0012c10f4004b04390012c18a4004b03a90012c0fbc004b05830012c0fb4004b02570012c0004004b03cf0012c162c004b04250012c0fac004b05b50012c0efc004b03650012c1a7c004b001b0012c010c004b00810012c05f4004b000b0012c0f1c004b05490012c080c004b00250017c0f64005f057d0017c19dc005f03790017c0294005f02350017c08cc005f03c90017c0844005f021d0017c087c005f04fb0017c1444005f03510017c07a4005f028b00d940096081e002582cc8009608160025820180096075e00258274800960ade002581fa80096076600258278800960c52002581e98009604f2002583448009600d2002581d280096086a00258019805ca001705a90005c0ebc001705710005c145c001704e90005c15bc001703f50005c1694001704010005c10240017040f0005c104c001704e70005c105c0017041d0005c108c001705f70005c10bc001705c50005c1104001704450005c11240017044d0005c140c001705990005c102c001704030005c1494001704e30005c0fac001704fd0005c110c0017036f0005c1964001700a70005c113c00170545033c4001e075e000782748001e0ade000781fa8001e0b4a000782008001e0812000782078001e0826000782738001e082e0007820e8001e0b2e0007820f8001e0b52000782118001e0bee000782178001e0bf6000782cc8001e0816000782018001e0c32000781d98001e09e2000780278001e0866000782a18001e078a000783148001e07a60007833a8001e07fe000781fe8001e07f2000781fb8001e07e6000781f78001e0b06000781f68001e04ae000783068001e06c6000780008001e0ae20007828b8001e0b8a000782208001e088a0007827f8001e079e000782c58001e084a000782928001e09c6000781f58001e0b2a000782da8001e0b26000781df8001e09fa000782218001e070a000783088001e0a8a000782a48001e07b2000781e38001e0112000780018001e06b6000780db8001e0aae000780f18001e06ae000780028001e0782000780f38001e03f2000783368001e0c72000780fb8001e0c4e000782498001e0796000782e88001e059e000781bc8001e088e000780e68001e01da0007805a8001e0b0a0007832c8001e0352000782e68001e052a000780c18001e02f2000781cc80a8a000b01b70002c0224000b02570002c1644000b03650002c15f4000b00a70002c1964000b00830002c068c000b06770002c118c000b06330002c0d74000b06390002c189c000b02cf0002c111c000b04270002c06a4000b018b00cf4000e081e000382cc8000e0816000382018000e0c32000381d98000e09e2000382a18000e078a000381e98000e075e000382748000e0ade000381fa8000e0c52000382d28000e0802000382048000e0826000382738000e082e0003820e8000e0b2e0003820f8000e0b2a000382d48000e077e000382c98000e0c22000382a48000e078e000380448000e0a8a000381c28000e0a4a000382718000e0b02000381f48000e048a000380778000e01ea0003820c8000e0796000380de8000e0bd6000381878000e052e000382698000e09b2000381568000e050a000381408000e09f6000382c28000e07160003816d8000e05b20003824980a72000303af0000c13a40003056f0000c0fd40003040f0000c1664000305fb0000c19d4000303ff0000c0ff4000303f90000c0fdc000303f30000c0f3c0003058b0000c1694000304010000c1024000304130000c139c000304170000c1074000304230000c1094000304290000c1634000305910000c17dc0003042f0000c102c000304030000c1494000304e30000c0fac000305970000c1654000305b50000c10140003040d0000c0efc000305330000c0f6c000305710000c145c000304fd0000c110c000303590000c001c000304ed0000c174c000305e10000c0f1c000303f10000c107c000306010000c002c000300130000c0014000303d90000c029c0003002f0000c000c0003062b0000c180c000300010012c0d7c004b064d0012c1a1c004b05770012c034c004b0025001fc0274007f069d001fc0ec4007f0433001fc1a0409e1002581b58009609d2002582768009606b6002581ac800960ade002581fa800960a4a002582718009607d6002582b8800960a2e0025827e800960886002580748009601be002581d880096083200258278800960392002581d4800960c5200258309800960d02002580ff800960bea0025821980096060a002582fe8009600a20025803b8009606da002581178009609720025825a80096053a0025829580096093a04fa8000c0ebc000304e90000c15bc000303f50000c103c000305990000c17ec000306750000c0ffc000303fd0000c0fe4000303f70000c0fcc0003040b0000c100c000305b50000c0efc000300070000c174c000303f10000c000c0003062b0000c00bc000304ed0000c0f1c000305a50000c1004000304090000c104c000304e70000c105c0003041d0000c165c000305e10000c107c000300130000c0014000303d90000c029c0003000b0000c0f3c0003058b0000c108c000304250000c10a40003058d0000c1644000306010000c0d64000305f70000c10bc000305250000c138c000303eb0000c10140003040d0000c14cc000303db0000c15c4000305170000c13f4000304430000c1834000306770000c034c000300010012c0274004b069d0012c0ec4004b04330012c1a0409e1) (ReplayFast.packedGroup 3 0x2582fb80096085e002582fd8009607660025827880096009e0025821980096086e0025821f800960a86002581e2800960b3200258205800960806002583148009607a60025833a8009607fe002581fe8009607f2002581fb8009607e6002581f7800960b06002581f68009604ae00258306800960002002582928009609c6002582c08009607d6002582ca80096081a002581df8009607d20025834980096001e00258012800be0782002f80f3800be0aca002f8336800be03ee002f82e8800be06f2002f813b800be04e6002f81e3800be080e002f832c800be0132002f802e800be010e002f803a800be0732002f80a4800be0296002f80a6800be0876002f81eb800be0832002f814b800be05c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e70017c105c005f041d0017c108c005f05f70017c10bc005f05c50017c1104005f04450017c13fc005f066d0017c189c005f03cb0017c04ec088d002582d480096075e002582b8800960a2e0025827e80096088600258274800960ade002581fa800960b4a00258200800960812002582078009608260025827380096082e0025820e800960846) (ReplayFast.packedGroup 1 0x17c0ebc005f05710017c145c005f04e90017c15bc005f03f50017c1694005f04010017c1024005f040f0017c104c005f))))
def a8 : List (Nat × Nat) := [(0,0x6002dc11e040), (1,0x7803841800b804c824011c06e0288138080028), (2,0xe8471936395504f021e07f038416e0ae054828013209103f81c40dc02f016807c03a00e), (3,0x3c01c20c005b81b80a204e02000a003000e), (5,0xe3212e072038419e0c005b81b808003001780b403e00e), (18,0x78038419e0c005b82a412006e028010003000e), (23,0x7083001700a9050026412c08803881a4080018)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55b0022c11e400f9003f81b7800fe01ee003f81c8800fe0766003f8278800fe074e003f81d7800fe09d2003f82a2800fe0bd6003f8311800fe086a003f8277800fe02e6003f823c800fe00d6007c8012c0aa4004b02a70012c1284004b04cd0012c13ec004b028902c24001e075e000782b88001e0a2e0007827e8001e0886000782748001e0ade000781fa8001e081e000782cc8001e0816000782018001e0a4a000782718001e07d6000782b68001e06de000783498001e0cb2000781bc8001e07a60007807b8001e0766000782788001e0c52000781d38001e0b4a000782008001e0812000782098001e09ce0007820b8001e083a000782118001e0bee000782178001e0b8a000782208001e088a000782248001e089a000782818001e080a000782068001e0c5a000780538001e0a72000782278001e01a2000782bf8001e0a8a000783448001e074a000782778001e0292000780358001e0ab60007823c801f2000703af0001c13a40007056f0001c0fd4000705a50001c1004000704090001c103c000704130001c139c000704170001c1074000705970001c107c000705710001c145c000704fd0001c110c000704230001c17dc0007042f0001c17ec000705990001c102c000704030001c1864000703b30001c13c40007004f0001c10cc000704370001c10fc0007043d0001c10e4000705430001c0f14000706290001c0ea4000703a70001c0f4c000706750001c0ffc000703fd0001c0fe4000703f70001c0fcc000703ef0001c160c000703ed0001c1834000700010001c1714000704410001c1114000704490001c1134000705030001c1404000704ff0001c167c000705250001c138c000705810001c1654000705930001c0efc0007042d0001c16a4000700030003c0e6c000f05e90003c153c000f06110003c0f1c000f044f0003c080c000f02790003c1a24000f03490003c0d14000f02350003c08cc000f03a50003c111c000f044b0003c0dc4000f02110003c084c000f023d0003c0db4000f014b0003c027c000f03e90003c003c000f00750003c0604000f01710003c04ec000f05470003c0f2c000f02b50003c0b4c000f028301484000e075e000382748000e0ade000381fa8000e0b4a000382008000e0812000382078000e0826000382738000e082e0003820e8000e0b2e0003820f8000e0846000382fb8000e0b3e000382168000e0b52000382cc8000e0816000382018000e0c32000381d98000e09e2000382a18000e078a000383148000e07a6000382fd8000e0cea000381ff8000e07fa000381fc8000e07ee000381f98000e07de000382c18000e07da0003812b8000e0c1a000381b18000e0002000382928000e09c6000382c08000e07d6000382068000e077e000380038000e00060025800b800960782002580f3800960aca002580fc800960cda002580fb800960ba20025813b8009604e6002581e380096080e00258044800960ada0025804c8009600ba002581f4800960576002580db800960c720025801f8009603c600258167800960302002581ab800960926002582c28009600ea002580e680096099200258266800960732002580a680a8a002f0001000bc0ebc002f05fb000bc13a4002f056f000bc0fd4002f040f000bc1664002f040b000bc100c002f0525000bc138c002f0581000bc0fac002f03bf000bc15ac002f0015000bc0fa4002f03c7000bc0aec002f01b7000bc155c002f023d00ef4000e075e000382748000e0ade000381fa8000e0b4a000382008000e0812000382078000e0826000382738000e082e0003820e8000e0b2e0003820f8000e0b52000382cc8000e0816000382018000e0c32000381d98000e09e2000382a18000e0c52000381d48000e07a6000382fd8000e0cea000381ff8000e07fa000381fc8000e07ee000381f98000e07de000382c18000e07da0003812b8000e0c1a000381b18000e0002000382b88000e0a2e000382118000e0bee000382178000e0b8a000382208000e088a0003827f8000e0a4a000382718000e07d6000382ca8000e0b26000381df8000e070a000383088000e0006001782a28005e0a92001781ad8005e036e001782ab8005e07b2001781e38005e03be001780f18005e041a001781ab8005e002a001781e08005e03ce001780fc8005e0cda0017831c8005e03ee001783138005e0926001781e58005e0ba2001781398005e088e0017827d8005e039a0017827b8005e01da001780d48005e06a2001782e68005e052a001782e18005e069e001780d98005e0546001781458005e0606030e800ac0054002f001702b14001e075e000782748001e0ade000781fa8001e0b4a000782008001e0812000782078001e0826000782738001e082e0007820e8001e0b2e0007820f8001e0846000782fb8001e0b3e000782168001e0b52000782178001e0bf6000782cc8001e0816000782018001e0c32000781d98001e09e2000780278001e0866000782a18001e078a000783148001e0cea000781ff8001e07fa000781fc8001e07ee000781f98001e07de000782c18001e07da000780008001e0a4a000782718001e07d6000781df8001e0ae20007828b8001e09fa000782218001e000e002580128011606b60045815d80116036e004582ab8011603be004581b880116047a004581e380116007e004580c18011600160045832c801160782004581bc8011603ce01f6801fc0d6c007f03af001fc17ec007f03bf001fc13a4007f056f001fc0fd4007f05a5001fc1004007f0409001fc103c007f0413001fc139c007f0417001fc1074007f0423001fc17dc007f059f001fc10b4007f0557001fc0004007f0599001fc19d4007f03ff001fc0ff4007f03f9001fc0fdc007f03f3001fc0fbc007f0583001fc0fb4007f01b7001fc077c007f0371001fc078c007f03b3001fc13c4007f0543001fc0f14007f03d3001fc095c007f001f001fc00bc007f01e9001fc129c007f04fb001fc0bac007f01c5001fc0e94007f03cd001fc053402e9) (ReplayFast.packedGroup 3 0x3f8201800fe0a4a003f8271800fe0b02003f81f4800fe01ee003f8349800fe0722003f82b8800fe0a2e003f827e800fe0886003f821e800fe0b4a003f8200800fe0812003f8209800fe09ce003f820b800fe083a003f8211800fe0bee003f8217800fe0bf6003f830c800fe0766003f8278800fe009e003f8219800fe0872003f82a1800fe078a003f8314800fe04ae003f8000800fe07d6003f81b7800fe0ada003f8122800fe0036003f8040800fe02fa003f832c800fe06f2003f8003800fe0782003f82d1800fe03ce003f80fb800fe0952003f801f80126008a004981d2801260d1206228022c0dbc008b00f70022c0ecc008b04f10022c0e9c008b04ef0022c05cc008b01490022c01ac008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4090024c104c009304e70024c105c0093041d0024c108c009304250024c10a40093058d0024c15fc009306890024c0234009303a50024c14440093011d0024c087c009304e10024c137c009302210024c0e340093010f0024c119c009304b30024c0b640855003f81e9800fe075e003f8274800fe0ade003f81fa800fe081e003f82cc800fe0816) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x40b0024c100c009303af0024c13a40093056f0024c0fd4009303b30024c13c4009306290024c1524009303910024c0d8c009303cf0024c162c009305a50024c10040093) (ReplayFast.packedGroup 0 0x93017d0024c04940093040f0024c16640093))))))
def a9 : List (Nat × Nat) := [(1,0x78030016e0600270100050018), (3,0xe3217009703c019e0c005b81b80c204001780b403e011), (10,0x2aa00bc03e00f), (11,0xe1067830016e0a904c810003e00f), (18,0xee06f034019e0a204d823810804e), (31,0xf0067830016e09904801b80c204001780a004000c), (34,0xe847190b804b81e008003881b80c203001780b402200e), (36,0x4441fe0f0074033c1800be05c02dc15e0ab053027813206e03081780a004001800b404001d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58b0029c109400a7040b0029c100c00a705250029c138c00a703eb0029c103400a703bf0029c15c400a705170029c13f400a704430029c0dbc00a700890029c014c00af0015002bc0f0400af05a3002bc079c00af01fb002bc18e400af01f9002bc07dc00af0389002bc0d8400af0379002bc09cc00af027b002bc101c00af03d9002bc188c00af0099002bc017400af05b9002bc015c00b30059002dc046c00b7012b002dc04b400b701a7002dc01fc00b70097002dc067c00b7047d002dc065c0abd005980448016606de005981c88016608d60059823480166024600598094801660256005980d38016600ea0059803f80166033e005980a48016608fa055a802bc0d6c00af03b3002bc13c400af03a9002bc0f4c00af03bf002bc0ebc00af04e9002bc0e1400af00f1002bc078c00af01df002bc0f2c00af0493002bc083400af04fb002bc0d440aa5005381e28014e07a6005380448014e06de005381c88014e075e005382748014e0ade005381fa8014e0b4a005382008014e0812005382078014e0826005382738014e082e0053820e8014e0b2e0053820f8014e0b32005382fd8014e0cea005381ff8014e07fa005381fc8014e07ee005381f98014e07de005382c18014e07da005383068014e0002005381e78014e0b16005382118014e084a005382058014e0806005382928014e09c6005381f58014e081a005382b88014e0a2e0053827e8014e0886005380298015e0782005782d18015e03ce005780fd8015e03ee005781bc8015e04e60057813d8015e0cb2005782038015e07b2005783118015e0346005782dc8015e033e005780d08015e0332005780cb8015e0b1e005780c68156a00a703c50029c0f4c00a700890029c0ebc00a704e90029c15bc00a703f50029c169400a704010029c102400a7040f0029c104c00a704e70029c105c00a7041d0029c165c00a7041f0029c166400a7040b0029c100c00a703b30029c13c400a706290029c000400a705fb0029c19d400a703ff0029c0ff400a703f90029c0fdc00a703f30029c15c400a705170029c108c00a705f70029c10bc00a705c50029c110400a704450029c112400a7044d0029c140c00a703cf0029c162c00a704250029c149400a704e30029c0fac00a705950029c16d400a705930029c101400a7040d0029c0efc00a704fd0029c110c00a703650029c18ac00a7067b0029c012400a703790029c18b400a700a70029c14e400a7044f0029c15fc00a705450029c1a2400a706110029c0e9400a70053002bc0f2c00af02b7002bc0aa400af05e301534014e078a005381d98014e09e2005381d48014e07a6005381d78014e0bf6005382748014e0ade005381fa8014e0b4a005382008014e0812005382078014e0826005382738014e082e0053820e8014e0846005382fb8014e085e005381e78014e0b16005382128014e077e005382b88014e0a2e0053827e8014e0886005380288014e0252005380c38014e00a6005780ba8015e0272005780a48157a00a303910028c047400a3011b0028c043c00a300f902c74012606de0049832c8012601060676801fc000c007f0391001fc0ebc007f04e9001fc15bc007f03f5001fc1694007f0401001fc1024007f040f001fc104c007f04e7001fc105c007f041d001fc165c007f041f001fc1664007f040b001fc100c007f0619001fc0ecc007f04f1001fc150c007f03c5001fc18a4007f03d3001fc17ec007f0675001fc0ffc007f03fd001fc0fe4007f03f7001fc0fcc007f03ef001fc160c007f03ed001fc095c007f060d001fc0d8c007f0001001fc0dcc007f0525001fc138c007f0581001fc0fac007f03bf001fc0fa4007f000f001fc011c007f00f7001fc00fc009303c70024c1524009302030024c012400a3056b0028c0f0400a305a30028c079c00a302770028c07d400a301f70028c094c00a302330028c009400a3049f0028c12a400a3025f0028c0db400a304fb0028c073c00a302230028c13dc00a303510028c138400a304d70028c132400a301b30028c0a3400a305d10028c0b2400970381014d40126078e0049810180126081e004982cc8012608160049820180126075e00498274801260ade004981fa80126076600498278801260c52004982d2801260802004982048012608260049827380126082e0049820e801260b2e0049820f801260a92004981e9801260a4a00498271801260b02004981f48012601ee004982fd801260cea004981ff8012607fa004981fc8012607ee004981f9801260c1a00498023801260a86004981e280126001e00498349801260722004981f7801260b06004981f68012604ae004981b1801260002004981b980126081a004981df8012600360049801b801260092004b81e08012e0b46004b80f38012e04ee004b80fa8012e03ee004b81298012e0466004b81b08012e004a004b824f8012e0952004b812f8012e06da004b827d8012e039e004b81118012e080e004b827b8012e06a2004b82708012e09ae004b804c8012e0992004b80d98012e006a004b81468012e0222004b82e88012e053602c88024c05f4009300430024c0f1c009302030024c103c009305990024c102c009304030024c0ebc009304e90024c15bc009303f50024c0ecc009304f10024c18a4009305490024c0f4c009300f70024c17ec009306750024c0ffc009303fd0024c0fe4009303f70024c0fcc0093060d0024c011c009306930024c0e44009305710024c145c009304fd0024c110c009305a50024c1004009304090024c104c009304e70024c105c0093041d0024c108c009305f70024c10bc0093004f0024c10cc009304370024c10fc009305430024c0f14009303a90024c0fbc009305830024c0fb4009302570024c0004009303cf0024c162c009304250024c1494009304e30024c0fac009305b50024c0d940093067b0024c19dc009303790024c08d4009302330024c084c009300490025c0f64009706230025c0294009704ef0025c0f24009701490025c087c0875) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3b820f800ee0b32003b8205800ee0806003b830c800ee0766003b8278800ee0a86003b81e2800ee0c52003b81e9800ee0bf6003b833a800ee07fe003b81fe800ee07f2003b81fb800ee07e6003b81f7800ee0b06003b81f6800ee04ae003b8306800ee0002003b81e7800ee0b16003b8211800ee084a003b82da800ee081a003b8208800ee09ca003b820a800ee0836003b8210800ee0ae2003b828b800ee007e003b80db800ee00a6003b81e3800ee0a92003b8101800ee047a003b8312800ee046e003b810a800ee06f2003b813b800ee04f2003b8138800ee072a003b81f8800ee0c12003b8311800ee080e003b8315800ee0056003b802b800ee00b2003b80c3800ee02fe003b808d800ee023a003b801d8016e021e005b82388163a00b303b3002cc13c400b303a7002cc05cc00b3006f00bd4015e06b6005781df8015e075e005782748015e070a005780788015e03be005780f08015e0796005782528015e092a0057827d8015e06a205528029c0ebc00a704e90029c15bc00a703f50029c103c00a705990029c17ec00a706750029c0ffc00a703fd0029c0fe400a703f70029c0fcc00a703ef0029c160c00a703ed0029c06dc00a703910029c169400a704010029c102400a704130029c139c00a704170029c107400a705970029c107c00a704230029c17dc00a7042f0029c0ecc00a704f10029c013c00a704330029c150c00a703c50029c0ea400a703d30029c183400a700010029c0f3c00a7) (ReplayFast.packedGroup 1 0xee0006003b81c8800ee075e003b8274800ee0ade003b81fa800ee0b4a003b8200800ee0812003b8207800ee0826003b8273800ee082e003b820e800ee0b2e))))
def a10 : List (Nat × Nat) := [(29,0x78030016e06e0270100050018), (36,0x1d08e326c72aa087813c06e02f00f806002f016808003a00e), (37,0x1d80dc066832818808c), (40,0x6c70b002000c205e028012404001d), (44,0xb803c010007103701a00a002d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5821680016000a002f81e3800be0406002f801d800be06ca002f82e5800be0c02002f8017800e606b6003980db800e60aae0039811e800e603be003980f2800e6042a003981c2800e6057e00398161800e606ae003980e6800e6072a0039834e800e6092a00398069800e6046e0039827c800e60bd6003981bc800e605fe0039833b800e60bde00398231800e606ba0038801dc0004007703af001dc17ec007703bf001dc0f04007701e7001dc169c00770565001dc09dc03ed002f81d7800be09d2002f82b7800be07ea002f8207800be0b32002f8205800be0806002f8292800be09c6002f82c0800be07d2002f8349800be077e002f8299800be07b6002f81f5800be0ac2002f81c1800be0cea002f81ff800be07fa002f81fc800be07ee002f81f9800be079e002f82c5800be0b4a002f8200800be0812002f8209800be09ce002f820b800be083a002f8211800be084a002f8214800be0b1a002f82c8800be0c02002f834f81a42000b03af0002c13a4000b056f0002c0fd4000b05a50002c1004000b04090002c103c000b04130002c139c000b04170002c1074000b04230002c17dc000b059f0002c10b4000b05710002c145c000b04fd0002c110c000b042f0002c17ec000b03b30002c13c4000b004f0002c10cc000b03d30002c1a3c000b05430002c0f14000b05990002c19d4000b03ff0002c0ff4000b03f90002c0fdc000b03f30002c0fbc000b05830002c0fb4000b02570002c0004000b040b0002c100c000b05250002c138c000b03eb0002c0efc000b036f0002c0224000b05ed0002c0014005f003b0017c06dc005f05570017c00f4005f03c10017c079c005f05a70017c07dc005f002f001fc0de4007f001f001fc060c0cb1003d81d7800f60bf6003d81df800f609d2003d82b7800f607ea003d82d2800f60802003d8204800f6081e003d8209800f609ce003d820b800f6083a003d8211800f60bee003d82cf800f6085a003d82ab800f60b32003d8205800f60806003d8292800f609c6003d81f5800f60bda003d81d9800f609e2003d82a1800f6078a003d81e9800f60112003d81b7800f60ae2003d828b800f609fa003d8221800f6085e003d8027800f60866003d8347800f60706003d821e800f60872003d812b800f60b8a003d8220800f6088a003d8224800f6089a003d8281800f6079e003d82c5800f6084a003d8214800f60b1a003d82c8800f60c02003d834e800f601ae003d80c2800f60cb2003d81bc800f6014e003d8227800f60af2003d800f800f6072a003d8019800f6086a003d810380232007703af001dc13a40077056f001dc0fd40077040f001dc16640077040b001dc100c00770525001dc138c007703eb001dc17b40077036f001dc0e0c007705fb001dc19d4007703ff001dc0ff4007703f9001dc0fdc007703f3001dc0fbc00770583001dc0fb400770257001dc183400770001001dc0efc0077003b001ec0f04007b01e7001ec169c007b0565001ec19c4007b027b00fb400ee075e003b8274800ee0ade003b81fa800ee081e003b82cc800ee0816003b8201800ee0a4a003b8271800ee0b02003b81f4800ee07d6003b82f6800ee0766003b8278800ee0a86003b81e2800ee07a6003b8044800ee0706003b833a800ee07fe003b81fe800ee07f2003b81fb800ee07e6003b81e7800ee0b16003b82d2800ee0802003b8204800ee0826003b8273800ee082e003b820e800ee0846003b8212800ee0852003b82c6800ee0b22003b8300800ee0d3e06908002c0ebc000b04e90002c15bc000b03f50002c103c000b05990002c102c000b04030002c1494000b04e30002c0fac000b05ed0002c0dbc000b05710002c145c000b04fd0002c110c000b068f0002c17ec000b06750002c0ffc000b03fd0002c0fe4000b03f70002c0fcc000b03ef0002c160c000b03ed0002c095c000b060d0002c1694000b04010002c1024000b04130002c139c000b04170002c1074000b04230002c17dc000b042f0002c1714000b04410002c1114000b04ff0002c0f3c000b058b0002c1094000b05810002c16d4000b03bf0002c03ac000b00e50002c0fa4000b03cb0002c155c000b06730002c19b4000b03d90002c079c000b000501f84000e075e000382b88000e0a2e0003827e8000e0886000382748000e0ade000381fa8000e0b4a000382008000e0812000382078000e0826000382738000e082e0003820e8000e0846000382fb8000e085e000382fd8000e0b32000382058000e08060003830c8000e0766000382788000e009e000382198000e086e0003821f8000e087a0003821c8000e0a86000381e28000e0c52000381d48000e074e000381e98000e0cea000381ff8000e07fa000381fc8000e07ee000381f98000e07de000382c18000e07da0003812b8000e0c1a000381b18000e0002000381b98000e0b8a000382208000e088a000382248000e089a000382818000e0a4a000382718000e0b02000382cb8000e0b2a000382c98000e081a000381df8000e083e00038001800ee0722003b801d800f60736003d82f4800f60a9e003d81e3800f6089e003d8101800f604f2003d82bf800f60d12003d811a800f60466003d8308800f6074a003d81b8800f60422003d811e800f606da003d81f4800f6001e003d801e800fe0782003f80f3800fe03ea003f8320800fe049a003f8129800fe093e003f827b800fe080e003f8192800fe067a003f8287800fe0446003f8264800fe0132003f81a6800fe09ae003f8137800fe0742003f819c800fe077a0572801ec0ebc007b04e9001ec15bc007b03f5001ec103c007b0599001ec102c007b0403001ec1494007b04e3001ec1604007b03e9001ec011c007b0391001ec0f3c007b058b001ec1694007b0401001ec1024007b0413001ec139c007b0417001ec1074007b0423001ec1094007b03eb001ec0d94007b056b001ec19ec007b051d001ec006c007b0125001ec010c007b011b001ec0474007b0389001ec119c007b01ed001ec0d740079) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3db0017c0fa4005f05610017c1a4c005f0047034840016075e000582b8800160a2e0005827e80016088600058274800160ade000581fa800160b4a00058200800160812000582078001608260005827380016082e0005820e800160846000582fb80016085e000582fd800160b32000582058001608060005830c8001607660005827880016009e000582198001607a600058001800160d1e000581c1800160a8600058314800160cea000581ff8001607fa000581fc8001607ee000581f98001607de000582c18001607da0005812b800160c1a000581b1800160002000581e7800160b1600058212800160852000582c6800160b22000582cf800160a4a000582718001607d6000582da80016077e) (ReplayFast.packedGroup 2 0x17c0f3c005f058b0017c0ebc005f04e90017c15bc005f03f50017c1694005f04010017c1024005f040f0017c104c005f04e70017c105c005f041d0017c108c005f04250017c16dc005f03830017c1664005f040b0017c100c005f05250017c138c005f05810017c0fac005f03bf0017c14cc005f))))
def a11 : List (Nat × Nat) := [(1,0x3c01800b70270100050018), (2,0x3c01800b70300100050018), (23,0xf006002d0152090030813c08001d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb820e8002e0b2e000b820f8002e0846000b82fb8002e0b3e000b82168002e002e000b80018002e0572000b82d48002e06ca000b83068002e0002000b82b88002e0a2e000b82178002e0b8a000b82208002e088a000b82248002e089a000b82818002e079e000b82c58002e084a000b82928002e09c6000b82c08002e07d6000b82e38002e081a000b81f48002e0c86000b8005800be0736002f8322800be0552002f8153800be089e002f81a5800be0c1e002f8029800be095a002f81bc800be04aa002f813a800be05e2002f81a0800be080e002f8262800be073e002f826e800be0b0a002f828a800be050e002f819b800be0a22002f817c800be0642002f818f800be0482002f832f80f12001703af0005c13a40017056f0005c0fd40017040f0005c16640017040b0005c100c001705c70005c1864001705250005c138c001705810005c0fa4001706430005c17ec001706750005c0ffc001703fd0005c0fe4001703f70005c0fcc0017069f0005c0fbc001705830005c0fb4001705a50005c1004001704090005c104c001704e70005c105c0017041d0005c165c0017041f0005c108c001705f70005c167c0017042d0005c005c001700030005c18340017042f0005c00bc0017003d0005c0ec4001704f10005c18a4001705430005c013c001703c50005c10cc0017000f0005c002c00af0081000d400f6075e003d8274800f60ade003d81fa800f6081e003d82cc800f60816003d8201800f60b8e003d830c800f60a4a003d8271800f60b02003d81f4800f60c86003d81b7800f60bf6003d833a800f607fe003d81fe800f607f2003d81fb800f607e6003d81f7800f60b06003d81f6800f60b4a003d8200800f60812003d8209800f609ce003d820b800f6083a003d82cb800f6083e003d8211800f60bee003d82cf800f6085a003d800b800f606ca003d8001800f60c1a003d8000800f6079e003d82c5800f6084a003d81f5800f60b6a003d8202800f6081a003d82e7800f60772003d81d5800f6075a003d8279800f60c5a003d8203800f60cbe003d81fd800f60482003d801e8015e00a6005781ec8015e0afa06628029c0ae400a705a90029c0c2400a7034b0029c0aa400a705af0153400f60572003d82d4800f604ae003d81d7800f609d2003d828f800f60492003d8125800f60746003d8184800f60696003d8307800f60552003d81a0800f60952003d826e800f6042a003d810b800f60402003d817b81442005f03af0017c13a4005f056f0017c0fd4005f040f0017c1664005f040b0017c100c005f05c70017c1494005f04e30017c1604005f03e90017c190c005f036f0017c005c005f05a90017c0d94005f00010017c17ec005f002f001ec00f400a703b10029c13c400a706290029c003400a703d90029c029c0cc1003d815c800f60b52003d81d7800f609d2003d82b7800f607ea003d82d2800f60802003d8204800f6081e003d8209800f609ce003d820b800f60b2a003d82c9800f6077e003d8308800f601de003d807a800f60622003d829f800f60832003d81e5800f604fe003d80de800f605a6028e8017c0ebc005f05fb0017c15c4005f05170017c13a4005f056f0017c0fd4005f05a50017c1004005f04090017c103c005f04130017c139c005f04170017c1074005f04230017c17dc005f042f0017c1714005f04410017c1114005f04490017c1134005f05030017c1664005f040b0017c100c005f03790017c0014005f03b10017c13c4005f06290017c150c005f004f0017c1984005f053f0017c0f14005f04330017c1994089d000581bc800160002000581d78001609d2000582b78001607ea000582d28001608020005820480016081e000582098001609ce0005820b800160b2a000582c980016077e000582e7800160c22000581dc80016061200058279809f20007040f0001c16640007040b0001c100c000706190001c0ebc000704e90001c15bc000703f50001c17ec000706750001c0ffc000703fd0001c0fe4000703f70001c0fcc000703ef0001c160c000703ed0001c095c0007060d0001c0004000705a50001c1004000704090001c104c000704e70001c105c0007041d0001c108c000705f70001c10bc000705250001c138c000703eb0001c15c4000705170001c13f4000704430001c0ecc000703d30001c13c4000705430001c013c000703c50001c10cc000700030002c1a3c000b00050017c0e44005f00e90017c00bc007b01b7001ec00f400a703c10029c079c00a701fb0029c07b400a7003f0029c0de400a702770029c09ec00a703c70029c0f6400a706230029c022400a705ed0029c19540cb1003f80fb800fe0a0e003f825e800fe09960584801ec0ebc007b04e9001ec15bc007b03f5001ec103c007b0599001ec17ec007b0675001ec0ffc007b03fd001ec0fe4007b03f7001ec0fcc007b03ef001ec160c007b03ed001ec102c007b0403001ec1864007b060d001ec000c007b0005001ec00bc007b01b7001ec0f4c007b00e9001ec0f3c007b058b001ec1694007b0401001ec1024007b0413001ec139c007b0417001ec1074007b0423001ec1094007b05b7001ec15c4007b0517001ec13f4007b0443001ec17dc007b042f001ec0ecc007b04f1001ec013c007b0433001ec1a3c007b0383001ec150c007b03c5001ec18a4007b0257001ec0004007b0525001ec138c007b03eb001ec16d4007b0365001ec172c007b062b001ec1a74007b00d3001ec035c007b0185001ec19dc007b0379001ec00ec007b03c7001ec080c007b023d001ec08d4007b023b001ec17ac007b04db0288400ee0766003b8278800ee074e003b81e9800ee075e003b8274800ee0ade003b81fa800ee0b4a003b8207800ee0b32003b8205800ee080a003b8200800ee081a003b82b8800ee0a2e003b827e800ee0886003b81b7800ee0112003b8316800ee0a72003b8068800ee0072003b80ba800ee0292003b8035800ee0ab6003b823c801f2007301af001cc06c4007303d7001cc156407a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb81f98002e07de000b82c18002e07da000b812b8002e0002000b82118002e0bee000b82cf8002e077e000b82168002e0b52000b815c8002e002e000b8005800be078e002f8186800be0406002f811f800be0552002f8153800be046e002f811a800be06da002f8112800be0946002f8270800be09f6002f8111800be036a002f8145800be042e002f80fe81442002f035b000bc06dc002f0557000bc090c03bd000b81b78002e081e000b82cc8002e0816000b82018002e0c32000b81d78002e09d2000b82b78002e07ea000b82fd8002e0cea000b81ff8002e07fa000b81fc8002e07ee000b81f98002e07de000b82c18002e07da000b82d28002e0802000b82048002e0826000b82738002e082e) (ReplayFast.packedGroup 2 0x2e075e000b82748002e0ade000b81fa8002e0b4a000b82008002e0812000b82078002e0826000b82738002e082e000b820e8002e0b2e000b820f8002e0006000b82cc8002e0816000b82018002e0c32000b82fd8002e0cea000b81ff8002e07fa000b81fc8002e07ee))))
def a12 : List (Nat × Nat) := [(1,0x1e00c005b8100050018), (2,0x3c41bc0cf06002fc16e0ae04f01c40a2040), (5,0x6002dc0c004e02000a003e018), (11,0xf107083401680a904c824411c084), (28,0x3ea0c004081c40c2040), (29,0xe3217009703c018006e030814008003f01780b403e00e), (31,0x36417c0a004f825811c01e), (41,0x3fc1e20e106782f811c04e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a70004c18a4001305430004c013c0013053f0004c0f14001304330004c002400c700490031c0aac00c700670031c130400c700770031c0da400c7024d0031c18fc00c7039d0031c13440a25005f80018017e081e005f82cc8017e0816005f82018017e0c32005f81218017e075e005f82748017e0ade005f81fa8017e0bf6005f833a8017e07fe005f81fe8017e07f2005f81fb8017e07e6005f81f78017e0b06005f81f68017e04ae005f83068017e077e005f82998017e07b6005f81ef8017e0a4a005f82718017e07d6005f81f38017e0b8e005f82e78017e00be006381dc8018e00b60063827980f2200c3040f0030c166400c3040b0030c100c00c306190030c0ebc00c304e90030c15bc00c303f50030c17ec00c306750030c0ffc00c303fd0030c0fe400c303f70030c0fcc00c3060d0030c000c00c303650030c002c00c3062b0030c0f3c00c3058b0030c169400c304010030c102400c304130030c139c00c304170030c107400c304230030c109400c3067b0030c149400c304e30030c0fac00c300150030c165c00c3041f0030c015c00c3003d0030c0af400c300010030c0fbc00c305830030c0fb400c301b70030c0d6c00c302430030c078400c305b50030c19dc00c300410030c0efc00c305330030c0f6c00c303df0030c0f9c00c300610031c0ec400c704f10031c18a400c705430031c14fc00c703c50031c0024055100618207801860b32006182058018608060061830c80186075e00618274801860ade006181fa801860bf60061833a8018607fe006181fe8018607f2006181fb8018607e600618306801860006006181b28018600160061831580186079e006182c5801860b4a00618200801860812006182098018609ce0061820b80186083a0061821180186084a0061833d801860a4a006182718018607d60061800a801860b2e0061820f8018600ae0061801e80186057a006180008018607de006182c18018607da006180db8018606b6006181218018603c2006182da801860cee0061804180186024e0061812b80186077e006182998018607b6006181ef8018607ce006182e380186081a006182e78018607720061827980186080e006180148018600b60061802f801860736006180b1801860552006181538018600a2006182f180f2a00bf0029002fc0dbc00bf040f002fc166400bf040b002fc100c00bf0619002fc0f3c00bf058b002fc0ebc00bf04e9002fc15bc00bf03f5002fc169400bf0401002fc102400bf0413002fc139c00bf0417002fc107400bf0423002fc109400bf0077002fc01ec00bf0369002fc05b400bf0697002fc01440795005b802e8016e00c2005b81fd8016e038603e28014c0dbc0053040f0014c16640053040b0014c100c005306190014c05940053016f0014c03c4005300790014c0f2c00530369034b40016075e00058274800160ade000581fa80016081e000582cc800160bf60005833a8001607fe000581fe8001607f2000581fb8001607e6000581f7800160b06000581f680016081600058201800160c3200058306800160006000581b28001600160005831580016079e000582c5800160b4a00058200800160812000582098001609ce0005820b80016083a0005821180016084a0005833d800160a4a000582718001607d60005800a800160b2e0005820f8001600ae0005801e8001606b60005815e80016036e00058000800160486000580ef80016094a000580f0800160b6a0005833b8001601060005802080016024e000581b78001604ae000581b9800160bee0005821780016077e000582998001607b6000581ef8001607ce000582b8800160a2e0005827e80016088600058002800a6076200298278800a6074e00298314800a60a8600298027800a60a7e002981e2800a6086600298004800a6055200298155800a60afe00298260800a607b20029813e800a60c8a00298123800a6009200298033800a600ee002981b4800a6049e0029831f800a6073a002982688144a001303570004c0dfc001304970004c0f8c001300290004c017c00110005800180016081e000582cc80016081600058201800160c32000581d78001609d2000582b78001607ea000582fd800160cea000581ff8001607fa000581fc8001607ee000581f98001607de000582c18001607da0005812b800160c1a000582b8800160a2e000582d2800160802000582048001608260005827380016082e0005820e800160846000582fb80016085e000582e2800160882000582228001609fe000581e7800160b1600058212800160b9e000581dc80016075a000582d5800160492000580028016e0d2e005b831f8016e0796005b82238016e03620050802bc17ec00af0571002bc145c00af04e9002bc15bc00af03f5002bc169400af0401002bc102400af0413002bc139c00af0417002bc107400af0423002bc17dc00af042f002bc171400af0441002bc111400af0449002bc113400af0503002bc166400af040b002bc101400af040d002bc0de400af062d002bc029c00af0539002bc13ac00af044f002bc0edc00af053f002bc15fc00af0689002bc0d0c00af034702ba400f6075e003d8274800f60ade003d81fa800f6081e003d82cc800f60816003d8201800f60b8e003d8292800f609c6003d82c0800f607d2003d8321800f606de003d82d2800f60802003d8204800f60826003d8273800f6082e003d820e800f60b2e003d820f800f60002003d82fd800f60ae2003d828b800f60846003d82fb800f6085e003d82e2800f60882003d8222800f60892003d8226800f60a06003d81e7800f60b16003d8212800f607d6003d82da800f6077e003d833b800f6024e003d8021800f60106003d8017800f60762003d8278800f60c52003d82a1800f60cc2003d829f800f6078a003d8227800f6001e003d82bf800f60036003d81c2800f601e6003d8154800f6054e003d82f180f2a005f036f0017c0e44005f00f70017c006c005f00190017c11bc005f05670017c058c0239) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x98274800260ade000981fa800260b4a00098200800260812000982078002608260009827380026082e0009820e80026084600098212800260cf6000982cc800260bf60009833a8002607fe000981fe8002607f2000981fb8002607e600098315800260722000981b280026081600098201800260a4a00098271800260b02000981f58002607d2000982b58002601e6000982e480026024e000980218002600a200098311800260356000981d88002607aa00098278800260c7e000982a18002606a6000981e280026001e001c8002c0f3c000b058b0002c0ebc000b04e90002c15bc000b03f50002c1694000b04010002c1024000b040f0002c104c000b04e70002c105c000b041d0002c108c000b04250002c002c000b067b0002c1664000b05fb0002c19d4000b03ff0002c0ff4000b03f90002c0fdc000b03f30002c18ac000b03650002c165c000b041f0002c000c000b040b0002c100c000b06190002c0fbc000b05830002c0fb4000b02570002c1834000b00010002c0dcc000b05f70002c10bc000b03bf0002c14cc000b03db0002c0f7c000b05250002c138c000b03eb0002c0f9c000b05b50002c15c4000b05170002c13f4000b04430002c0dbc000b00150002c015c000b06770002c00f4000b01270002c0104000b00830002c0d6c000b01b70002c0af4000b02430002c077c000b01e10002c1294000b00050004c01840013057f0004c0f64001306450004c017c001303b10004c13c40013) (ReplayFast.packedGroup 0 0x981ec80026079e000982c580026075e))))
def a13 : List (Nat × Nat) := [(2,0x6002dc09c04001780a003e018), (4,0x3f81e20c005b82c01520a6048018409204001f007c03a01a), (20,0x25c0f106002e016009903881840a204001f00bc05000e), (23,0x2aa058025c11007882400e206102f00f806002f010007402200e), (43,0x12087001e20cf05b80fc05e01f), (45,0x8b041409104680ec05e02b), (47,0x160097030016e09104681c40dc06102f010007c02f014008003000e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cd000ec0314003b0037000ec0444003b0035000ec0264003b0071000ec0f24003b00c3000ec07c4003b01ef000ec0dfc003b0585000ec13ec003b028901524006606f200198274800660b9e001981dc8006609e60019820380066014600198227800660612001982d080066062e00248005c0ebc001704e90005c15bc001703f50005c103c001705990005c102c001704030005c171c001706190005c1494001704e30005c1604001703e90005c190c001703eb0005c15b4001705fb0005c19d4001703ff0005c0ff4001703f90005c0fdc001703f30005c1834001703bf0005c1694001704010005c1024001704130005c139c001704170005c1074001704230005c17dc0017059f0005c0004001703ef0005c160c001703ed0005c000c001705970005c107c001700050005c0f04001700090005c011c0017036f0005c079c001705a30005c0d8c001705710005c145c0017042f0005c1714001704410005c1114001704490005c1134001705030005c1404001704fd0005c110c0017000b000cc0ec4003304f1000cc18a400330543000cc013c0033053f000cc0f1400330433000cc003c00330011000cc006c00330037000cc020400330659000cc19140033044f000cc09ec00330689000cc07d400330343000cc0d840033044b000cc044c0033009f001a40046075e00118274800460ade001181fa800460b4a00118200800460812001182078004608260011827380046082e0011820e800460b2e0011820f80046077e001181c28004601e60011815480046054e001182f180f2a001703af0005c13a40017056f0005c0fd40017040f0005c16640017040b0005c100c001705c70005c1864001705250005c138c001705810005c0fa4001706430005c0fac0017056d0005c17ec001706750005c0ffc001703fd0005c0fe4001703f70005c0fcc0017060d0005c0efc001705a50005c1004001704090005c104c001704e70005c105c0017041d0005c108c001705f70005c167c001700010005c0fbc001705830005c0fb4001700030005c165c0017041f0005c0014001703c10005c0024001700470005c0dbc0017040d0005c173c001700f70005c0ee4001704f30005c101c0017000b0008c0904002303c50008c003c002306670008c02640023005d032e4002e075e000b82748002e0ade000b81fa8002e0b4a000b82008002e081e000b82cc8002e081a000b80018002e0b9e000b81dc8002e09e6000b82038002e0816000b82018002e0a4a000b82718002e0b02000b81f48002e077e000b82048002e0826000b82738002e082e000b820e8002e0846000b82fb8002e0b3e000b80008002e0bf6000b833a8002e07fe000b81fe8002e07f2000b81fb8002e07e6000b81f78002e0b06000b81f68002e0b2e000b820f8002e000a000b81e08002e0012000b807b8002e0c1a000b80238002e03ce000b82d18002e0c32000b812b8002e0ae2000b828b8002e085e000b82e28002e0882000b82228002e0892000b82268002e0a06000b82188002e09fa000b82218002e0016001180fb8004603ea00118254800460022001981cd800660c8a001980ac8006602aa0019801280066089e0019830280066062e06888008c0ebc002304e90008c15bc002303f50008c103c002305990008c102c002304030008c171c002306190008c1494002304e30008c1604002303e90008c190c002303eb0008c15b40023036f0008c1694002304010008c1024002304130008c139c002304170008c1074002305970008c107c002303bf0008c199c002303fb0008c004400330025000cc14fc00330311000cc07f40a11001181d78004609d2001182b78004607ea00118207800460b3200118205800460806001182e3800460c32001182928004609c6001182c08004607d2001183218004607d6001182b68004606de0011815880046062a001181e680046042a001180088006606d20019800d80066010200788005c0ebc001700030005c173c001703b90005c0eb4001704e90005c15bc001703f50005c103c001705990005c102c001704030005c1494001704e30005c1604001703e90005c0efc001705a50005c1004001704090005c104c001704e70005c105c0017041d0005c108c001705f70005c167c001700010005c17ec001706750005c0ffc001703fd0005c0fe4001703f70005c0fcc001703ef0005c160c001703ed0005c165c0017041f0005c0014001703c10005c0024001700f70005c171c001706190005c190c001703eb0005c15b40017060d0005c011c0017036f0005c0e44001702570005c0f3c0017058b0005c10940017027b0005c0924001703d90005c188c001706970005c1914001705b90005c0f2c001700510005c04940017012b0005c006c00170567000c4002603ce000982d1800260c320009812b800260bf600098274800260ade000981fa80026085a0009815c800260aca000980fc8002603ee00098012800260a7e00098275800260c520009817c80026075a00098278800260492000981d8800260c2a0009810a8002606260009825780baa000b03af0002c13a4000b056f0002c0fd4000b05a50002c1004000b04090002c103c000b04130002c139c000b04170002c1074000b05970002c107c000b00030002c1664000b040b0002c100c000b06190002c17ec000b06750002c0ffc000b03fd0002c0fe4000b03f70002c0fcc000b03ef0002c160c000b03ed0002c095c000b060d0002c0d8c000b00010002c1034000b03bf0002c002c000b00050004c0f1c0013030d0004c080c0013023f0004c08dc001306970004c08d40013036d0004c0894001303cb0004c0de4001302790004c101c0013002b0004c0024003b035b000ec06dc003b02bd000ec077c003b01e1000ec085c003b0215000ec1294003b0357000ec1254003b0229000ec0804003b02f7000ec13ec003b01cd000ec088c003b05d1000ec177c003b0351000ec0e04003b04e1000ec0a8c003b01b3000ec0aa4003b04c3000ec13040b09) (ReplayFast.packedGroup 4 0xb00030002c0ebc000b04e90002c15bc000b03f50002c103c000b05990002c17ec000b06750002c0ffc000b03fd0002c0fe4000b03f70002c0fcc000b03ef0002c160c000b03ed0002c102c000b04030002c1864000b00010002c1694000b04010002c1024000b04130002c139c000b04170002c1074000b05970002c0efc000b041f0002c0014001303c10004c002c001300090007c0f1c001f030d0007c080c001f02770007c08fc001f053702854002e06b6000b80db8002e057a000b81218002e03f601de8004c0ebc001303bf0004c103c001305990004c102c001304030004c13a40013056f0004c0fd4001305a50004c1004001304090004c104c001304e70004c105c0013041d0004c108c001305f70004c167c001300010004c17ec001306750004c0ffc001303fd0004c0fe4001303f70004c0fcc001303ef0004c160c001303ed0004c000c001305970004c107c001300050004c0f04001300090005c079c001705a30005c1834001703630005c1864001705710005c145c0017042f0005c1714001704410005c1114001704490005c1134001705030005c1494001704e30005c1604001703eb0005c171c0017040d0005c0fa4001700470005c15b4001706430005c002c001f03790007c07d4001f03610007c0064001f03b10007c13c4001f03a70007c18a4001f05430007c14fc001f03c50007c0044001f00250007c003c003702b1000dc006c003b))
def a14 : List (Nat × Nat) := [(2,0x1800b70270100050018), (8,0xee06f030011c0610288138080011), (12,0x4fc23a0e003c41bc0cf05b826c11c084038813807e02f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f70005c0fcc001703ef0005c160c001703ed0005c102c001704030005c1864001700010005c0efc001705330005c0f6c001703df0005c1494001704e30005c0fac001703e70005c0f3c0017058b0005c1694001704010005c1024001704130005c139c001704170005c1074001704230005c1094001705c70005c1034001705710005c0dbc0017064f0005c17b40017000b000bc0f04002f01e7000bc005c003b035b000ec06dc003b0243000ec07ec003b000f000ec077c003b0639000ec0794003b03d1000ec0e14003b02c5000ec0b04003b003f000ec16dc003b03cb000ec0f34003b0379000ec09cc003b027b000ec14d4003b0407000ec0f64003b00d7000ec016c003b0649000ec01dc003b03d5000ec0da40c7d001781d78005e09d2001782b78005e07ea001782078005e0b32001782fd8005e0cea001781ff8005e07fa001781fc8005e07ee001781f98005e07de001782c18005e07da001781e08005e03ce001782058005e0806001782928005e09c6001781f58005e0bda001783278005e06de001781c18005e04ae001783068005e0002001781e78005e0b16001782d28005e0802001782048005e0826001782738005e082e0017820e8005e0846001782128005e0852001782c68005e0b22001782c08005e0b8e001781df8005e07d2001783388005e0c86001781d18005e04f6001783418005e0b7e001780fb8005e03ea001781b38005e0aca001783358005e07a2001782788005e0b6e001781d88005e0bb2001782eb8005e074a001780d78005e0362001782d08005e07ae001781ea8005e0a820017819181462001700050005c0ebc001704e90005c15bc001703f50005c103c001705990005c102c001704030005c1494001704e30005c0fac001705ed0005c18640017064f0005c0e0c001700030005c17ec001706750005c0ffc001703fd0005c0fe4001703f70005c0fcc001703ef0005c160c001703ed0005c095c0017060d0005c0004001705710005c145c001705a50005c1004001704090005c104c001704e70005c105c0017041d0005c108c001705f70005c10bc001705c50005c1104001704450005c11240017044d0005c140c001703cf0005c162c001704250005c10a40017058d0005c1644001704050005c1034001703bf0005c13f4001704430005c18040017000b000bc090c002f000f000bc0f44002f062b000bc005c003b062d000ec029c003b03b9000ec14e4003b05c1000ec13ac003b044f000ec173c003b03b7000ec10cc003b001b000ec1a74003b012f000ec045c003b02c5000ec0b04003b03cb000ec0f34003b0051000ec0444003b03a5000ec0484003b0389000ec03e4003b00fb000ec109c003b03d5000ec0c9c003b02fb01964006e075e001b82748006e0a82001b82b78006e07ea001b82d28006e0802001b82048006e081e001b82098006e09ce001b820b8006e0b2a001b81df8006e070a001b806f8006e01c6001b809e8006e0832001b81e58006e0aea001b81a381542002f03af000bc13a4002f056f000bc0fd4002f040f000bc1664002f05fb000bc19d4002f03ff000bc0ff4002f03f9000bc0fdc002f03f3000bc0efc002f0001000bc102c002f0403000bc1864002f03ef000bc160c002f03ed000bc000c002f0005000bc002c002f000f000bc0f44002f062b000bc090c002f03cf000bc162c002f05a5000bc1004002f0409000bc104c002f04e7000bc105c002f041d000bc108c002f0425000bc10a4002f058d000bc1644002f0601000bc0d94002f0525000bc138c002f03eb000bc17b4002f064f000bc0dbc002f0383000bc095c002f060d000bc17dc002f042f000bc16d4002f0571000bc145c002f04fd000bc110c002f0603000bc19dc002f00d3000bc005c003703b1000dc13c4003703a7000dc150c0037004f000dc0f1400370433000dc01240037069d000dc019c003700e3000dc01dc003703cb000dc0da40d2d001781d78005e09d2001782b78005e07ea001782078005e0b32001782058005e0806001782da8005e0a4a001782718005e07d6001781e78005e0b16001782d28005e0802001782048005e0826001782738005e082e0017820e8005e0846001782128005e0852001782c68005e0b22001780028005e0c02001781b28005e0bda001782fd8005e0cea001781ff8005e07fa001781fc8005e07ee001781f98005e0c1a001781df8005e00020017830c8005e07de001782c18005e07da001780018005e0016001780078005e07a2001783158005e0cee001780698005e024e001783278005e0c06001781218005e036e001781ad8005e04ae001782ca8005e00520017802f8005e0c3e001780f08005e058204188007c0b1c002d000b81e78002e0b16000b81d78002e09d2000b82b78002e07ea000b82d28002e0802000b82048002e081e000b82098002e09ce000b820b8002e083a000b82118002e084a000b82148002e0b1a000b82c88002e0c02000b82cc8002e0816000b82018002e0a4a000b82718002e07d6000b82f68002e06de000b81c18002e0bf6000b82b88002e0a2e000b82fb8002e085e000b82e28002e0882000b82228002e0892000b82268002e0a06000b82c08002e080a000b82068002e07d2000b80048002e06f2000b83168002e014e000b81dc8002e09d6000b82278002e001a000b833780f42001303af0004c13a40013056f0004c0fd40013040f0004c16640013040b0004c100c001305c70004c190c001306750004c0ffc001303fd0004c0fe4001303f70004c0fcc0013069f0004c0f3c0013058b0004c1694001304010004c1024001304130004c139c001304170004c1074001304230004c1094001304290004c1634001305910004c1804001305250004c138c001303eb0004c17b40013064f0004c0dbc001305f70004c10bc001303bf0004c14cc001303db0004c15c4001305170004c13f4001304430004c180c001305270004c03ac001303b10004c13c4001305430004c013c001303c50004c19640865) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x298185800a609d6002981ec800a609e6002980528101a003b0429000ec1634003b0591000ec1804003b05cb000ec0e0c003b00c9000ec032c003b0531000ec02a4003b0563000ec02f40b1d001781e38005e0406001780008005e075e001782fd8005e0ae20017828b8005e09d2001782b78005e07ea001782d28005e0802001782048005e081e001782098005e09ce0017820b8005e083a001782118005e0bee001782178005e0b8a001782208005e088a001782248005e089a001782818005e0736001783258005e046a0017813c8113a001700050005c0e0c001700030005c0ebc001704e90005c15bc001703f50005c103c001705990005c17ec001706750005c0ffc001703fd0005c0fe40017) (ReplayFast.packedGroup 2 0x5704290015c1634005705910015c1804005705cb0015c0d940057069f0015c039c005706770015c034c0039002981e3800a60002002981d7800a609d2002982b7800a607ea002982d2800a6080200298207800a60b3200298206800a606f20029811a800a60a76))))
def a15 : List (Nat × Nat) := [(4,0xc005a02a409e04001f00bc03e011), (5,0x1800b702000bc050018), (7,0x7883841680a904c824411c084), (11,0x6002dc1600a9037813c08002e), (13,0x7f83d41e20e406002d0160070030814409e040), (14,0x363955029c06e028013c09201f), (20,0xf106002dc1600a602000fc05c01f), (21,0x1b1cb4c55410f01b809e04901f007c03a011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa70007c113c001f057f0007c1514001f06890007c19e4001f06110007c0e94001f03d10007c18ac001f067b0007c003c004f02a90013c0a9c004f05e30013c0f2c004f00fd0013c046c004f012b0013c061c0075000f81e88003e07a6000f815b8003e0566000f81e58003e079a000f807e8003e029a000f808d8003e030e01748005c000c001703af0005c13a40017056f0005c0fd4001705a50005c1004001704090005c103c001704130005c139c001704170005c1074001705970005c107c001705990005c102c001704030005c1864001703b30005c13c4001705430005c0f14001704230005c17dc0017042f0005c17ec0017004f0005c10cc001700050005c15c4001705170005c13f4001704430005c0f4c001705e90005c0224001705250005c138c001703eb0005c00540017036f0005c0d94001706290005c0ea4001703bf0005c0d7c001705770005c0004001705c50005c1104001704450005c11240017044d0005c140c0017059f0005c0f3c0017058b0005c1094001706590005c020c001701830005c002c001f000f0013c1a1c004f038f0013c15f4004f067b0013c113c004f042d0013c1514004f02bb0013c155c004f05ad0013c001c004f001f0013c0e94004f020f0013c00cc004f01750013c05240ab5000f80058003e075e000f82b88003e0a2e000f827e8003e0886000f82748003e0ade000f81fa8003e081e000f82cc8003e0816000f82018003e0a4a000f82718003e07d6000f830c8003e0766000f82788003e0a86000f81e28003e07a6000f80448003e06de000f82d28003e0802000f82048003e0826000f82738003e082e000f820e8003e0846000f82fb8003e085e000f82fd8003e009e000f82198003e0bd2000f800a8003e0cb2000f80c18003e0006000f80028003e06b6000f81df8003e06be000f82bb8003e0002000f833a8003e07fe000f81fe8003e07f2000f81fb8003e07e6000f82cf8003e06ce000f83158003e085a000f82d48003e0576000f80038003e037e000f80f18003e0392000f825b8003e079a000f81768003e029a000f81d2805d2001703af0005c15c4001705170005c13f4001704430005c13a40017056f0005c0fd40017040f0005c16640017040b0005c100c001705250005c138c001703eb0005c1864001703b30005c13c4001705430005c0f14001703d30005c02240017036f0005c1694001704010005c1024001704130005c139c001704170005c1074001704230005c17dc0017042f0005c17ec0017004f0005c10cc001705e90005c0054001706590005c020c001703650005c18a4001700030005c0004001705c50005c1104001704450005c11240017044d0005c140c001703cf0005c162c001704250005c1654001705930005c0efc0017000b0007c1a1c001f038f0007c15f4001f06110007c1514089d000b81c28002e075e000b82b88002e0a2e000b827e8002e0886000b82748002e0ade000b81fa8002e081e000b82cc8002e0816000b82018002e0a4a000b82718002e07d6000b830c8002e0766000b82788002e0a86000b81e28002e07a6000b80448002e06de000b82d28002e0802000b82048002e0826000b82738002e082e000b820e8002e0846000b82fb8002e085e000b82fd8002e009e000b82198002e0bd2000b800a8002e0cb2000b80d18002e0106000b80018002e000a000b81ad8002e0c52000b81df8002e06be000b82bb8002e0002000b833a8002e07fe000b81fe8002e07f2000b81fb8002e07e6000b82cf8002e079e000b82c58002e084a000b82ca8002e0b26000b81b38002e0c56000b80138002e085a000b82d48002e0c22000b82a28002e07b2000b82be8002e0c66000b80168002e07aa000b80038002e037e000b80f18002e096e000b81778002e05ae02ec8003c18c4000f050d0003c070409f5000581d7800160ae20005828b8001609fa000582218001607a6000582f480016011200058274800160ade000581fa80016081e000582cc80016081600058201800160a4a000582718001607d60005800a80016076600058278800160c52000581d3800160002000582fd800160cea000581ff8001607fa000581fc8001607ee000581f9800160b4a00058200800160812000582098001609ce0005820b80016083a00058211800160bee00058217800160b8a0005822080016088a0005822480016089a0005828180016079e000582c580016084a000582c0800160b2a000582da800160b26000581df8001607d20005834f80016000a000780538001e089e000782bf8001e0a8a0007833c8001e0c22000781e88001e0d32000780408001e02fa00068002c15c4000b05170002c13f4000b04430002c17a4000b00890002c0054000b036f0002c0d94000b04e90002c194c000b06510002c1964000b044f0002c0e3c000b00810002c1514000b0611034c4000e081e000382cc8000e0816000382018000e0c32000380008000e075e000382748000e0ade000381fa8000e0bf60003833a8000e07fe000381fe8000e07f2000381fb8000e07e6000381f78000e0b06000381df8000e0c1a000381f68000e04ae0003800180016000a000b80058003e078e000f81018003e047e000f834b8003e0796000f8007800d60782003580f3800d604ee0035811d800d6046a0035829d800d605f20035810a800d60952003580da800d60a0e0035824f813ea001f03c70007c08fc001f00170007c080c001f00010007c0ebc001f04e90007c15bc001f03f50007c103c001f05990007c17ec001f06750007c0ffc001f03fd0007c0fe4001f03f70007c0fcc001f03cf0007c162c001f05a50007c1004001f04090007c104c001f04e70007c105c001f041d0007c108c001f04250007c10a4001f058d0007c1644001f040b0007c100c001f05250007c138c001f05810007c0fac001f05b50007c0efc001f03650007c172c001f06010007c00a4001f002b0007c0fa4001f000f001ac0f44006b062b001ac038c006b0677001ac034c0039) (ReplayFast.packedGroup 3 0xb03f50002c1694000b04010002c1024000b040f0002c104c000b04e70002c105c000b041d0002c108c000b05f70002c10bc000b05fb0002c1664000b040b0002c100c000b06190002c0ecc000b04f10002c013c000b04330002c150c000b03c50002c18a4000b03d30002c165c000b041f0002c000c000b00010002c19d4000b03ff0002c0ff4000b03f90002c0fdc000b03f30002c15c4000b05170002c1714000b04410002c1114000b04490002c1134000b05030002c0f3c000b058b0002c1094000b05250002c138c000b03eb0002c1654000b05930002c0efc000b04fd0002c110c000b00150002c0224000b05e90002c00140017000b0007c0de4001f))
def a16 : List (Nat × Nat) := [(1,0xc005b8100050018), (2,0x7001e00c005b828809c04001780a004401f), (3,0x1a00cf05802a41440a004e824411c084)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s17 := by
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
  exact h17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<851 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<851 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<851 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<851 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<851 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<851 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<851 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<851 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<851 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<851 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<851 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<851 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<851 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<851 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<851 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<851 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<851 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<851 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<851 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<851 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<851 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<851 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<851 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<851 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<851 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<851 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<851 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<851 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<851 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<851 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<851 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<851 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<851 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<851 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<851 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<851 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<851 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<851 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<851 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<851 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<851 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<851 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<851 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<851 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<851 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<851 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<851 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<851 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<851 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<851 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<851 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<851 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<851 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<851 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<851 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 1, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<851 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3521) : outRef i%2≠0 → outRef i/2<851 ∧ newAt (outRef i/2)=i := by
  by_cases he0_28 : i<1792
  · by_cases he0_14 : i<896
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
      · by_cases he7_10 : i<640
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
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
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
      · by_cases he21_24 : i<1536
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
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
      · by_cases he28_31 : i<1984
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
        · by_cases he38_40 : i<2560
          · by_cases he38_39 : i<2496
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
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
    · by_cases he42_49 : i<3136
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
      · by_cases he49_52 : i<3328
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3521 → wantedMask (newAt (0+i.val))=get4 s17 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3521 → wantedMask (newAt (64+i.val))=get4 s17 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3521 → wantedMask (newAt (128+i.val))=get4 s17 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3521 → wantedMask (newAt (192+i.val))=get4 s17 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3521 → wantedMask (newAt (256+i.val))=get4 s17 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3521 → wantedMask (newAt (320+i.val))=get4 s17 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3521 → wantedMask (newAt (384+i.val))=get4 s17 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3521 → wantedMask (newAt (448+i.val))=get4 s17 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3521 → wantedMask (newAt (512+i.val))=get4 s17 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3521 → wantedMask (newAt (576+i.val))=get4 s17 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3521 → wantedMask (newAt (640+i.val))=get4 s17 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3521 → wantedMask (newAt (704+i.val))=get4 s17 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3521 → wantedMask (newAt (768+i.val))=get4 s17 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 19, newAt (832+i.val)<3521 → wantedMask (newAt (832+i.val))=get4 s17 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<851) : newAt i<3521 → wantedMask (newAt i)=get4 s17 i := by
  by_cases he0_7 : i<448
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
