import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x81a44ea814a0137f51fbe0ac60518049fd37ef422f80ee0277ff5fea7e960117f49fbc18fc0fa03f00fe0d7400004184800ec1ffc7fa5fa41218083021848311f847d02e447602ddffb7fa002a100805a0f2c3c60efc054014c3b70ed80527f45fbb7e8c0797e880227e84002029803c else 0x7ea432d81b497a830a08d820a0558059fd77f042e10b3030d0c4431024ce0c1823208181520157f59fc031f423f09742510a60b7181b20007fb5fa82db208b82020538051fd57efca9b051415a0538a9c225a06b7ffdfec7f9dfa70238928247606a7ff9feb7e9889200ac02f018488c) else (if page < 3 then 0x31a11561d2874831e873f3d1cf461d0cc67443e11c83ee0ea8160b6081be0027ea90d3434059e434463e18f0a991674608298c5993cdc607298900d1880a7c3c8208f8061fd97f0d00a12544b012a208e805dfd87f08f3a21d03910dfc38b100c4000ffc8bc0f4c3f90fe206e8005fee else (if page < 4 then 0x2540d50351386034d37f4dfa07280ba0057fc5fac00d406e01b53304cbe13d84760eb8316090820e0598065fda7f107ab1ebc7c11ef07b520ace59434915743311c4433a0718011ff0471c7601dd0d83470c7793624773407101a1dd4d6f360a070800dfef7ead15a454472a1d00f4d else 0x817201c7f75fc70bb42ee0bfc2f84e7c31d4e743210c8139385fe092821605b806dfdc7f1955e099931a099c26809bc2a94d242a40a8d33f4cfa074801dff37eb820108094c2855a13e83f60ec831a091821205a8069fdb7f141824c601830630186072d38d4cb207381120067fc9fad))) else (if page < 7 then (if page < 6 then 0x866615b832e05f52ea0768021fb01a306eb1ba068a51e96e01b3146151816dd1b2d6dc517c68851b06c95b5545d5b52095817a01e7f7dfc94dc845b119c45f13644c513113a286060948075fde7f216d94c6c3980e6439d104c426104935359ae10981d5faf0ce5664598d3c78602093 else 0x812a035802dfb387221bd869619a860e15c848e10283c60cc825a086818201f7f81fca1fed632200081220348055e960788029ff57ec982f609d76457b582c1e195fe1dfd5fb1e0975e57b17d35d5a09b81de0097fd1fb15fc96ea554c750554875855716e75b9955155417cf86d61a4) else (if page < 8 then 0x84120f3833e0638085fe22d861e081e5fb46444ae05258adf6418b355250add2cc14912cbd4906340ade2cc9493876a19c861615e840e0ce818a0207f85fcc24361d986de19b861215d83ca0cd821e0617f2c87b87521ce87161ad86aa18f85e216b854a14884e6113837e0bb82aa09c else (if page < 9 then 0x39aa1f087a21e5876e1ca86e219e861e160850210583d20d0825e0648089fe37f34e4838a0e4338d4e2f878a07b8035ff77ed8dc3377160b3700ddf5838de75854dc2378d611582a1e181ea00c7fd9fb5300ccb2333956d32c5949334d57455b18d3334557055be1c98676186857e13f else 0x819a0237f91fce42a179343010bd42a90b842c50e043a10ed43950ef43990eb5eb590b878e15581f600f7fe1fb83f2577b5db5a395ddd8e85dd19ff82fe07c8039fb7686cfaa5c04f885bd57003e1d6f46860fa65bf98d75be99fc87e61dc872e1bf86e6188858613184960f58346065)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x46a11e347691d466291e160e198588121fe87ee1f187aa1e7877a18a858e141834e09982260678091fe57f3d7df450113c44e913144e180345ad1736871179654207e7fe5fb9441592d6811aae44717db64ada0387f61fa87a61e687761cc87021a7867e189858a126841a0d28262088 else 0x152853f1c607216f25bc572b846b11b04e972844e57275c98721dc750e903a510edc7810e043771cdc6f879209d81fe0107fe9fba4b018b74b112d562952c74b652e462c92c94b998b467812eb62e1a8b88161ff87ca1df8736164850a128826a08a81a20257f99fd060611ae46ad1a9) else (if page < 13 then 0x75f5ca475f1d7f7295e1a75f9e063be0f153c14efe3eddc807219d6571fdc7e7210fba7589c7d77d5c827585def39b8ec63b0ddf07100d2c34cdda8709cc2430c8c2d7064b642fb4beb2fa9da1271c9f527249d62734b537541bcf75c097775b1d5d23d08f2754876c1cc9bba14cc55a else (if page < 14 then 0x47d11ee7741dd27879dce47ddd08774d1f3787dd05773de3e78751474515188462dce84639cee76f918a7831ceb76e9dbd4625db978f1dbc7829cc64405ccc7641cc57821cc87631100732d0f9763dcc443fde1b7329d8e7815cc7762de047864fe93ffcff33fa8fed3fb1ca77601ca6 else 0x7ae5f267ae1cd57c55eb57c51f275d0d72b5cb172e5e0d78f5e39cb67c95f1d7c65f165b356af5ac16b15c257085c4dc917241711723df1756f55bf58b9edf54855227aedeb150713fa52e5d1d48f9255492124449052f84bd52fd4bc9d2c4bd92f94bf92f374b52fc7921d2b47c5d04))) else (if page < 17 then (if page < 16 then 0x7cc9821607d81e743184b7439d0a7badeed6125f297ba584e7441eee6129d0d7ca9eea7cfdeec7ca17e55f817e45f8d7e273c9cf473c1edb605dcf673c5ede73cdf1c7b69edd7c6ded97cf5edc7c697955e617c073517c673697bf734deba5f0dcd77345eb75f09cd67c61eb67365cd2 else 0x7cc1a096899e116895e1068ade167c899d667319d467499cf7bf9efc7dc5f017dc9f7f7dc1f8565bd9946661dd8664ddd76675ddd7bd193664cddc36599dc265b5dc87b91f7363d98f463bd8f0646dd97765991e7671ec074918906231888621d8c163098c57bd58c66321d347d1def8) else (if page < 18 then 0x6c89b21795de587d45e597d51e5a6bc5af06bbdaee6c01b057929b026c19e4b7939e4d6c35e527931e4f7d29e517d31f817e59aa26a8dab46ae1ab36adde457d15a886a0da826a05a806a49a936a5de306a69a986a6de347cd9a9f6a65a9c7cddf3b6a79a336911e24691de236945e29 else (if page < 19 then 0x7ab94207a55e7a798525b79551b9791d14b78ad0c94009e033c75dee39c5dca3551db2312dda02da1d8527f9d6a2459d4d2211cba725047071a43aa881e20f886621a887222088a222e6d05b476d31e626d41e667d61e677d65f8a7995e687d69e6a7d71f8b79adf5d7e31e546c91b23 else 0x49b526b49a1150453ce983230bae2b08ac02af0ab82adcab42ac895325408cb231c6fc19b4669199865d16884bd107440c1029b457e7df9e6be1f9c7e69a8a7e5da357e4da106769f8465d5f7e64edf6f63e1f57626df4f608df465f9df315e71f235d256d37c09ee55789ed45501ec3))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0xea623988e22ff88ea2fe0c0e23688de2fd0a062320691b256bc9a84675d8975d016c9576553950612594000f193538c4627edb156b415d3751086927c0562718435c708c224088d48e4b9d2e54b8d2d14b392ca4b212c54afd2be4af52b94add2b14abd2a84a9d2924a2127749d526f else 0x8c862708c80e4c899e31f899a31e899631d899231c8c6e31a2d9a25f897a31989763188972317896e3168c54915896a31489663138962312895e3118c408828c3e2508c3a24f8c3624e8c322518c2c81b8c2a3098c223078c1a244890e30589063048c0c46f890223f8c0a23e8c06300) else (if page < 23 then 0x8d0137b8a7e29e8cfe29d8cfa29c8cf629b8cf233b4c8e2928cea2918ce62908ce23378a3e33646e228e8cd628d8cd228c8cce28b8cca28a8cc6330452a2858cbe2848cba2838cb62828cb22818cad0c88caa2788ca62778ca22768c9e3268c94e7089d62748c922738c8e2728c8a271 else (if page < 24 then 0x608a2cf8d7a2ce8d762cd8d722cc8d6d7e68b1e35a8b1a3598b163588b123578b0e3565e6e2bc8d562bb8d522ba8d4e2b98d4a3518d4165f8ae234f8ade34e8ada34d8ad634c8ad234b58fa2ad8ab234a8aae3498aaa3488aa63478aa234652fe2a38d162a28d122a18d0e2a08d0a341 else 0x8dfe37e8df623488ce37c88d637b080e23088c637a026222f00ddb448de5aa88bda3788bd637768d22f38dda2f28dd62f18dd1a0f8ba63738ba23728dc637065d22e68dbe2e58db62e48db236b64e62de8daa2dd8da62dc8da236763de3668d963648d8e2d38d8a2d28d862d18d8235f))) else (if page < 27 then (if page < 26 then 0x8e7e26e8e7a26d8e7626c8e7239b353e26b8e6a26a8e622698e5e2688e5a395311e2638e522628e4e2618e4a2608e4639027f2256895638f895238e894e2528e3084c893624c8e2e24b8e2a24a8e263881db62498922387891e3851cd62468e122458e0e382158e23d88f238188ec33d else 0x8ac63bf8ef95e18abe3bd8aba3bc8eed53f8a9a3ba8a963b98a923b8507e2998ede2988eda2978ed62968ed13018a563b38a523b28a4e3b18ec23af496a2898a223ad8a1e3ac8a1a3ab8ea910b8a023a989fe3a889fa3a789f63a68e9500189f23a489ee27a8e8a2798e863a03c6a26f) else (if page < 28 then 0x2b80ac02a80cf03040690170059013c01700edb2c8f59af78f55a898bbe3d467ea2ec8f4e2eb8f499d98b8a3d18b863d08b819208b6e2da8f3e2d98f3a3cd637a2d88b5e3cb63362d58f2a3c9626a2ca8f222c98f1d7cc8b063c68b023c58f117488afa3c38af63c28f056d28aca3c0 else (if page < 29 then 0x552942c579d5e550e95413a391152e5d10e3960a4b3174a173574a2f313082a15c456f1cec7711dec30612303040f302895f791201e2475d07c87365968e6920ec0e120b81d906d0290069431a0c281a60ca83170c140b502cc2b00a7828c0a2805001381db07041ae06b0045010c041 else 0x72f9ce77395cbb7405cff72f1d09728dcef71e9c7970a9ce671ddbef7901d0f741dcf573b5ce3779dd306f75bd66f39c3f70e1c2f6f0dc577121bc470a5c467111c3770b5c2b6f55bcd6f29ba56decec068059fe67ed4ed53b19244edd8e6637c8cf4d7935d21214e05921450513954c)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x212c565157055d0059cc138807df8bee2fa8be22f08bb62e38bf22f98bde2f48baa2e78b7e2d48b422c84668a701ae8e4679d1e7379c9e717d01f3e7cf1efb7ad1eb37b61ed77abdee87b9deb04c5de6f79b9e6d79b1dac77f1da976ade3d77e9de67629d8976e1db77735dcc74b9cbf else 0x6b09b0f65b1db14095ad53104c3a11c8c420e995103badbf20dcc79b306d1c56fddbf9701988a701c4736a407470dd9aa908b45326fa4c36246d9b90be42e862d81c6252c9d11fe8252493125661749aa12d5d1b277055f26e052f2768918250dd9e15019ce6fa8d4567445575b1453e) else (if page < 33 then 0x21b80243d559ba42718697031d15744d40762397781bb141508808c15025b573f11c132ce813504a88fe44ac81015200a742e8e0b2408191890812b5891a743bb079d21a924d2ce57f91facc8732280e85e45a1527a42376fd80f469a5224124523d03d41150555ec1042d71f34595ab else (if page < 34 then 0x545964d206416e05a113304ec6c738a871a58416ca49143c904b96946265858526122a62598af8bb90a137d81930374bfc046a2a78ac22b38afe2c28b5a29a8b2d9023c50c29719987104d83a76969a6029b0f2d384ce243045319448c7340015e7779d5e7620741ec078d9c36754138 else 0x3fd226504c43c73f1215495d08d240c0801f7150579e0081311002d1f759b566e19bb04c43c157795db60ad5df26ac0891c9401c686899d5a7d9195ab191d4fe1b1c7b09d115a80796745dd18506817a4ec001e03799587385945277573c5075416042582e202c639547151a2738700))) else (if page < 38 then (if page < 36 then 0x44b140e502d40d3d3169e38f15d70685742641107a067d5a45d8144a0a3d04a19546c8764d6310bdd5b65b2c4642cdc19b1fe14fd05d959d4ff07ec3411c1457556c15b09918505d64c6ba87f7564d253046cd521ee88431ed187661f813f56e523027dc6c64e215dd196071b57710b2 else (if page < 37 then 0x69a8e811ea17381e30e3b34d949526f8e3a5ce47c50db9053749586d4ba1213050c13a5ca108c420c1664c9d86c421478e3d21741613c45731e5bcc6be9afb156d98d512436454d582830209fd2799946736c842381961458e995a54eddb474789e56bf182a119891a651d40c2229980 else 0x2614ece6b6c56c546da3806796be466c7d004bd6c072595d80681a5b3ce141b5a596c85b30f1c195c65627bc6423f4cff0387863b185013c04f4c30568d6a35ed9a6f04a0f183530f0205f0f035a716bf78053de264d9445af541975ad28e584dcdc58e5737738171b48ed20f0668a15)) else (if page < 39 then 0x1e84ef42689661262888307ac7e406891ff3751b2e64f872637a4132058138f34c0e561e9c7933d6913e065d8cb4269e70754575d05bd69b454d20207787db47f41427049b1f1f6162f512d0a3489569338101793814130043c0041f5010504207d35c55a6d0ecc11105483ae06c84fd else (if page < 40 then 0x3cad9c5429876650510a45a4498227e099226101dd1e3419802216921ed974a4f4945213341705a60f825d512284fe47c725fc0073fbcf57737c3b905c479c3b4cf073b487d26b5dd9201e0fe63fd479e1f887da1f6413973395d113b0e570d941775a996c760346c50604f091f81201 else 0x23d742810a5))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xa50a990e08150059c10a321c2ee053c38801bc0ff196427b02fc0450828158041007206059533e2c20e22023658d950666c080c2010402117080de4ead41207308cb8d957bf01700c1010063d7f30d28073887f22ae36507d4001521d868040006e0a48005030000400f8002040406d else 0x941700a5c92e65b03850bc58a3056c10701d4d9e72318620fc82df73dc1560e102f007d815a04180747b9c2e10b89a3723b16d40a300c501100245b543830bbd6c10c8c10501cc15e6e8447d4a911a0054c2960310043000c0230ab48df0060295030c04200882bb2bedbe677d423a) else (if page < 3 then 0x5d10b1b20b96e1084db7f7134d4873e82810a00c863214c84320cc820a640c70098a614ea0407298015f08c88c68d95a3b351420b63ac1c107dc1c734d000934f4387057410901dc88f06c96ba21d4386057010801d912d7acc8f805bc1ca2275d3f68a01fd055516374002980318050 else (if page < 4 then 0x1b60ed771258ce21301c98d9429c07200ca012048e07f02162c2cfb58d94c8a5e2418d6b1039124482372b2811301e01cb07cc0be8d9636508ccd6d61f88107c29eec7da829b03240472345cc505f8d2e56301615ffc320693cea677f99c377f429a0320046009db162cda3656e588fb else 0xce9b14043407b0d1d5af43d5f8a214117a377c7b7621a365377838a0bd6365058010c01e829049c48bf8d942e58d963652135ad0569175d069c29e033004a00ac2008d963658d94c886856365351c3890bd2365085010b01e63653a08d7c3e4921e710d75f7a1c29d26c40cb0125dcc))) else (if page < 7 then (if page < 6 then 0x594164f593964d32302a0033402d3b60dd13e54d30363a3658d95a458d94af9741a3658d94d71741e3656b256135e1038d0714163043c07d4929f022b1070d09d43df3db63658d9438c058810e01f161b8d963658d96365004801f085636544a09320a7df7625ca3658d949300d2038b else 0x4c5c933034414e594c037562c8da8d963658d948d350fe3650e382f78d94164044007e8d9461f6f7d9978d9496906f02a2033c04c00bd1628d9430e097121f3b69e032361a3e8d948d98d94ed98d945ce0a840ce012c02e43d819d8d9636566f4ada08da3653ba23658d953aa5949651) else (if page < 8 then 0x3240c8f3238c8d055c1023f349440a8c03005d42de00e9f0e036e3658d9603300a42b1016e30d8d951572c5dbe1288ca212880a262878a1d28701543244070040c982260498025fc97e25f497c287c97b01c42e725089412500adb24fc93e24f493b24e893924e1d1424dc93624d05cd else (if page < 9 then 0x3f1cc9428909838d956548d963658d9636532256c36aea3650e3e365059411101fd9da8d9422e8d963656cec2a5034c04e00c83216ae43416ae230f28492238d9636505a63658d949460a900d001340316d145520bf84928d941510609cdc8d95c8e3709b5b8d94985324cc923255656 else 0x8d9416604480808d95a8867463656a1e3658d95a8979d948a251dd4000e042344bc039566d8cc0a9c0d4013c035618c05674ac4060f9512e703030437042a603480348d959dc06edabb673a3658d963656fe59928d952d88d948993f48fd100ccfd03f3cfce3f50fcc3f2cfca3f24fc8)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x28c58e38c5c0152824a30327631628bdae407185cf3f54c9632723154560c8b28b83920be8c9b05a011402063148c4c900263e312071086e23fc98e8c4486d06d42a8014403623f898d8c4090144f898c11144933f4e36528949848d9565511105538d963658c3823c0d4dc6d0e402f9 else 0x2e3636552c2322491632145d1217189d2444b39ba08c81216490d2cd8d956da8c7d21549092cc8c7921456ac1fb7d7d59d2c242d98d952414b2e3658c74fa9086cfa88c70f5b3e9e31b3d68fa63f7231a3d64556729cfa573c905e28e0fdb2a39c748c65f390bec0823e9231828c8a0a) else (if page < 13 then 0x8cc17df5fbe32f5f797ee604a32e5f757ed604632d5f717ec8cb1501544632b5401510597e32a53fd50f597a329543965d8ca165c8c9d65b8d953154d0d4b48d963658c996e94c5134252ce36509d16c48c9636511753138d94fb64d063658d954b28c914b18d963238d95da61171340 else (if page < 14 then 0x8d95f978d963658cf1dd28d941cf8d95be28d95be470501957215b066be63658cedaf86c148c25ad5b438d95b046d0a3658ce63388d959db8cde3658cda3652d3e36578023658d9633564f19498cd193b6520276666e3658d9633364ea365651d99a8cc994666663658cc593966617f0 else 0x3d823658d950878d34e9c421a34c74150858d2d74c3631cbc8d28d8b3a6e3482c64d8a8d18d898d1494b249894a8d1092525248c58d0c83d8d958a125223658d96365627a341200d51d8d963652050813213a34020482275e2233e8d944128d96365038e3656f8d24f6fb9c158d96365))) else (if page < 17 then (if page < 16 then 0x56d011d5b9e35a8d9636534b55b38d950545b9a3658d653858d963658d6148e8d953848d9548d8d5d3838d9548c8d5948b8d9635544ae3658d9636545e23654a3e3658d963658d4d12a8d951774a3a3658d4a3658d95a218d963658d9636544a63514a32350422234f2b4ce9d687e365 else 0x8d9484f19218f25e395b68d963658d95a56695dbb06dc23646dbdbd26a31a9c6a7da9b6ba1ae76a2e3618d9636563c58b88d8197f62dc1a365fa3658d7d97d8d9578d61c235e8d963658d9578c61be3658d7605061ba35c8d963658d963658d955b55ba23658d963658d9635b5586365) else (if page < 18 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d95fd78d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d956e2652a3658d959dd8d95b078d963658d95bef6f4dbb145e63653a78b1a8d96365 else (if page < 19 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d9464a8d96365486a3658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d957668d963658d963658d963658d963658d963658d963658d96365))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365) else (if page < 23 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else (if page < 24 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365))) else (if page < 27 then (if page < 26 then 0x8d963658d963658d963658d963658d963658d963658d96365005a3658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365) else (if page < 28 then 0x8d963658d963658d963658d948eb8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else (if page < 29 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d9636524ae36524aa3658d963658d963658d96365 else 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d94ac505323658d942aa8d963658d963658d963658d963658d963658d96365)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x8d948858d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d950818d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963652ab63658d963658d963658d963658d963658d96365) else (if page < 33 then 0x420e3658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else (if page < 34 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d948b6220c87c8d963658d963658d96365 else 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d9636535d23658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365))) else (if page < 38 then (if page < 36 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else (if page < 37 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365)) else (if page < 39 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else (if page < 40 then 0x8d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d963658d96365 else 0x23658d96365))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x12108dc80140060020008403c01c00c47c2331f088c7c20f1f082c7813c05e01f008003e0160074742331d088c7420f1d082c7013805c01e008003a01400646c22f1b08ac6c21f1b086c6c20719088c6420f19082f902c80e40331802c00e004001900b00500111804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580291804c016007002000c80580111804c016007002000c80500113203900c805f900c805c02b17087c5c21b17081cc825c0320178b025806c01e00c005c0240068b02580ac03600f005c0240069702b806402f2e03700c805eb80dc032017ae01900b801eb807c032017f806402e0078a843e2a10d8a02500a803400e00540240049502a80d402b5406a015002d501a807402b2a05500c8056a80d4032015aa01900a8017500c805400b5403a01900aea01d00c8057a01900a8016221078884161e10387023809c02e00f003c01400686840e1808c02600b003800d00500121210384022009002800c002400c00483021808c02600b003801000782021008802400a0030010005,0xc8d0c770c130bfd0be70bd10bbb0b570b410b2b0b150aff0a9b0a850a6f0a590a430a2d0a170a0109eb09bd095908f50891082d07c907650736070906f306dd06c70698063405d005a105720544051604e804bc04a60490042c03fd03cf03a103720344031602e902bb028e0262024c0236022001bc01a60142012c00c800640000) else (0x4cc2073203900e806c03401980880253108dcc016007002000c405c02c0144bc2532f08fcbc23b2f08ccbc2232f083cbc20b2e05701b807c03001780a801d2e05701b807c030017809801df80bc04e00fde02f015803ff01780ac01ff80c405e0279684a65a11f9684765a1199684465a107968417e81b407a02d9602b007803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cda02d0158037680f405a02b95846e5610f95843656103ab01780b40572908fca423b2908cca422329083ca420be40d2039014ca015003801800a404c0240044a015006801c00c00520260044a015006801c00c00520240045481a4072029a901c80a404b2708dc9c21f27086c9c21327081c9814c06601b00b804e02200353819c052027dc05e029013c9423725087c9421b25081f203501480964806401a00b00500250110012480a403200d005002501100135014809400ba80b4052025,0xaf30add0a790a6309ff09e909d309bd09a70991097b09650901089d08700842081507e807d207bc07a60790077a0764074e072006bc065805f405c605980582056c05560540051104fb04e504cf04b904a3048d045f03fb03970333030402d502bf02a90293027d0267020301d401a70191017b0165014f012200be005a002d0000)) else (if page < 3 then (0xfa03d01a80b6f40fa04101ede810407a01dfa04101e8077e810407a02d8203d0168076f408203d01afd02080f406b0407a03500ec101e80d405bf408203d01dcec26b3b097cec25b3b08cce817407a01f00f00760320154e423739087ce4207820b902080e6040f204101cf901c80a40337207902080e6e408203900cf902080e4033e4082039014c101c80a4033e407203500cf901c80d4053c80d4052019f204101c80d6080e406a0198203901a80a7c81040720378203901b8066080e406e0298203901b80d66e11f9b84466e1079b8416080fc072037ee037013805fb80fc06e017ee037019805e6a11f9a84466a1079a8417c81d40720359a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803801a80c80480149a02d00e803c01c00d4048014b503a80d402b6a03d01a8057a80f406a015ea03d01a8097d01a809402bd406a03300afa03501980566611b99843e6610d,0xae40ab60a870a580a2a09fc09ce099f09710943091508e708d108bb08a5088f082b081507ff07e907ba078b075d072e06ff06d106a306750647061905ec05be059005620534050604d804aa0494047e04680452042403f603c8039a0384036e03580342031402b0024c01e801840155012600f800ca009d006f0042002c00160000) else (if page < 4 then (0x51818c06602b013808e04200367024811c00f5c092047003e702b812408f3c092047003e7027812408f5c09e049023d142374508ad1421f45086d142074406201900a804c022810800954092045002cd024811400b9409a049022d5026812408b4109dd0426b41096d042534108fd0423b4108cd0422341083d0420b40040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c004182081020808704102041018e08204082039c1040810407b8204101e80e70410204101fe0810407e0399f846e7e10f9f84370417e04101fcf817c07e01f80e806c02e00f7f01f80bc03ffc07e03b017df81fc08203ffe04101f807ff810407e02f8203f017807efc08203f01bff02080fc06f0407e03700fc101f80dc05f0407e03b017cf42373d087cf421b3d081e082f408203d8103e810407b3c05e01f007a03a01a00b0039f407a02d00ede81f407a035,0xb630aff0ad10aa30a750a470a1909eb09d509bf09a90993097d091908eb08bd088f0861084b0835081f080907f307dd07c707b1079b0785072106bd065905f5059105620533050404d504a6047704480432041c040603d703730345031702e802ba028c025e022f020101d301a501770161014b0135011f00f000c1005d002f0000) else (0x53c2334f088d3c20f4f082d380dc05e028013c09404600753819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc09e047be04f023803f7817c09e047de04f025803ef813c09600fde04f025811e9a149a6847e9a11da684669a111a6841e9a105fa06d02e81369806c02e014009a04a0220032980cc03601700a004d0250112980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d02200336817409a00dcd036813408bb409a045006dd026811401bb409a04b022dd026812c08b4b08dd2c21f4b086d2c2074a06501a80b404c02581080154a06501a80b404e0258108015ac09e04d025d242834909dd2425f49096d242534908fd2423b4908cd2422349083d2420b4803401600a004902301100114806401a00b005002481180894806401600a004902301100114806401a00b005002481180114806401a00b00500248110011a4092045004e481a4092047d204902381168e11ba3845e8e10fa384368e103,0xbfb0be50bcf0bb90ba30b3f0adb0a770a1309e409b60988095a092c08fe08e808d208bc08a60890087a0864083607d2076e070a06a60642061405e505b70589055b052d0517050104eb04d50471040d03df03c903b3039d03870371035b0345032f0319030302ed0289022501c1015d00f900cb009c006e00580042002c00160000)))) else (if page < 7 then (if page < 6 then (0x56c29b5b0a0d6c2535b08cd681b407a02f01700b605202556423759087d64207e40b204900cec81840b2019f206102c806708164092019f206102c8127640f205902af902c8154033b205902a8127c81640aa049d903081640ab840b205500cf903081640ab840b2055024d902b8124033840b2057024d902b8154033e40b205702ad902b8154093840b205702ad5c23f5708cd5c22357083d5c20b5606b01d80bc05802b814808d5606b01780b0057029011802d5606b01d80bc05802b814802d5606b01d80bc05802b811802dae07702b805fb815c08e017be057023805ef815c0a6047aa8526aa11faa8446aa107aa8417081740b2055aa03500e805c02c01540a4044aa03500b805802a8148088014aa03500e805802a8148088014aa03500e805c02c0154088014ea0550228057a81740aa015ba0550228057a81740aa045ea05d02a814ea6131a9846ea6103a903480e405a02a014c084012e605702a814ed815c0aa053a803400e00600288138098048a785269e11f,0xbc70bb10b9b0b850b6f0b0b0af50adf0ac90a9b0a6c0a3e0a1009e209b309850956092808f908cb089d086f0841081307e507b70789075b0745072f0719070306ed0689062505c1055d052e050004d204a4048e04780462044c0436040803a4034002dc0278024a021c01ee01c00192017c0166015000ec00be0090002c00160000) else (0x2c6117b18456c610fb1840ec215bb0855ec214fb08536c2149b08506c2135b084bec212db084a6c211fb08476c2119b08446c2107b08416c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b805802800838410206102cd7c2375f087d7c21b5f081f0837c0c205f8103f81840bfbe07f02f815ff817c0ae04fdf03f81840bffc0c205f00fef81840be04fc205f027807ff81840be04fc205f02b807ff81840be057c205f02b813ff81840be05bc205f02d815eba121ae846eba10fae8436ba1038103e81840bbba07d02e8157740ba055026dd02a813403bf40ba055026fd030817403bf40c205d026ee81840ba055fa06102e8157081740aa04dba05b02a8137e81840ba05bad8556b614f,0x9e609d009ba09a4098e09780962094c09360920090a08f408de08c808b2089c08860870085a0844082e07ca07660702069e063a05d605a70591057b0565054f052004f104c2049404650437040803da03ac037e0350032202f402c602b0029a0284026e0258022901fa01cb019d016f0141011300e400b60088005a002c00160000)) else (if page < 8 then (0x16b097dac25b6b094dac2336b088dac20f6a07501e80dc06c0358128055690b1da423769081fc83a40f2069f206902480a7a40e2069024f10348124053d207903881a7c81c40d2029f2071034812748194092029f206903280a7c81a40ca049e206903280a7881a40ca049f207103481974819c092029f206903380a7c81a40ce049b38586ce14db38526ce141b384bece129b38466ce111b3841ece105b303980ec06e034019c08c026b28586ca155b28536ca149b28506ca12db284a6ca11db28466ca105b203900e806c0340194088024b1857ec615db18566c6153b18546c614bb1851ec6145b184fec613db184e6c6133b184aec6127b18496c6121,0x7ed07d707c107ab0795077f0769070506ef06d906c3069406660637060905da05ac057e0550052204f404c60498046a043c040e03e003ca03b4039e03880372035c03460330031a030402a0028a0274025e02480232021c020601f001da01c40160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 9 then (0x17207901e80ec0740398148065710b5dc42cf710b2dc42c3710addc42ab710a6dc4293710a0dc427771097dc425b71094dc423f7108cdc422371083dc420b7007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c03401400616f0b1dbc2376f087dbc21b6f081ff037813c05ffc0de067017ff037819c09fbc0d604f017ff03781ac05ffc0de06b027f781c40de02fef03881bc09fc40de04f017ff03881bc05ffc0e206f027f1037819c09f6d0b1db42376d087db421b6d081db01d807003681a80c804c0167d036813405bf40da065016fd036819409bc40da04d016f681f40e206dfa07103680b7e81c40da04de206d0328137e81c40da065fa06d03580b7e81b40d604de206d0358136d615bb58536d6149b58506d613b,0x9e50981096b0955093f0929091308fd08e708d108bb08a5088f08790863084d08370821080b07f50791072d06c90665060105eb05d505bf05a9059305650537050904db04ad047f0450042103f303c5039703690353033d0327031102fb02970269023b020d01df01b001820154012600f800ca009c006e00580042002c00160000) else (0x5e423379088de420f79082de010007903b01d00d005801c5e01f008003c81d80e806802c5e01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c81e40b2039f903c81a4073f207903a80e7c81d40d2039f903c81dc073e40ee06901cf903b81d4073e40ee07502cf903b81d40d3770b1ddc27f7708dddc21f77086ddc2077607b01f80ee072033015806dee07903b815fc81dc0ce057f703f81e40effc0f207702bff03c81dc0cfe40ee07302bff03c81dc0e775093dd423775087dd4207f20f503c81d7d40fa07501afa81f40ea055fa07502a80d7e81d40ca055f503c81d40abe40ea05501af903a81940abea07d03c81d7e81e40ea035fa07903a8157e81e40ea065f20750398157e81e40ea073b985c6e6161b9856ee6157b98556e6149b98506e6137b984d6e612db984a6e6119,0xacb0ab50a9f0a890a730a0f09ab094708e3087f081b07b707880759072a06fc06cd069f06710643061505ff05e905d305bd05a70591052d04fe04d004a104730445041703e903d303bd03a7039103620333030402d602a80279024b021d01ee01c0019201640136010800f200dc00c600b0009a0084006e00580042002c00160000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x5f81fc08003f81d80dc05e01f7f81fc0ee03ffe07703780fff81ec0be03fff03f81ec0dffc0f607701fff03d81dc0bffc0f6077037df42f37d0b9df42e37d0b5df42cf7d0b2df42c37d0a4df42837d09ddf42537d08fdf423b7d08cdf42237d083df420b7c07e02000fa07a03a01b00b97c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e01f40f407403601700797c07e02000fa0740360170079fa07d03a8177e81ec0ba03dfa07b03680f7f40fa07b03afd03d81d407bf40f6075036dec2377b086dec2077a07d01f00f60720350168075f607f03d81afec0fa07b039fd81fc0fa07bfe07d03d80eff81f40f605bfe07d03d81aff81f40f6073bc85cef2171bc859ef2165bc8586f215bbc855ef214fbc8536f2149bc8506f2135bc84bef2129bc847ef211d,0x9d709730944091608e808b9088b085d082f0819080307ed07d707c107ab0795077f07690753073d0727071106fb06e506cf06b9065505f1058d052904c504610432040403d603a70379034b0335031f030902a502760247021801ea01bc018e0160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x6c02e014009904b0220031b00b8050026412808800c6c8264112019d904c825c033b209904b82266412e095044fb835c16e097d605b026012e092043005b5816c09e04b824810c016d705b825c02fae0b704f825edc13209700beb82dc132097b704f826412fea0d505a8257641aa09904aea02d01300950490210029a80b404e025412408400a6a82d412a015d505a827412baa09904a8056d413209500aea82d4132095d504e826412b810b1e042438108de0421f81086e042070207103081060208103c8186040f2061020c081e40e20418103c81c40c30207d0308106040fa071020c081f40f20418103e81e40c30207f0308106040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa079bf85e6fe173bf85aefe161bf856efe141bf84eefe135bf847efe11dbf8466fe111bf841efe105bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03e,0xb8b0b350adf0ab00a810a520a2309f4099e0948091908ea08bb088c085d082e07ff07a90753072406f506c60697066806390623060d05f705e105cb05b505860556052704f804c9049a046b043c040d03de03af03800351032202f302c402ae02980282026c02560240022a021401fe01e801d201bc01a60190012c00c800640000)) else (if page < 13 then (0xf705b82cc14f6e0b3053825efc16e0b3053fb82e416e0a7b905b829c12fee0bf05c82defc1720b7053e082f41720b5bc05c02d41640a404a00d3d01780b805a82c8148034f405e02e016a0b204a00d3d01780b805a8290128034f505a829406bea0b50528257d417a0b504afa82f416a0a5bd05a829412b720b50528256f41720b504afa82d4166035f505a82cc14b6a0b30528257d417a0b5059de82d4166095bd05a82cc14b720b705a82cfc81740b40598288124032bb05b82cc0676e0b505980ceec16e0b5059f702f81600af055029811d7c0b005782a814c08e0177702f81600af053023805dde0bf05782afb01780b005682a814808cbc05802b41540a404600b3b01780b005682a811802cec05e02c015a0a404600b3a81740ae05602ac14408aea05d02b01560a204500aaec15e0ab015dd82b415602baf05682ac057760af05682aee01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02c01520a604400a3a01700b00548290110028e90548224053d20a90538296a414e0a5044dc82dc1520a7b7057829c04f6e0af054829ef416a0ad052da82b414a025b5054829404b6a0ad05482977817c0a004f825811c01edc05e028013a0940460073601700a004c8258128088b8050026412c0940440063601700a004c8258128018,0xf680f390f0a0edb0eac0e7d0e4e0e1f0df00d9a0d440cee0c980c690c3a0c0b0bdc0bad0b7e0b4f0b200af10ac20a930a640a350a0609b009810952092308cd0877082107f2079c074606f0069a064405ee05bf05900561053204dc0486043003da03840355032602f702c80299026a023b020c01dd01ae0158010200ac00560000) else (if page < 14 then (0xff05f82dc07f7e0b705780fffc17e0b7057ff82fc1760afff05f82ec16f7e0bb05b82bffc1820bf01fff830417e09fff06082fc15f820bf05b80fffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb05bfe030017a0ba0560270079f80bd05d02d015809c01e7e82f415a03dfd05e82d407b7a0b50568277f41820bd01efe830417a09dfd06082f415b820bd05a80f7f41820bd05ae082f416a09dc105e82d415bfa0bd05d82b6f41760b501ede82ec16a0adfd06082f4177820bd05d82b70417a0bb05afc82e4152099f906082e4073f20c105c8267e41820b9054e082e4152099f906082e416b820b905a8267041720b5054fc82e416e039f905c82dc133720b705480e7e41720b7054dc82dc152099c105c82dc073f20c105c82df041720b704ce082e416e0a9f905c82dc16b720b705a8266e416e0b5054e082e416e0b5c105f82e416f7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0b7053825fdc17e0b7053df82dc14e097,0xcf80cc90c9a0c6b0c3c0c0d0bde0baf0b800b510b220af30ac40a950a660a3709e1098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c5049604670438040903da03ab037c034d031e02ef02c00291023b01e5018f013900e3008d005e002f0000) else (0x7c83641ae0c9f907083641afc20d906b8327641ae0d504cfc83641ae0d5d906b8354193c20d906b8357e41ee0d906bfb03781b00d706903180adbc0d806b834818c09602b7b03601ae0d206302580adec0de06b834818c09602b6c835c12e057f706c835c0afbe0d906b815f7c1b20d704bfb837c1b20d7fd07a83741abf20f506c8357841ba0d906afa03701b00d506903100a9b80d806a834818809402a7a03601aa0d206202500a9e80dc06a834818809402a7a835412a055dd06a82540abea0dd06a8157d41ba0d504afa83641aa095dd06c83540abba0d906a8257d41ba0d906aef034019e0ca063023809ddc0d0067832818c08e02777837c19e04ffd076837419bb80d0066832818808c02676034019a0ca0620230099f20e906c8327841b20d1064f403601a00c90630310091b00d0064831818808802474836419204980030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820b1020e082e416204180830417a041c105e82840830106082f4143820bd05881070417a0b9020c041820bf020e082fc14204180830417e0a1c105f82f40830106082fc17b820bf05e8287fc17e0af01fff82fc15e09f,0xed70ea80e790e4a0e1b0dec0dbd0d8e0d5f0d090cb30c5d0c070bd80ba90b7a0b4b0b1c0aed0abe0a8f0a3909e3098d0937090808d908aa087b084c081d07ee07bf0769071306e406b5065f060905da05ab055504ff04d00479042303cc0375031e02c7029702680238020901d901aa017b014b011c00ec00bd008d005e002f0000)))) else (if page < 17 then (if page < 16 then (0x3841be0dd06cff03801be0da06b03380bdfc0e006f836819c09e02f7f03801be0d606702780bdfe0df067827ffc1be0d702fff837c1ae09fdf06b833c13ffe0df06b833ffc1be0db067ef836c1ae05fff06f836c1afbe0db06b833ffc1c20df02fff83841be09fff070837c19fc20df06b817f841be0d704fff83841be0d7e106f835c19ffe0e106f836f841be0db067f0837c1b60d7fc07003741b40d40660173801ba0da06a033013805cfc07003741b40d404e0173f01c00dd06d033013805cfc07003741a80cc04e0173f41ba0cd04efe83741aa09ddd06a833413bfa0dd06a8337f41c20dd02efe83841ba09de106e833413bfa0e106e8337841ba0d504efe83841ba0d5e106e835419bfa0dd06d8337f41ba0db06aee836c1aa0cdfd07083741b7c20dd06d8337841ba0db06af003641ac0d406402600b1f00e006c835819009802c7c8364192059f906c8324133f20e106c8167e41c20d904cf08364192059e106c8324133f20e106c8327e41b20d502cfc83641aa099d906a8324133f20d906a8327841b20d502cf083641aa099f907083641abc20d906a8327e41b20d704cec835c192099,0xd460d170cc10c6b0c150be60bb70b880b590b2a0afb0acc0a9d0a6e0a3f0a1009e109b209830954092508f608c70898084207ec0796074006ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7f83e41ee0d7fc07a83c81c80d405a01d3f41ea0d503afe83d41aa0b5f907a83540ebf20f506a82d7f41f20f503afe83e41ea0b5fd07c83d41ab0007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00384041e20e9068f883b41d20d18083c41da0e98083c41de0d18083c41de0e98083c41de0edf107783b41d30107f83c41dffc0ef075039819c0ae0377f83bc15e06fff077833c0dffe0ef06782bfc41de0af037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067fe03c01da0ea07202b00d9f80ed07503901980ac0367e83b419a0adf107683340dbe20ed06682b7f41e20ed036fe83c41da0adfd07883b419b0107c83c41d3f00f007483981c80c80347c03c01d20e607202a00d1e00e907303901900a80347c03a41cc0e406402a00d1f20e906481a7e41d20c9054f883a41920a9f907883a40d3f20f107482a7e41e20e9064c001c20de06e03601a00a08003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060e106c83440c3c20dd0688187841ba0d9030f083741b20d1e106f83640c3c20df06e8187841be0dd050c041c20df06ef0837c1ba0d1,0xe8f0e600e0a0ddb0dac0d7d0d4e0d1f0cf00cc10c6a0c140bbd0b660b0f0adf0ab00a800a500a2009f009c10991093b090c08dd08ae087f0850082107f207c3076d071706e806b9068a065b062c05fd05cd0577052104cb04750446041703e803b9038a035b030402ad025601ff01a80179014a011b00ec00bd008e005f002f0000)) else (if page < 18 then (0x10007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83bc1be0bfff07b837c17ffe0f7077837ffc1f60df05fff83ec1ee0df8083fc1be0bf8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfd06e82f40fbfa0ed06e81f7f41da0dd05efe83d417a07dfd07a83740fbfa0f506e82f7f41ea0ed05ec041fa0dd05ec041fa0f503ec041fa0f505efe83ec1ba0bdfd07d83b417bfa0fb0768377f41f60f505efe83ec1ea0ddfd07d83d41db0107e83ec1ebf80fb07903a81b40ba03d7f03ec1e40ea06d02e80f5fe0fb05d81effc1f60db03dfe83ec17607bfd07d836c0f7fe0fd07d82effc1fa0fb06dc001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e2000f907b03a01b00b803c4001f20f40740360170078f906c82e40f3f20e905c81e7e41d20d903cfc83a41b20b98083e41b2079f907a83640f3f20f507481e7e41ea0e905cfc83d41d20d98083e41ea079f907b83640f3f20f707481e7e41ee0e906cc041f20f706cfc83dc1ea079fe07c03dc1e40e606b01dbdc1ae0b703bff83dc1ae0b7f907b82dc0eff20f706b82dffc1f20f703bff83e41ee0b7,0xdf50d9e0d470d180ce90cba0c8b0c5c0c2c0bd50b7e0b270ad00aa10a720a430a1409e509b609870957092708f708c80899086a083b080c07dd07ad0757070106d206a306740645061605e70590053904e2048b0434040503d603a703780348031902ea02bb028c025c022d01fe01cf019f0170011a00eb00bc008d005e002f0000) else (if page < 19 then (0x724191c902471c18dc5062704181c10206fc17dbf01f6f4179bd01e6e4171b901c6dc06db505a6d4069b30596cc065af0576bc05dad0566b4059ab0556ac055a90546a4051a705369c04da50526940499904c65c12d9700b6541299500a7f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072838c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e207003781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301968083f81f80f807003001010107083041030107883841030107883841830107c83c41030107c83c41830107c83c41c30107e83c41830107e83c41c30107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30007f83e81ec0ee06f02fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e,0x17671751173b1725170f16f916e316cd16b716a1168b1675165f16491633161d160715f115db15c515af15991583156d15571541152b151514ff14e914d314bd14a71491147b1284108c0e940c9c0aa408ac06b404bc04650435040503d503a503750345031502e502b502850255022501f501c5019501650135010500ae00570000) else (0xdd06483040ba049020ea83241820550248107341920c10268124083f20c105e81e408203de106082f40c204101efc830416607902080cf841820ad030810405bf60c105581ec08202bf906082a40f2041014fa830415207502080a7841820a90308104053ae0c1054815c082029d506082a40aa041014e6830415204d02080a7241820a90248104053f20c105381e4082027e1060829c0c2041013fc830414a0790208097541820a502a810404bf20e104c81e40c2019f906082640f204100cf7830413206f0208067841820990308104033920c104c8124082019c1054826408202900cf0830412e061020805f8419a095030813402bc20c104a8184082015d706082540ae04100ac02080ff83fbfa0fcfe81f3f60fafc83e3f2078fb83dbee076fa83d3ea074f881c3de0eef781bbda0ecf681b3d20e8f481a3c20e0f08183be0deef817bba0dcee8173b20d8ec8163ae0d6eb815baa054e9834b9e0cee7813b9a0cce68133960ca,0xb480aff0ab60a6d0a2409db09920949090008b7086e082507dc0793074a070106b8066f062605dd0594054b050204b90470042703de0395034c030302ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x21404a0052d6160883ed415f883ed4160da420fb4857f07023801d600aac41b5f0836be155c1808c006554209820110008fe06181fbf018607cf806181e3c0186070e0061818358186056d406181533818604ecc061813320186048c306001030c16c036c305a00d30c15c02ec305600b30c150028fe05181fbf014607cce051813b0c14786023a805180a30c130018c3049e1804f0c1178600ba3005fe838419207d0308127fc1f20c103f81e4083fa0f906081f40f2041fb07c83040f6079020fc83bc1820790378107e41da0c103c81b4083fe0e106081fc0c2041fd07083040fa061020fc83841820790308107bc1c20c10378184083da0e106081b40c2041e907083040d2061020f0837c18206102f8107e41ba0c103c8174083f20d706081e40ae041e106b83040c2057020f4835418206902a8107841aa0c10308154083c20cf060818409e041e106683040c204d020fe832418207d0248107e41920c103c8124083c20c90608184092041,0xb720b4e0b2a0b060aef0ad80ac10a9d0a790a620a4b0a270a1009ec09ca09a8098609640942092008fe08dc08ba0898087608540832081007ee07cc07aa078807660751073c071a06f806e306ce06b906a4068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1bb0d8f741af88c7741b0c600b00186d0353115ed0355d986a222bd986a7b20d3c457b20d47621a688af621a7ec034dd786971502a8055aa0cfc44fa90cf444fa90cff5019d889f5019ee9c339113e9c33bd3066e227d30673a50cde26053009b3e19488973e195e78327112e78329ce864a225ce864f9c0c8c44b9c0c9736191c480a4012654317ca0626221ca062b930c44443930c4f24187888724188e44221c8861f1002800418b0c0f14180e242ffc405fb870bef02176885f00175885efe175df82e710bdf82e9be85cf0b025802d760b5c42b750b5442b750b5ee81698856e816adcc2d3,0x739072206fe06e706c3069f06880664064d0629061205ee05d705c005a905850561053d0526050204eb04c704b0048c0475045e043a041603ff03db03c403a003890365034e0337031302fc02d802c1029d02860262024b0234021d01f901e201cb01b4019d01860162013e0127010300ec00d500b1008d00690052002e00170000)) else (if page < 23 then (0x1f70f6e46063011be41e78917e21e68917e21e7fc03cb122fc03cdf78792245f78797ee0f1c48bee0f27da1e3c880c402279c3b911ff9c3bbf3076e23ff30773e50ed447fe50edfc81daf8c3b111ff8c3b38f817c03eee874a23dee874fdc0e8c47bdc0e97b61d088f7b61d1f6839f11ef683a1ec873a23dec873fd80e763c05e00f3a61c888e7a61c9f4838f11cf48391e8871a239e8871fd00e2c473d00e379e1c488e79c1c4c700b801c72437fe406f6233e406fbc70de4467c70def8c1bb88cf8c1bcf14377e206eb1902c8065bf0da4463be0d9c463be0da77a1b288c77a1b3ef0363118ef0365dd86c2231,0x76d07560732070e06ea06d306af06980674065d06390622060b05e705c305ac05880571054d0536051f04fb04e404c0049c04850461044a0426040f03eb03d403b003990382035e033a032302ff02e802c402ad02890272024e0237021301fc01d801c1019d01860162014b0134011d00f900d500b1009a0076005f003b00240000) else (if page < 24 then (0x4bc0de02f45e22489762f112e2e111c4bb17089316888a25d8b44478b044312ec58222cb80dc02e44a21a89662510de2410cc4b312086b11886225988c43388842f12cc44218c4221689662110be5806c01621b10844a70d88470d083e25386842186441d129c3220fc3020d894e18107617106e16106652069014a1110344a308881f08081625184040d83c409128c1e205c1c20389460e10260d10144a306080b2803400a10387f224b8183f7125c0c1fcc0a1fa892e050fde040fcc4970207eb0187e224b80c3f38083ef125c041f8c940ca0257f03e3123ff03e5fd87c2247fd87c7fa0f7c48ffa0f87f21ee891ff21effe03dd,0x7ab07870762074a0725070d06e806d006ab0693066f064a0632060d05f505d005b80593057b0556053e051a04f504dd04b804a0047b0463043e0426040e03f603d203ad0395037003580333031b02f602de02b902a1027d02580233021b01f601de01b901a1017c0164013f0127010300df00c800a4008d00690052002e00170000) else (0x56a2abd682aad662a9d562a0882eaa14fc417550a83548417548a7f050228015500a56207a7c207a7c52b81810c006a54205810108004a002000809fc4eb9e81f407a9d44d513bcea26bce826989de7413567607b01da6b13044eb35898735097e2759a84c19a44bd13acd225fce80f403a4c225689be6112be6012ac4df30095b2f89572f09533703b80dd2b893226d95c49b958497136cac24ccaa24a89b655125e5412566c07601b24d12144d326890f26090626993048592c481134c96241c94240cd00e8034486239c84238c82237c80236c7222e897e39117e38116c4bf1c08bb1b88b225f8dc45b8d8459,0x76f0757073f0727070206dd06c506ad06950671064c0634061c05f805e005bc05980580055c0537051f04fa04e204be04990481045c0444041f040703e303be03a60381036903510339031502f002d802b3029b0276025e0246022201fd01e501c001a80183016b0153012f011700ff00e700cf00aa0092006d0055003000180000)))) else (if page < 27 then (if page < 26 then (0xc245ffc205fb117e102fee0e2fc88bf0717ef0617dc45f830bf3828bef1702b805d7f8bd222dbfc5ebbf85e7116dfc2f4dfa2f288b6fd179efc178c45b7e0bcb7d8bc71602b00597a8baa229bd45d7bd05d3114de82eade62e888a6f3174ef2173c453790ba3788b9f1402a0051758b82223ba85bf111dd42e0dd22de888ee916fee816ec447738b72223b9c5bb888144022b805ab10fdbe2d4887edf16aede169c43f6f0b536e8b4a21fb745a7b705a587813c01eb5459510eda82c98876d41656d3164443b690b230e0270039650afe219b28581b2457d10cd922bfd902bec3009800c5802b5884ebf15a44275f8ad75f0ace213848124012,0x7cc07b4078f07770752073a071506fd06e506c1069c0684065f06470622060a05e505cd05b50591056c0554052f051704f204da04b5049d04850461043c041703ff03da03c2039d03780360033c031702f202da02b5029d027802600248022401ff01da01c2019d01850161013c012400ff00e700cf00ab00860061004900240000) else (0x3581a6c49fac0d3bab8d3727033809da78d1224dd3c68bd38687126e9c344e9a343c980cc02668a33a89274519df4419cc493a20ceba18ce2249d0c673920190048cec661121e76331e7432f890f3a19873919744879c8cbf9c0cb6243ce065d908184042cc464d120e62327e6032589073019372f1924483978c97970c93968c8f200300081938c7223bc9863711de4c31ce4a31a88ef2518df2418cc477920c6b918c671d02e80758e8c4a237c74627c7062311be38312e3631088df1b188f1a187c46f8d0c438c8c3f1b02d806d898c22235c4c613c4860f11ae2230688d711183f10182c46b880c1b878c171a02d0069848bfa22f,0x7b2078d0775075d0739071406fc06d706bf06a70683065e06460621060905e405cc05a80583056b0546052e050904f104cc04b40490046b0453042e041603f103d903c103a903850360033b032302fe02e602c102a90291026d02480230020b01f301ce01b6019101790161013d0118010000db00b6009e00790061004900250000)) else (if page < 28 then (0x49004801e9004801f2009003c7013801e3805c00f1404a0058a015002ca015002c500680160404201100480140060027002cfc0fe03f7923bfcf80fc03e77e3b5cf00f803c76a3aa89cfb51d5e7207901cbab1d044e3d58e87d50e7e271ea87419c01e0070e8472d135f42397f4039589afa01cb79f1ca44d73503a80d5cb8e32267e58717133f2c38cf2a38a899f951c5f941c5666073019b8c1c0c4cbc58e02265e287019901c8064e046ed130f02377f00376cc00e00306ee36c896f771b6f761b5c4b7bb0db32d03680b5b68d8a257db46c7db06c312bed8362ed6361cac0d602b6c63588957631acf621abc4abb10d63b08d5f2a03500a9ac8d3a24fd6469f,0x80b07ea07ca07ab078a076907480727070706e6068f067f065b0643061f060705e305be05a60582055d05450520050804e404bf04a70482046a0445042103fc03d703bf039a0382036a0346032102fc02e402c0029b0283026b02470222020a01e501cd01a90184016c0147012f011700f300ce00b6009100790061003d00180000) else (if page < 29 then (0x61028813688134093c40a204fc2051027d102781268813c09bec076033f603f01dfe03b015fe03d01df102080c6080c40530406202dc405a02982031017e202f014e202f016e102080870808403304042019c202100ee1010807ef80fc03ff807c01ff807c02ff00b803fd00e8057a015006ed816eec0773e01f9d00ec680b403a00f007002400af8077440a362031a1010c400a00300100038018008a2021a2009840130803740138803e1007f80263c01f3c05e00fbc03e00f9e00f003de00f003c68036680b401b3403a00db403a00d9a00d002da00d002c48026480a401324032009a403200992009002d2009002e4012005,0x79f077e075d073c071b06fa06d906b80697067706570636061505f405d405b30593057305520531051004ef04ce04ad048d046d044e042e040f03fa03e503d003bb03640352033d0328031302bc02a802940281026e025d024a02370226021101f001d001af018f017a01590138011800f700d700c200a100800060003f001f0000) else (0x1820a104cf0828413b820a104ed08274133c20a104fe0828413f4209f04cef82fc13fbe09f04bee82f413bba09d04ade827412b3a095046ee828413b4209d04aed02e813c09c049022b6c177b609fbb04fed8276ec13b3e09dd1058e882874411362089a1044e88236c411b4208d8d044e8823e8411f1e0898f046e7827c11f5e09f047e682b411b9a09d046d6827411b920a9044e4826411352099044e1821f0c10bec0e6033f6077039fb03a81cfb81d40e7bc0d604bda06b025fb03681afb819c08fdc0de067de069033e50228097a819408bb40ca045b101c80d40660320108045740b604be2061028f1028812708144093c40a204d,0x7b90797077507530731070f06ed06cb06a9068706650643062105ff05dd05bb0572055d05480533051e050904f404df04ca04b504a0048b04760461044c04370422040d03f803e303c1039f037d035b0339031702f502d302be02a90288026702460225020401e301c201a10180015f013e011d00fc00a500840063004200210000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0x5880fe07903b81a80cc064021008b601ae0b70548280132018d805b82a414009904b0063601aa0b705a828013209600c7203501980c804201100480140060027403041600a905302901337007802000fe071034013c061fc0e004001fc0ec06e03081780b805801f0083c989ffbf89f7b589e7ab89cfa189c79789ae7f8a067589ee6b89de6189d65789be4d89b64389a62f897e2589761b8966fc0fe04001fc0f206e030815c07d7807c02000fa079034016006a029b0038010007903081780a0019b803c018608003e81e40dc05001879830fac187ce0c3e5061fd837c1b7f60dd06def83741b7e20e1068f88344193c20d1064f8834419bc20d1066e88334193e20d1067f0834419fa20cf064e1810f4c187960c3c7061e2830fec1760abfb05d82ceec1660abbf05d82afec17a0bbbd05d82cfc41820b1f105882a7041620a9f105882b7041620adf105882bf041620afe1060828784142099,0xad70a660a1009ba095708db08850821078a0772075a0742072a071206fa06e206ca06b2069a0682066a0652063a0622060a0599052804c40453043e0429041403ff03dd03bb0399037703550333031102ef02cd02ab028902670252023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0xfc051021810807cfe051021810807efd07803b40dbe00ed07503901980acbc03e010007903401600ae04101bc001fa0fa07603701760ad03e7603341780b00568290059d80bc05802b41480a10164c025c10801800bfe83341780b00568290059a80b404e0254108014cc04302100996808604200d3fc1c20df05d027813809204570035010007403081700b00550280110040014a0030010007f02080e006002f01056021810802c8003f41820b805a82c014004101fc001fe0fd06d03041700b505802801380920454001fe0da06082f01700b0050027012408aff06d030417e09c049022a000ff07e83841b60d00500183ec1be0bf04e024811532097042006002f010700304102079bd05a810007a01de006a028812408604202000e805c02c014008802000a4fe27483e80f5c008003081700b005001e008003a0140065c026412c0940478220031b40b705a82cc13c09c049022bb01780b0056829011e02ca805382100500278003f41e20e806802c015a070b083380dc05e028013c08c00efe06702000fe07603701780a004f02300f801dfa0f107603a01a00b004081e40c3f00e004001e40ec06803081700b0038004d4829c108037013dc02d415a0a905302200516007001fc0f206102f015c0a0020a082b00d803c01800b404800cfd07883041780b80500103f41c20c105e02e0160040e0051024810c0840307882e01520a604401a40513209704200dc02f0007e830417c0b805a82c0141f20f105c02a414c0880147c838416e0a904c82580315008604200a26010c08400c7883241700a905302200514e08401b00a004f520a704200d804ff40be05e02ec1640aad806b82dc16a09904a0220031fe0f107603a01a00b00387f836817e0b704f027012408af106782f81600af055029805dfa0f107703a01a00b00386c035c1820b70500264110018dc06c03541a40c405a81536016e0a004c8250110018,0x15f815bc1580155115081497143313dd1387134b12f512ac127d124e11eb115410e310b410430fab0f200eca0e660e1d0de10da40d680cb70c850bfb0ba50b420aec0ab00a4c09e8095108e10857081b07c5075406f0069a064405fb05a50569050504af0459042a03fb03a50369032d02e40281022b01c80165010f00ac00560000)) else (if page < 33 then (0x2580ac03600f005a02a0127203501980c8047021008802e0120050013f01c008003e81d00d806102e01600a004101aff83f41e20ee06802c015a070a0030010004101f00f00710007083541a00cd05002640c1b40c105e82d413c0920457e83841820be05c02b41410007e830417c0b805802b4141900990448123fc1e20e106c035c140060c105f828810c08403c81dc0affa0c1051021810807902c8067a01920c3058812288114086042002ea414a0a2043021006a025e8064830c11a048e405a02b014a0860425b023410c04c01b6d03041740a1049022bfc1e20ec074034016007903480a630098030815407003500c80223009802c01540700350100064011e00ae04001c40d005002780f806002f0135f02000fc07c83d81b00b805a82000fa06c03081540796007f837c19e08003081600a0020d906a82e014009904b022003106043011805e02600b002000f7807f83dc1ae08003c81a00b0038f807802000f207403881b00d005802800e00612e05701b809e03e01800bc04d4806401a00c20550280134092008c485d2217e004c02000c205802b813c07003701000640119c0c8063828c09f0007f83e41d00d706482e00f1fa0c105e8218108034f007002000e206c03081600ae04f01800bc0417105602a00d806801e00c005a0290130093fc1e20c105f02e01400408003f41e20d005681e40d2029fd06e81840bb6007002000fa06102c01340417c07e02000fa07402e013408202dbe03f010007d03a01b00b8041016c400a004f01780a404000c0045801c008003081780b8058f505a81f00f2075c1054828c1320289602b00ea06c01a80c005a0150067f83f41f60da04f027012408a88018409a030016808001c0088003e41ec0d806a830416a0788003e41820be05802640813405a01d007e03c01c00dc06a02400bc001820bb05c02c0140040e006703200c205e02e01600a004f026812408c0300100038011c009803081780b805802800e004001900b0022500a803c81240700300148098011f40de06e036c1a40cab405401d00d003c01c00d40600290120050011ac086042015ab810c08401767021810804e,0x188e183717ae171716b4165d15f915a3154d14e914ba14641401139e1362132612d01294124b120f11c6115610f210810ff70f450ed40e710e0d0d9c0d050ca10c300c0c0b750b390ad50a8c09f5096a091408b00881081d07ac073b06d70680064406080597053404d0046c041503970340027501de016d0124008d005e002f0000) else (if page < 34 then (0x3701a00cd065031011204cf906c030c0c2051b003f41ba0d506182000c20580104a01860a803400e006e02f0044a015006801c00dc05e0290045041f808003e81d00d805c01e7e030c1800bb05802a011808003a01a00b804d01c00d4040008dc06c030c13809802a0066320f004001c40d806802800c3541860b404e026012a0198003c41d00d006181fc0e006f027fe03e01b80d80618153c41c20c305f02e01600a00206a830c12a01900afc0260100079034015c07003701000640110006e035c1860bd05d01800a90007083781b80d80307e83601aa0c304081fc0f20608003f01e20d0066030c1700b505482980f2069024ff83841b40c306082e016009c0207883841bc0d806081835c1aa0c306082d410207d03c0187a189cef00f804001fc0f206802b8124071d80ea05e02e81600ae056829014408c04500be900c803401600aa04d0248022900c803401600a004f024801fc41d20c105e02e01600ad05202801180400165582300d604c01780b005702a811808a02000c80580119dc493a2c49ba7c49facc4abb1c4afbbc4c398c487b6c4b7a00c9063031011007903881a7541780b805a82c8148034ec05d82c015a0a404600b37019a0bc05002741290007f83841b80d004f818230098030815c07003700c8022d013009504902340290007c83d81d00d505c02540f10007e83e41ec0e805a82a40f17807c02000f206802c015406a029bc03e010007903401600aa03801adc01e007f03881b80d005002080c2e00f004001c40d606802800c3f01e00e406602f01600ad05202300d802cb8833019006c03401700b00500268124089f80f006402000fa07403881a00b00550268124079b80c1056828013a09400e5a02100e804401e00e00480140060024440c382818709030e5c0ae03d81ac07c02f010ff03e81ec0cc064021008803c01c009002b901a80cc06402d010807402200f007002400af107703a01c20c105801c3fc1e20ee074038416007088018409e04d01780b4040008,0x16ee1698165c15eb1587152314bf13f4139e133a12e41273122a11c7118b1101109d10530ff00f4b0edb0e920e220e0a0d990d020c9e0c3a0ba30af10ad90ac10aa90a910a790a610a490a3109ce0978092208d90882081e07d50771070d069c062b05ba055604cc0441039d034702cb02b4029d0286022f01a6011000ba00640000) else (0x1e009803e81c40d8068028010407003000c805802800880037c1b40c306082e01600a004e0103e41aa0c30548122300d5061825c12a05801c0080032016fd06d030c1820bd04f4001fe0fd07b03c41b40c305782780fc0408003fc1b40c305e02e0160040c305b02b814e0379702b80e204f01f00bc04d4c066030c12806c02e01500a004d01a007002a00c0034641fe0fc07703a01c00c305802000e006102c00e0041e20c303e81b40d604ce5e0c3c304a0150068015006801b0c16a0a905280b2480a9051021810806401a80b00500250110012800ff07e03b81d00c305802b010007001c0082000fc07703a01860b005601c3c41dc0e806682c015a070ff07e83c41dc0e805802b40e14107c037018609804001d80b005401c0080032008bc03e01b80d5069031018608003c81d80b005401c006402bdc0de067832818c04eff078835c18604eff078835c18607f030817ffc1e20de067832818c04ef105c02a414c08f03480a2980f406e830c0fe07b03a81c80cc06402e01500a003400f006402a006bf05d02c40fe07a030c10007603a81c80cc06402f015009e03400f00730c12805401a007002a0060027a835418607903af8837819e0ca06302e01520a60348138051f00d806182500ea054f8074830c0d3f00d806182d0128054f807883a40d3b00d006303101860880244001fe0ee06e836c1ae0be03f7f83f41b60d706a832a000c105f02d41600ad0548283e01b80d806181d40a94006002000fa04101c00b4041fe0f106082f01700b00578282000ff06082f01700b00578283a01b00c30244a02000c306082f41760b805802a014006801c00d4011fe0f606c035c18605f023d3829010007c830c16007f03e81ec0e006d03081600a001e00e00200094e08003b01d00c305801fc0e0061028001fc41da0c303e81b77c1b40c305f82f41399e0c303e81c40dbd00c305c02c014c0880146c035c1860bf04f815ba01b00c90630310091b00c305881237018609804602000fa06102f01600a003800c8050011be0d706181840bf6006e030c11808003e81840bc05802800830c16c09e04c025c06e019e106e030c11804cdc06803281880c30460133a01860b805802901100288003841be0d706183041700b004e02640c2019,0x19d1192018a2186617e8179f171416b01674161d156b14b914701458140213c6132e1296123211dc117910d410150fcc0f900f3a0ee40e8e0da80cc20c5f0c230b990b500b210ad80aa90a5309ef09a6094208f90895083207ce079f06ed069705b1052604ea04a10465040f03c6037d034e029d026101d60180014400ee00980000)))) else (if page < 38 then (if page < 36 then (0x5c41f80f0070837018608003a01840b003ce106c030c132048e106c03241860990246c03401860990244001860c105c02800fa03d01afc036018609903e81d40a970078038418608003f81a00a0030ee06f032818c0c30275201c20d106181a00b00570280023fc1f20e106c030c0adb00c303c81c40d3c20d806181e40ee037a403381900c303401600ae0500044001fe0f107403401860b0038013bc418606102f815e9c0ff07883bc18605e02b81400936006e030c10007d03081780b00500100037fc1ee0d606182fc09c0378003f41e80c305f02e01680b004c0150080019f406c030c16809802a0067e41c20d8064830c1537007f830c0fa06102f815c0a14906701b80bc050027811801ddc0d0065031818608e0277e83e41c20d80618152ac0d603b01840b0057027812402db00c303881a405348064030c0d005802b814009e008b003801aa0c304001f40c205802b8140041bc0dc06783341940c6062013809961078032018608003e81a00b005702800c00118607d03881b409dc20d806483181880880245801fe0c305782000c20580280138041e20c302700bbfc1fa0fb06d030414209204578830c15e04ef906182d4132054f406c03541a40c405a82640a9860c105881a7a01860b10247c8354186061028c001fe0fd07a03701b60bc03e5801c007f03c81840b00570280082e00ff06f030c0fa061028013a000da06182f81700b50580102300d506182d412a058010006402c008ff07883bc18602ea003000fa04101f00e0060020b101f40e406d033019009a04201146418008002080f00700300107f83841b80cf06082800c10007f83841b80d006782800c11007f83f41e20ef076830c0a004f0268104040008de068030c11c04e80030416a0b005682a4140040e805c02dc1600af0548290051f00f106e036018606002a0067fc1c20df061815c092047ff070837c18604efd07083541860c105c02c01300950200067541860bd05a026012a019e106f836c18604ebc03e00fa07903b01a00b0038,0x172f16a41668161f15e3157f152914b8146f13fe13b51379133012bf124e121211a1111610c010280fd20f890f250ec10e6b0e220db10d750d040c790c090b710b350adf0a610a3209cf09a00964090108d208a3086708030792072e06ca064c061005ac053b04d70481041d0378033c02d80275021201bc018000f600a000640000) else (if page < 37 then (0x3fc1f20e807083601700b703c4c81860bb03900e806c033a003a01860c005c02dc13208003f81040780350180083e41b00c305b82640ad40074030c1800b805b822010007f02080e006a0300140082e00f006182f816e0a904001f40d00500187702f816e0b005782a411c02e8003e41e80d806182e00e2069024fb83a01860b805b82c012e0880145c01e00c304001fc0fa06802800c3fc1b00c305b82640ade008003881b80d806102f01700b005001800823805c026810407801d00a61815006f0007f83c41c20dc06d83601410007883701b00c304c8183c41b00d50618264102079020c001e20e106e83601aa0c305c028010207d0204402000ff07e83c41d00d006182c00e00610100023fc1e20e006d03441860b005302700c205c02b814009a0490180080011fe0d806182580ad860b6054029c06fac0c305f826412e08401bca015006801c00d405a0290045381e20ef07483841b80ce06182bc0bc05d028011808bfa0f106c03541860990306f83581860b604c825c06f40074030c1800b004c82000fa07903a80e0050020fd07883b418604101e80d7d81bc0d8061815a000f107703601aa0c305802800fa06d0306b030c17e09701b805af80fc04001f40e805c02680f005bf00e90618264113fc0fc07903a81bc0dc06d83481940ba03f81f7f81f80fb07903a817407f03eec02e01520a004c8250031e20ef06181fc0df60078838018608003081700ae050024fe03e41e20e006e03541860c105a02000e806102080e006201800a7883701860ad0266f034018608e03f81840bfd80d0065031018604c0167c83c41d20c3014618264112028e106a830c0fa071036c001fe0e106f83681860c105c02c015a0a004e7d01f80f607203501980c805a02100e80452c07e03e41e20e1066030c1600ac03800f006a030c305701c40de04fb803fc1fa0f006e030c1820b805002701000680287f83f41e00dc06183041700a004e01b7b01b80c30267d02f81780bb05902bc15bfe0fd06e83541860c105e02e01600a0e806182e016a0b00568220051fb03f81f7b81bc0ca063030c0fe06102fd581ac0c303b01c80d406402f01680b005702a012402dd00c305c02c0110037014009f7018607d03881b76019a0c304c8123a01700b0054828811008604200d4050025de06181fc0e206f,0x1a761a1319bc190a18c118021777171416a3163315c2157914e2148b1469140513ae134b12b3120e112910ed10b1105b0ff70f450eef0e990df40d9e0d620cd70c8e0c1d0be10b4a0ae70a910a5509d708ff08c3086d081707db07ac076306cb0641059c056004bb043e040f03b9033c02d902b6025301a1013e010200c6003c0000) else (0x1e80b805b82d415a0a904b82501100340147a030c1700a904a01f408203d01a4001fa0fa07a03c41780ad03e4601aa0b504c025411205801c0080033d80d0065031018608c0266c030c16e09903f81e40ef4807883201860af03401600ae0500047c03601860bd05a02600a97e08003f81c20dc068028010007f03c81d80dc05701f7f03e01b80c8061826010007603701a00b005702a014007c03801046013005f02c015c08e0380100064011b80d806182f4130054d60618278130097ff07703841940c6061813a900ff070837c1900c303401600ae0500044001f20e806c02e016e0a704b81e30c15004101c80d7e41e20d80618122f810007e03e41b80c306082f41740a004c825410007403601840a9c20dd061830417e054f00618153f41860c105e80d2000fd07a030c1820be05c02c01300540200066000fd07a030c1820be05e82e016009802a0100033d00c305c02c01480a10146182b414a07901c80675c17c0b805b829812c07701b7b03041700b705782a412c036b803c01c20c304001a00a004e0187e83841860b703c8100072019bc03e010007d03c81a00b003500cd241f00dc061826010006802c01500700200045c41f00dc061826010006802c01500700200047602f016a0b005682a411802cff070833c1940c6037813a000f407603701860ad04c01f00a9b20d506181e40b3fe0f907a03a01820b703c5841800b504c02000b004101a80c00400190046182b41520a501a6182dc1520a70177a03041700b505682a4128034fc070030c13008003781b00cc06402e01600ae05002080d4011fa0f405c02d415a0a904a00d3e41b00c304081c40a9f00dd06c030c16809802a7e03e01ea0c305a6181f40e206d0246082f81700b505802b41520a602000a32418607d03881b7e01b00c305a0270130054f807803841b00c30246182b81500a7f0070030c16e0b0054823810006802e01600a004f020e182f81760b005682380e206f027c001fa0da06183041700b7056828013970078030c1820b104001f40d0050de06c030c16e09902b6d030c1820bf05b8273601ae0d206302dc12c07702b7f83e41820b805b82c01400408003e41d00d806082e016e0b005382800f0040a403f01e00dc06181a00b005702801300112c05601b009a03c01a80c005a029,0x1a4119b7194718e31865180f17b9173b16e51633155b14dd1494145814021377130612ca128e11b5116c114a110e10760fd10f7b0f320ecf0e6c0dfb0d980d270c8f0bf70b940b3e0acd0a910a3b09a30967092b08c807fd079a075106fb06bf0683060605ca0574052b04fc044b03db035d02ec02a3025a01f7019400fc00710000))) else (if page < 39 then (0x2800c004001fc08203c0178082000fd07a03681860c105c02dc16009c04a00d2000fe074030c17007d03801b40a8028a9030c0f6054029f4030c1700b5058025812a07f02080fc06c0288003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03501a60cc0658328024bf03f810007f03e81d80dc066032017808402200f007002400aa004041f20e806182e013208002a010404148078834418606802c015c0a0008bf05f02000fe07e03a01a00c305c02d410007903a01840b805702a0102fc0fe04001fc0f407602f00bff81e20ef075039819c0c305701fe000f1074030c16007f03e81bc0db1a06181fc0fa07b00f0073c41bc0c303f81bc05f1806a82d413009502c00e00400190045201f20c305c02bc0d005802b81500a00280046b0338186086042012408f7c0bb05802bc15a0a604700bbe41860b804c8150082031a0030017a08002080e006a03001050018008002080e006a02d0105f01f80f1076830c10007902e010406b7c07e03c41da0c304001f40e805c01e7f83c41de0e106f832018606802f01600ae0500248022c40c303f81f40f60660327f030010007f03b01b80bc04101f00f0071fc0fc07d8368187860b40540296000df06c030c14006002f815e000fc07c83c41c20cc061830417a0bb05c02a014007003400f007003501800230c10007102a7a030c1700a904a01f408203de106e830c1700b002a0103f81f40f6066032010806a02200f006402a0120055841f00dc061826010006802c0150070020ff07c830c0a804e0205e025011806183041720b704c02000f20710340160040008da06082f41660a1049022a000ff07b03741b60be03f5e02300f806c030c13008003401600a80380107c03801b00c304c82000fe06802e01500a16007003601860b704c82000fe05c02c0140093f00e0061826410007f03401700a805001c7f83c41820b704c81030c13206102c8152c014807c03801b20c3060026010006802a014008203801a00c23210007c03701860bc05402000d005802a00e006a008a403e01c00d9061830013008003401500a004101c00d40614808c03641ae0c305b82600d006102f81600a805001c0080032008a4036418609603401840be05802a014002e0150044b0158084036011007802e0120050018009f20e006e036418609804001500a00380107c026010007903a01a00b00380100064028008bc82600b00380100064028008e006e036418609904001a00a805001c0083601860b704c81840be056ff07c83d01e20e805c02dc0f18609402a00f4068027012805c02b78094030c1820b905b82000d005801c00d40600150044a01860a803400e00600240045201b20c304a01dc0d005802a014009203400e006402e015f10618064013e80da05e02e016e0b504e02641280920450220068018,0x20f620921ffa1f7c1f3f1ea81cb01be41b591ae81a02199e192e18bd1866181d179f170716b1164e15f81587152314a514271376131f12951259122a11c610c6109710340fde0f3b0eb00e670da80d520cfb0c630bd90b410ab70a6e0a32096608b407f5071c067705ed056304cc046803de0388032502b50203019f00e000b10000) else (if page < 40 then (0x4ce26507403741860b0040015c0a803801aff83c41d80e806482c00e1ba0c306082000ae05401c5f82f80fe07e03a01a00c306082000f407603901980c805e02e015003de20c3054812374186099040015c0a8038dd06c030c10005702a4041d00e0068030c16a0a4050026012808e04602000ec06603201700b005702a014009204001c80d005e028e805f82e016e0b305802a4148028e806082dc16a0b005782a414009502000a3f81d00e006182d413008804001f40ec06903301900b805802b81500a004901c80d0051fc0fa07b033019008402f011007002400f0054641d00de068030c1800b505802000fe07d02080e006c02801052019006803381600ae05002480238018608003f81f40f607203301900b805802800f004001e00a001a000dd06182000ae054bc830010004101e00e0060020b003c41c00c304001700b0057c304c8150091ba0d506181440934e067030c15c077037015c0a004f00bca01860b7054029c0d00380180023a01860b904c81e40d2054f806e83601860b904c015006be20c303c81640af0006d030c1700b705a82c0138040e8068030c110048a003d01d00c306002e016e0b005682a412808002080e0068020e806182e016e0b0054829005c028be03f010807e03a01b00b804401e009002800c004f605f02e016e0af054825806d7c08003b41ba0c306082e014008002a010406bfa0dd06a830c1820bf05b82726710383741aa0c303c81d406a01e00c8056500c305b82bc14e06801c00c00114e07f83c41de0e0068830c10006902f01600ae05002480c005e0209603d01ba0db06a830c1800b805602a412804101a7a02f01760b805b82d41280349603d01ba0da06182f01700a904f02500fa05402080d2800dd06d030c1800bd05a827810004101c0082000ff07e83d01d80bb05681f3c41b00d0064830c1537c0bc053029010007f83f01f00e8070030c1700b5056825010007203301780b005401c00a004001700a802000d0007f83d81ea0c105c02dc16a0b0050025806dec0f505f02f41700b705a825806d40070837c1b40c306002e016a0a404e02000fa05402080e006802f0105801e20e006181700b005702801040416107c036018609804001a00b005401c0082920f806c030c13008003401600a80380107883801a20c304001600ae05002480c005e0200047403601a00c90618267fc1e20c3050813af014007c03601860b805a82000fa05802a010407002000c7f83f41e20e806182b40e0041018c001fa0da06183041700b404e02200a801800a5201e20e906181a00b00570280104062008f906e830c1000548083e41860b902a6e835418605df906181640ae05400cd201fe0f907a03201860b803c01600ae0540280100011ee0f405f82f01700b705a82500690007f03a01c00c305c02000fa07603681780b805802a01000410007e83d01ba0c305c02600a8040,0x20db204f1ff91fa31ebd1e8e1e381def1c941c241b9a1a8119eb191f18ae17d6178c172816c41695165915db156a151414b11475140413c812fc128c11e8118510ed108a0ffe0f8d0eb40e0f0dac0cfa0c620bfe0bb50a4d09b50945085f07e1075606cb062705de05a204e3047303db0350031402d702a8025f01ad013d00710000) else (0x2c211807c03741b20d506182a013008604001a00b005702a00e006002000e006402a008dd06182000ae05402480e3741860a9040015c0a8038,0x1c600ac00560000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2563 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9175 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x20000000000000000010000000100000022200008000001000100004100000100019000000101000112200100
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9176 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9176 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9176 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9176 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9176 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9176 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9176 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9176 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9176 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9176 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9176 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9176 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9176 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9176 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9176 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9176 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9176 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9176 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9176 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9176 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9176 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9176 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9176 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9176 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9176 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9176 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9176 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9176 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9176 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9176 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9176 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9176 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9176 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9176 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9176 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9176 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9176 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9176 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9176 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9176 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 3, refAt (2560+i.val)<9176 ∧ rawSeed (2560+i.val)=rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2563) : refAt i<9176 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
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
          · by_cases he3_4 : i<256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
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
          · by_cases he18_19 : i<1216
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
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
          · by_cases he23_24 : i<1536
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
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
          · by_cases he28_29 : i<1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_39 : i<2496
          · have h := seedPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9176, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2563) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9176, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2563
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d0025817b421ca061983b5844fc0a5b088b02784080625ae13f709c78298403d203e9089e8025c14b600ab015d84994149e069d052c84f641e1e138b09a083d041d520ea7051f83aac1dfe126b09468179c1f4a061f053283cec0c0a0613097a8174c1dd6105d010084cac0a2e04f108fa83ffc123a12908100c4b5c1e8a0f43099e842140fb209d50429407a625ae0097052d802ac2606138f053080aec24ca0a4f034e8296427ee13d909c5828f41e4e0ea90753828c4146a0f25079083c7c147e061903ac81d040e86077903ba829741cb6034d02ce80d7c0a2e037301ae80dbc009a004b0275813b40422021302f684c6c1be60e9f044583a3c1bee0e9706f684b240ed203790020807a4040204cd052583a2c007601e700ff8132c21020e210222808c41c7a0e4f0524809cc228a07ef0961816041ffe052d048e81b4c25f50619804b8296c0156138f053080aec24ca0a4f034e8296425ae13f709ec83c3c27160619095281d8c14ba0e5b09d080d320ec70a5b096b84994149e0a59051b828cc1e4a0f2103d3824941e0612d90394841cc0bd607dd03b641866271e0a61004b8296c05761265052781a7414b212d709fb84f641e1e138b075483a9c146e0a33075583bfc24d6128d02f3829941e760605099684bd40ba60eeb03d981ed4124a12d9099e81f7409da0a4d07f48298c0e520ee102b781284205206c10524402ae24ca0a4f052c828e40ef200aa815dc4b5c27ee126505278296405de12b7051c802ae1dfe0f7c804bc4e3c14c20a5909c584b5c24ca0a4f051e83c9c14620a3509e784f8427e60759052e84f7423c6059d028b80d7406de0375004b802ac148e015500568053414720a51099381e3c27b60779048e8299427b20e0b05318130c239202110109813d4236e0e8f00fd807e409320a4b073084dac0a46052509a68482c06f2037f06f6800f41bde0e5500cec39341c6900ab804b84b5c14b2138b09c782984279e13f303ac84f7406ce0563052e8478c0e86074109f084d0424ca0a4f078781aa427ee00ab089e80fa409c604df00ce829441cba014f00a1828e4149a0779075583e940c3e061303058292c149213b7015d829941256019f07b884d8c246a07fd02f4c3cb41f0d02bb87878241c14c61029097e829540a860f33088e83e32033b009709c78298425ae13f700558137c079a03d901f4844f414b213d909328293c0d52138b09e784fcc0eb213dd01ba8167414ba11e303a184f84122a091d05328298c01ca0e5b00a780524149a004909f583b2c1d9e0ebd076183abc0f46076703b281d8c25920a4b09f884d8c0c320f71008ec1bb40d110049853284b5c23c60a5903bc80124239a11b7052584dac0a46052502908482a01cb0a65096b84fdc23c612650527828e401ca0eab029083e9426d612ae8055c025c24ca0a4f03548296427e6074303a081d6427c2138f0530828dc146600ab05288053c02860a39052683aac023a092b03d781f1411b21300808ec4e3c14c20097005582944029e0a39075584fcc14b2077903c78050c149a014d03ac829741cba13d909328293c0d5212d709c584f3c27ba037501b780d9c06ba056301b68478c0e86074109f0828f41e4e0a31051a8241c10aa0a63097e80474099204dd025f8131c0a860549074c80aec1cc601c500ce817a41bfe0e0506f680de4051a0041074584de4007a041f015e8292403e612ff09cc8180a0bd3021107468383a05770a4d052884b5c1e1e1265052782964149606fb030983ec40c4e063f034784edc1d6e064f09d94047614b213f303a0802ac14a2009709328293c0d52138f05308050c0e8613e1096b8241c14c612fd042a8053c1472077903c7805340eb20a5d072e84f64271613cf09ee80dd406de035d028b8158c06da11e3051e83c9c14620a35027a81264093a011d073180714033a0e0f06ff838141bda0379014680104007a02bb015c84de403f2054707458103422d1003d82f4800f21c1f0a3907558293425ae12650527828f41e4e0a31051a83c8c1e420f1f08e4808440426139d052b84e6403f6073d03018388c25fe0e3505248385c1c1e0ce380f380f6e03d20dec808ec28e41d5612d7078784994149e0a4b08db81bec0c2611cd031f817a41f8900ab852c84f64012e1265052781aa425ae0f0f09c584e3c14c213cf09f981d6427ba037501b780d9c0a2e059d052e8478c0e86074109f083d141e820f47048a8247414ca0a630261813d4023a0499024e829341bb60daf095683da414920dd7007284c0c1cb6015500a7802ac07b60a4b072f84e7426d60539029b8148c0a4a05270294837141b9e0dbf06da836ac097600bb0306819a40c3e0715075e83b0c1d5e13e509f8402ee14920e5f09328293c14b210910847842341d4e00c9083f8385c1c1e0e13005d8295418c607c303d683194192e128b06ce831a41b4a0c7706ca831f41b120c8706be8323c1ae20c9f06b2832ac1aae0cbf06a28333c19c60cf70685834741a6e0d29037ec19140d7e0f90825dc2984279e0f23079081cac10b607a308e481d8c23e103db896b84994149e11b7030984724079f0eaf07cb402ae25ae13030532829640f1e0779002484724015500e5853284b5c23c6126505278296414720779075583bfc0c0605e908e6802ae236e0a4b09b58148c0a4a120a804bc4b5c14b2138b09c782984279e13f303ac84f7406ca035d028b80d7c0b3a036d052e8478c0e86074109f083d041d520ea707a183c8c1e4213f507cc84c0c1cb6004d0025800c4006613fb052885004148e0e6900e08070c1c961403052983cdc280a113d01e780f6c20ca13cb06db836bc1d7a13ff08b2845141be200ab004b8067c01ca0a65071a821541cf211d0804bc4b5c14c213cf09328293c147a0a4b08db81bf40c2a063f004b8215410960385025d82994098604f102c383a84228d1405896b829642716138f053084f3c27e6075909ee80d7c1d4e0ea909fa83e6426060a5d072d8012c27f6036d052885004148e0e6900e08392c2809) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36d051e83c9c1cc6133f083d807240a920e9900cf8384e1d460e0f87458135c099509d5848a8496c22ee08d9876881ca20ffb1265052781a7425ae0f0f051b828cc09420a4d08d281d9620e613b28100c4b5c012e0a5b005584c0c271e0a61015d84994149e069d052c84fdc27b20f0f09c583c941e420201095281d8c14ba0e5b01a680d7c0a2e) (ReplayFast.packedGroup 1 0xecb0769052583cec0fe609d5053181ff409e20e9f074c81d9414990e9f848a828dc146610310999845ca1d330a63052e80d340ac6))))
def a0 : List (Nat × Nat) := [(30,0x11605b826406c01e00c005c024006), (36,0x17e0ab03f81b20c304c82000fa07603201840b005702a0124072019), (75,0xdd06182000ae054), (85,0x1ae0c306082a40a8018), (93,0x1bb82580fa06e830c1820b505601b00b405401e00e805e024), (114,0xbf05581fc0d906183041700a904a02000fa07603481900c205802b8150050018), (142,0x7b03041700b7053025807e036), (206,0x88014006002000f805c018008), (244,0x6e830c1820a904001a00a8038), (256,0x6e83601860c105482000a8038), (349,0x35c1860c105481e40b2054), (487,0x1e20c905c02a414c028), (493,0x514084022009002800c004), (605,0x29010107c03c41d20e006c830c13006802b8140092008), (662,0x2f00f807b835c16e08003c81d00b0038), (756,0x3f41e20ee074033c160070), (780,0xbc03e01b00d706903181860b704b025010007902c01580a8038), (894,0x3e81820be05d82dc16a0aa), (945,0x1c20dd06c030c1820b805a82c00ac054), (946,0x2f012c08804001fe0f807b03d01e20e807003741ae0d2063030c1820be05c02cc1600ae054825812809204502000f207003301900c205c02c01580a805001c00d8040008), (1132,0x4001a20c105f02f01700b0), (1258,0x8803fc1fa0f107403681860c105f02e016009e0380184040008), (1649,0x3100c80540260114084022009002800c004), (1799,0x3d80fc07703901a80cc06402b010806c022), (1801,0x3d80fc07b03b81a80cc06402b010806c022), (1868,0x3f01ec0f4070030c1700a904a02000ee07403301900b805802b014008203801b00d405e020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2110109841dc1be60e9702be815e61bda04cd026540aee012e138f09328293c24d6132e8100c025c14b6138f052c828e40ef2139680f4c298409420a4d0528844b41492060b09328293c0d2e0a5908a184b5c27ee0f0f075483a9c227a03e9092484f240c3e12f907cc4060614b6075903ed8491202ff126505278296405de12b70935828e202370969052c84b5c27ee13d907878025c14b6098f09c7829841376138b04cb84d04135e09c509328293c12ce098d0791826041e4a098b0790825ec1e3e097907a283aa41d4e0a33051f81a7405760993005584c0c03d2113d01f480f64079a09a504a7808040eb2074103a181de40eea09a1052e826cc127e094504bf8396c069a056301af80d74009a05ed04a181d9413860a6507e28247413820a630907815e409b2088b04db84b240ed2095d052583cec0672099b06f8825d402360963052684ab4126609590524805fc12de0669033581c9c0c1a067b03228191c0dda128b04a3825340c66095f04b881f0c12aa098507f481084210209a704c3824e202ff0f3b0531829941e8a0f43051b828cc1dda06d1083981f2c0a86054903f883ccc223a05710429821aa02370f21004b8296c1e4a12650527802ac14b2020103ac829741cb6138f053080aec0ef212d7098184e2c27ee13d901a680d7c009a05ed02bc8222c0ed20f3b00f4813641f8a091d053181d9414ca004b02ce8158c079a03d9089e83c3c003600170017815240a9a017f088e8292403020111008d4060614ba0a65019c84d0425ae1265052781bb40dd2058103fd848d41e5a086a8017c28f41e4e0a31051a84d34211203790017837b202370097052d802ac14b2020103ac829741cb6138f053080aec25ae130303bc84e2c27ee13d901a680d7c0096001709328293c0d3a01e901ec80f340e82074303b2829941f8a091d02bc81364009a05ed044584b2414960df1079083c940ed20f3b053180dac0ac603e9089e83c3c1d520ea7051b828cc147e068d00c081c9c1d8a0ecb0772841640c3e07cb078c8192420c20839031b805fc023501818531828f41e4e0a31051a828dc14660eed00c083c4c1dc20549074cc390c21110df185278296c11160a63052e80d3406da0e99033fc398c20fd0579896b83f14123a0a6303b28299424ca0a4f004b8296c01560a59010081d6414ba0e5b09c78298405760779098184e2c27ee13d901a680d7c009a05ed002580d740a2e036d04a281d0c0e8201e9034e825a41d520ea7027881284149a12ad0524815e414960e5f083f819fc0f5a0f3b07f48406421020e2304cec295c1e5a1192833fc292c271e0a61096b8247414c604a1052684994149e069d0956826d414ca09c3004b8296c05760a5909c584fdc27b20a5d00558396c069a036702ce83d0407b20daf08b383d0c079a0db706e1836d41b5603e9051e84d240cfe033909b584d340a72053702928149c070600bb0306837c40109067f89328293c0d3a0933052582934255a0963096b8247414c6120f049f826cc012e0a5b079283c840ed2136304d5819fc0e0e13848499c2934146e0a33038a84ed420b1067f84b983c84012e0a5b079281da4133a097505248292c1cbe095d04ac8298c1382094309c78298405760a5909c584b5c27ee13d9052e802ac1cb6034d01ae8268407d2094f089e826942606099309328293c0d3a0f0f04c7826ec132e134104d78271412ce098d0791826041316097b078f825e41e8a0ea7051b828cc147e0727077681b440d7e107303e5825b40c660e430799825540c120ebd071183aec1d720fa5030f840640e6a098907c9819fc0c1a0983088e8252c12c2094704d3824ca20ff12fd0846415e614b2020103a084e3c14c212d707e28247414c60097052d80aec2716075909fb84f6414ba00ab072d80d340a2e04f102508293424ca0a4f034e81d0c255a0a49024c81d9414ca0779098180d7c009a05ed02ce8158c06da01e901e680f6407d2113d0787846dc0dce0613019883e940c4a0691076583b3c1d7a064f039384bf41cce01c900cf8393c0c7e13f9029b815e21f8b0765053284994149e0097052d802ac14b2020103ac829741cb6138f053080aec0ef212d7098184e2c27ee13d901a680d7c009a05ed00258145c06da077503a181d0403d203cd01ec80fa4227a069d078783d1c146e0f250790828fc1f8a04f1044584b240ed20a4b079d841fc0f8a1381094584df41cc6019f0346807240dae01110083805b40e52064b052483b141e321147841a818da20ff0a5d053280ce41e760a5909c584b5c27ee13d9072d80d3406de0563098183c3c012e1341051e83c9c14620a3507908298c26f6054302a68392c269a108901bc80e4c1c86002f03fd837b41e5a0df30433808540e7601fe87e2c1d9414ca0097052d802ac14b2020103ac829741cb6138f053080aec25ae130303bc84e2c27ee13d901a680d7c0096036d03a181d0403d203e9089e84994149e069d078783f140f5e07c509c084df40226010f083f8184c21230a4b0847c398c211b019f00e4441fe24ca0a4f034e84b5c1e1e0f41075483a9c1f4a0625076584a4420b90fc583b28299414b2020103a181d0425ae13f709c78298403d203e9089e84994149e069d078784d041e8a0f4107a18298c26f604a1052684ab422ba123502bc83e5c10a60f2d0432820fc0f8607ad09e643e5e0d3a0f0f03738184c0e420ea1876583e920af312d703b282994246a0a59010081d04271e0a61053181284149a1265052781a740e8612ad052481264012e0a5b005581d6414ba0e5b015d84c0c0ef2138b09fb84f64069a035f00258013406e6037102b180db403d203cd01ec84cfc1cce01c902a38067c1c9e0579052584524236e0849074fc38740ffb01f7013841d9624ca0a4f004b8296c01560a59010081d6414ba0e5b09c78298405760779096b84c0c271613f709ec80d3406be004d02f680d9c06ba051703a181d0403d203cd01ec844f40d3a0f0f09a0828dc14660f250790824540dd60889034684b240ec9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5170531807a409d603e9089e8158c06da0f0f09a084d4c02e20f8d00e083b3c1cc60649895783e9203d3138f05308025c25ae13f700bf8296427160a5b09328293c1112018109ec8297402360a51072e80d3406de051701af80db422a20a3d0793828c4146a1143025081264149a069700f48460404021303015d81d0c0ef20775099f8012c2196) (ReplayFast.packedGroup 0 0x76580c084f6414ba011b052883974069a))))
def a1 : List (Nat × Nat) := [(23,0x18607f03e81ec0cc06400e006402e004), (141,0x3741860c105482000a8038), (191,0x3fc18607902c81580a8049), (192,0x3fc1ec0e106e8354186056), (244,0xff06e830c15208003e81d40a8038), (256,0x2f014006e830c1700b504001f40b005402080e0040018), (349,0xbc04601fe0dd06c030c10006802c0150070020), (700,0xf603f01dc0e406602b010806c022009002800c004), (804,0xf106182e016e0a904401a405c028), (831,0x2800f406182e015209404001fc0fa04101c00d005e020), (946,0x7f83f01f00f607883741aa0c305c02dc15208003c81700b005602a0124070035), (1022,0x14e06701b80bc050027812401c007), (1230,0xf106f030c11c04e), (1868,0x27c0fe07d03d81980c8042011007002400a), (1871,0xa703380dc05e028013c092007), (1872,0x3c41700a905302840d2028), (1995,0x100078830416e0af05481a4080028), (2118,0x14004001fc08203c01c00c005e020), (2119,0xa002000fe04101e00e005e020), (2120,0x14006182b810007f02080f0070020), (2211,0x7e83c41780b005682a811802c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88908a881c94234a06cb079e81eb41e760a4907f482414210211a080bac4b5c24ca0a4f0532824540dd6088909988469202370779075583bfc0bce06048084c050c029200ab052840316271e0a61004b8296c09960a59096b84fdc27b20f0f09c584994149e0f45075483a9c14660a3f008d8294402fe0a650738808040f6a075d03e0829741fd210fb01b680d7c06e2035d07be8292c236e06130084829340d2e010f07cc84c0c009610e50954829241cce0e17080c8070403860e23070e81b6c02ea01a30320845140cd60f1906f9818c4018a024a8087c29641e4a0f1f03bc846ca02130a59010081ed414ba017f053284b5c02360a51004b8296c1ce2138f05308132c21f6036d07be8292c236e033109328293c0c26036f01b98145c06be07c503d781d7427ee13d9078783aa41d4e0a37051983c941e420f1f09aa829240cfe0f9909818012c009a10e5000d817b40ea60775008481a5c22ce088b03b48043c09d6113d02bd8041c0ff60ef1037ac1bd41dc107fb852e8299425ae0a4b08db80cc424ca0a4f07a3828dc147e0687032583b6c0c520f8903fd415ee25ae0a5107be8292c236e13410932841dc038201a102bd838a409b201f707f0817a404e104d985278296c0bda0a3d0793828c4146a13188087c3d0c09820db7052884f641d52010f026c841dc219601a109de8319a22cf0097052d8046c14a20e71075383aa40cfe0f9909c78298409960a59010081ed414ba10fb01af84b5c2606004b00bf8299406da0f7d0525846dc0662126505278184c06e6051709fb84f641e1e134107a1813c409da010f089e80f3420ee01c106db8068c03420e2909de8319c03ee0fe1031f83b041f0d0fe188db848d4109202708084c4994149e0097052d8046c14a20e71075383aa40cfe0f9909c78298409960a59010081ed414ba10fb01af84b5c2606004d02f68012c02fe0a6501b683df414960613028b83d1c146e0a3f00848222c1dca0689034580444020e06f5032543df61cc60fe08772c2944149e107709bf8068c11cb13c305254042614a21355052484b5c27ee0f0f053084994149e0f47051b828fc09e204ed00898043c021203e9083b84dfc03460a4b030983e940d220ebd09ad8192a0cff0a59004b8296c02360a51073884e3c14c204cb010081ed414ba10fb01b6805fc14ca12d709fb84f641e1e138b09328293c0ef20eab035284cb4227a03e9088b849dc0c26061987318292a04030097052d8046c14a20e7100bf82994271e0a6102658296425ae13f709ec83c3c2716126505278298c11ca0a4d034b83b9414ba034d01b680d7c0a2e112d01008292426060f7d00258013421ca05ed030c81d04267e067f09e4841dc1496113d00d18184c25961180830cc025c14b6138f053084994149e0f250790818620a5b052d03b543df6012e0a5b09c78298424ca0a4f052c81de423ea12f5027843b9624ca0a4f004b8296c02360a51073882394149a0697053184e3c14c204cb096b82964146e0a33079283c840eb207b703d3807a426060ee507be80134009605ed087281dac0eda113f044581f7409e20ee1028581914225a13b10524841fe0c1610b287bec29640f4e07b703ac84994149e0097052d8046c14a20e710472829340d2e0a6300bf82994271e0a610265828dc146601d1027f844b41492060b07be846041116124503ee83b8427620fc58322842ca1efb0a4d052880744225a0a49030584b5c1e721265052781a5c27ee0f0f0530844f407d2062509f38184c274a0a4a8772c1a5c1d5605e70780818160ba606048738c4994149e0a59071b839641472093983bc83df211cb0a5909c584e3c14c20097052d8132c02360a5100bf8299414c60939096b84fdc27b208e506f8c0d3414b908e589c784994149e0a5903ac823940d4a13d0849cc05c40942036d02b18145c20ee05490499c15d409e108e589c78298414c604a1004b8296c099612d709328293c14b20f25079081d6403d213030472824cc03a2050b0026813c40bda12888499c29640eb2138f047284a9425ae126505278025c14b601e9098183a9c1d5207b307f483ce4275a0a63008d8294402e20a610250805fc14ca04cb09fb84f641e1e138b051e83c9c14620a350896841dc0382137f0524806841cd20a4b0305846dc0c260625089e84b0c273e02110109815bc09fe01e100fa815242676004a8472c4b5c24ca0a4f004b8296c14b2075900f484c0c1d4e0ea903d983fa40f4e07b705318046c14a2017109c7829840942017f05328132c27160a37051983aac251a05e7078084bd40c0a07dd02788174c21ca0ee10285815bc09fe0501028480154023212670722841dc0a920e4f03e5c3a9424fa010509b2407a614720f0107be405fe02360a5109c782984012e0a5b026584b5c24ca0a4f052c83aa41d4e0a3705198222402fe018103ae81ebc0f8a0a5d072e843ec06da035f00f4815f41dc206f703b28292426aa0a4d034b84ec40c8a068d0335817b40bce117907cc41d96120e083509d7415f614b60889079283c840bd604d583f981da203d30a59008d82944012e0a5b09328293c11120181052e83974271e0a610265805fc21f6051701b684b5c1e1e134104738239403d2112d027582924227a139507c6807041d9201710958818d2099712d709fb84994149e0a59017784adc05ce0a3907be83c0414b9017f85318046c14a20a59096b84fdc27b20097052d84e3c14c2138b09328293c1d520ea70444805fc03020a5d072e80d3406da056301af8145c03d204eb027880f340eca06a5034b83e64149a130300b88013420ee01c102a481bfc0afa0e4f073183a8c1ce204cb026a806a20ecb12d709fb84e3c14c2009700bf8296427160a5b09328293c1112018109ec8297402360a51072e80d340a2e0a6300f4813ac07d2113d01b6844b41492035f078783c941e42076505268182c0402061f098183aac009a004b02f6843940ed6074109e441d9625ae13f709c782984012e017f052c84e2c14b612650527822240ec9) (ReplayFast.packedGroup 2 0x43b071e8393c1ee205830425809bc0a6e002f04d682624134e0df500f18251c0c6309830497410ee149e0a5b02f6829740662034d02ce828f41e4e0a3509f1800ec0b0e037f021d83a2a0403126505278191414b60a59051b828cc1e4a0f21078f81db41e76105903938194c0ca2075280bfc4cf414ba12d709328293c14b20ea90753824540dd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x51702ce8268412ea094f04b1825ac1326098f04dd8265c268209af04e28259c131a0f2304c083c9413160f2104bd83c7c12f209a301088084c219604f50747807d40932) (ReplayFast.packedGroup 0 0x9be06ba017f04e18251406de))))
def a2 : List (Nat × Nat) := [(98,0x1ba0c305482000a8038), (132,0x35c1860a903c8150072035), (135,0x1e80d706182d4132054), (141,0x6b83541820b805b82d4152099), (186,0x1ba0d706183041700b505801f80a8040), (191,0x11007f83741ae0c306082e016a0b002a0100040008), (244,0x3841b00d706182dc152018), (256,0xdd06c030c1820be05c02d41660b004b01580a8040), (311,0x1fc0fd07d83e81de0e406f83781b20d706b034c1960ca05841f00f107003741ae0c806183041700b505802bc13008003f81f40f207603401840bc05c02c01580a8050027812408003c01b00d005002000c805c028008), (541,0x1fc0e006182000fe07d03b01c80cc06402e01600ac05002780f006c02000f005c028006), (613,0x1ae0c305481e40b2054), (618,0x7f83d81ae0d2063027c12c056), (620,0x30c0ac03600f005c00c004), (662,0x2f00f806c035c1a40c605b825810007903a01600ac038), (701,0xa705001fa0e8061830016008003f81dc0bc05602a014009203c01c008002e004), (702,0xff06182dc13e056), (770,0x6c03541700b5050026412c088), (780,0x6182b8082031), (792,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e5072038c1c40e006f83781b80db06d03641ae0d606a034c1a40cc065832804c), (890,0x6d02fc16e0af04f027012408a), (946,0x3fc1fa0f407882ec15a07c), (997,0x1860bb03f81f40f603a01b00cc03c01c), (1021,0x3f81ec0e006f83681860be05a02c015a0a604b015006402e), (1138,0xf606182f81700b7054825806c02e), (1177,0x2f00f804001fc0f607903a016007e038), (1180,0x35c1aa0b70548280132018), (1784,0xb0038018608002e01600a0020), (1906,0x14007b030c1800b8054825810007f01e00e006c020), (1982,0xa0030010007f02080e005e020), (2018,0x6a82f01760b805b82d4148034), (2111,0x6a82f01700b505902b4152034)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b006280424149a06d104b78292c12ba12d7078784994149e06a900558053c02ea0a6309078270413860a59008d82514267a0a5d04d0825d402aa094f0137825fc12c6096b02658264c131e09bb09c58265c268209af04e28259c131a0f2304c083c9413160f2104bd83c7c12f20f45051b828cc147e09a300338222c09ba09b703b481dac13620f3b019c81d040e86099b0956819ac0cd209590524819140c8e060d0067818cc20b2095f04a38269c0a9a09550393815c40aea128b033d826ac12e207c304a682614126d0067853084b5c24ca0a4f079183c8409ea053909b580ce406621363052b816141e5a073f0376800ee1d7e0726800ac080412ba0097052d84b5c1e1e12650527803140d52138f053080424149a00ab00a7805d414c6120f04e084c0c09960a5909c584cf427ee13d9052e80d3406ba017f04e18046c128a036f02b18268412ea015504a7809bc12fe096304b58264c131e09bb04cb84d04135e09c504b3826341e46098107928262c1e42097b078f825e4147a0f270518828d412da003b0023843941282093f000a8137c111604dd0260812f4134602110109826dc1362054302a4837cc223a0e8d02b98149c0ae2057509a6826a4133609ab04b880de40706038901c8837b401fa01e70865837e412be024702108261c1296098504ab8021c26e90015852c8025c14b600ab001d84394018a004701008292c14c612d7078784994149e06a909c78298402120a4d09818053c0996138b099e84fdc27b20a5d01a680d7402fe017501b780d9c06b60371028b816740ac6026f09a083c9c14620a35079183c8400ce113d01ec80f3409c6054302a4844740a46052509a680de406fa039101c980e54085a001501198037c041601ff06f58386c00520e49071a8397c14920423096681b2c1fe6024e806fc011c02aa12d7098184994149e06a909fb83c3c147a0f27075483a9c14620a35078f808541be601e706f68108420920a4907ca84b340c49001589a680de414ba034d01ae80d6c147a0f270754828c4146a03310710811141ee201a70844800541c920ded071a807dc01be10488033c2964012e0a5b00558439414c612d7078784994149e00c5035484e3c14c2010905268053c02ea133d052e805542606026f026584fdc27b2138b07a3813d40422021308a181264093a0df309568376c14920f6903208375c034a052700334069614ae0f2d053183c8c1e3e136b02a380ce4223a042108c98295401770ebb039a4019e1e820daf052684b5c27ee0a3d07a283c9c14620a350291814dc0a4a052906e28373c1b7e0db506d5802ec0c1a008501c18022c269a01fd06f6400ee04020a4b05318025c14b612d7078784994149e00c5035484e3c14c201090526802ac029e0175052c8046c0996138b099e84fdc27b20a5d01a680dbc06ba035f02b184c0c04de0a3d0793828c4146a0f250790801440bda0067026f8222c09ba04c101088084c0ed6054302a4837dc0e820743074684d34007612ad01bc8393414920ded072f837bc1c690067852c84994149e0097052d803140d52138f053080424149a011b096b802ac260604cb09c583c3c029e133d09fb84f6414ba034d01af8014404020a4b053180d7402fe017502b1809bc26820067089e80f64079a04e302a181524223a0521029181494269a039500d28295c1e5a086b091a800ec066e0e4f07b8400ee012e0a5b096b83c3c24ca0a4f006281aa4271e0a610084829340156014f00ba84d340722037f052c8046c260604cb09c584cf427ee13d9052e80d3406be005102f680dbc04de0a3d0793828c4146a0f1f001d842241bd60df707e380854048a01e680d2c2974069a036f01b983c9c14620f23019883884088a01f5010a809dc048202348033c2974069a036f028b8167414c20f270790813d404220213024c812741bee01f500d28019c066e136b02bf8110c269a039300ff4019e1bee01a505278296c0bda0a5d01a6816741e4e0a3507908136400760def00338081c1f8e01ff09b28110c0b0901a585278296c0bda0a5d01a68167414620a3500d38069409b2003b06f78019c1f8e1365071f80ca426d501f586fb82974069a059d01988111403ea057f00d3810ea04df12d7052c83cdc0eea13ac8100c4e3c14c20097052d8132c14b2138b09328293c018a06a9096b83c3c0156014f099e84fdc27b20a5d01a680d7402aa13030084829341d520ea7051b828cc236e06e7030984a7c149205f30322808040da20725039383afc1d961059088b81eb410b60fe90840818fa040312d708db84fdc271e0a61004b8296c099600c500558055424ca0a4f03548184c079e0a5909c583c3c029e133d09ec82974069a036f098180424149a06e702f9809bc042601f5086580844253e0a490531805d406e2051702b1828f41e4e0a31051a808040c820df3026e837b40a86054901bc8107c26990201852c84994149e0097052d803140d52138f053080424149a011b026584e2c25ae0f0f00558053c267a13f709ec82974069a035f098180144040205ed044584b220be7068f02f981a420c830a5908728298c25ae130309c782984012e0a5b006280424099613f709ec84e2c147a0f270518828d4042202130865813d41d1e0df300fa8450c0932114506f6838f406f2114907458103e081e05468100c4e3c14c200c5004b8296c0156015509328293c0d5212d7030980f3c1e1e014f099e8297402120a4d00ba846dc066206e7053184c0c09960a5909c584fdc27b2034d01ae805fc0236036f028b80d7c0b3a005102f681a4404de021101098432c09ea02010747807d40932095b021d811141c9e057e8137c3c3c227a0fa5031283b2c0c9e07268100c2964012e12d7078784994149e00c5035484e3c14c20a5b0084829340156014f03738046c260604cb09c584cf427ee13d9052e80d3406be005102f68184c0d22020103a0826cc0c8e095f04a1824f4136a096d00aa84a7c12b203cf04bf805d4236e033104cd8253412e60a6309078270404dd) (ReplayFast.packedGroup 2 0xfd807e8295c1e5a01a707b884d8c246a0f3b039e821ac1d7e0ebd03938187c251612cd03e1820fa034f0a4d052d828f41e4e0a31051a83c941e420339019b81db42112074103a18060c034b12ad0524403f60662044507b84037e029e01550354828f41e4e0a31051a81bb4034e0727084483b2c0306061f096682922010f094309c782984012e))
def a3 : List (Nat × Nat) := [(10,0xfc06e830c1820a90400150078020), (29,0x30417c0bc05c02c011e040), (51,0xbf05e01fc0f806183041780b805802000fe07d03b01a00c205802a010007a02f), (67,0xca05f82f817807f03f01ba0c306082b815209604001a00a803d), (93,0x3b01a00cd065031011e04c), (111,0x1d00c306082f016e0b005481fc0fa07b03c81980c803f01e80e405e019), (126,0x1fc0fc07883a81d00e407003741aa0ca063030c1820bc05c02dc1600a904b02000fe07d03d81e40ec07003601980c806102e01600ac04001f00f407203401780a0040019), (210,0xf406183041700b5054825006802c), (256,0xfc06e830c1820af05482000a8020), (311,0xd7064830c152054), (519,0x17c07e02000fa07a035817007802d), (761,0x35c17c0b805b82c814c036)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76b0859808060bd60fc280ffc396402e213df09614025601fa138f053080054148e00870528805341cb20a59004b8296c01be0a63006782994022612d70981839a427161265052783aa41d4e0a37051983c841e3e02ef095b80bac14a61111052e83cdc0f6e07b303d381cb41fd21349076583af41d8601fd07708191403fe020100e080254041701d702af8150c014e1029088e82924040f060f085840806148e0a510734805dc02fa0a4908598183c260e01d700e9c070c1efa01a3090a8292a012b0113052c84e3c14c212b7089f8176c14c6049d026d84994149e00fd0175829740f6e0a37051981e9c012e02ef078f83c8414a612d7079b81cb41d960ebd00fe83b840c8a0ea7075481ecc1fd2111109ed80054148e00870528805341cb20a5b006f8033c14ca1303073484e2c1e4a01c100e78074403a601d702af8166400a612670054817b40eda080303ec81f7c14ae0e75004a8067426d6054702c38292c1096124280cec28f41e4e0a31051a800bc21120e1100ce402560882009502bf8068c0be501ff85318291c14a2014d0250843ca03fb0a5b07218445403ef05eb03ee81822022700870528803f41cb212d7098180054148e0e6909c782984029a0a59004b8296c01be0ea90753828fc149a011307ff81ed414ba02eb087d807d606da051701b2807be038201e7827580436021a00a68089c2934010e0a51007e83964002a0a47073484e3c14c2014d052c8025c14b600df09328293c019e04a100b8829940382050b07a6813cc256e12f50952403f6271e0a61000a8291c010e0a5100a682964012e0a5b006f84e2c24ca0a4f075483a9c146e0a33079283c84147213db03bc84a340bce126b09ec83cec0ed60a65044584ca40f6e07b303da83c040fba0fe9053183de41dc211f50526844ec1c8a04f300b88175c0a16056f02808142420ee0549008c8499c034207ca8043c4e3c25ae12650527829641e220087007e838dc1cb20e5b052e81d64124a12d9099e81c8c0d3e06950978403f6271e0a61000a8291c010e0155096b84c0c1e220a59004b8296c01be134109328293c1e820ea9075383d0c147e00fd07ff81ed40f5e07c5048e8419c14ba128b087d80d7c0a2e0365008981a7c0d2a12a50025829340eea12510984820a414920e690369820d40e4601758768821920227138f053080054148e008700aa828fc1d520ea7007e83ffc20ce0a59004b8296c01be07b5052e843ec0a2e04eb01b280d7c25ae091d03e281ebc0eba1303078884994149e0109008784e8400960743008984df2021312d7048e83c44148e1265052782934268e1251052481b4c106a0ff10948403f6010e0097052d84e3c14c2126505278296401fa069f034a84a940eb212b703ba8031414a500fd804384e3c14c2001505238055414b20097052d8037c019e0a6509c584b5c1e420f1f007e8042402ea01a7852e8031414a613db079b81dd40e5a13a1075e806061be21023073c805fe067211928062c4e3c14c2001505238055414b20097052d8037c019e0a65096b84c0c2716126509ec84ca41be213a101af8145c06de074303ba8012c009a118107a6808440426130506f9837dc01890175896b83c4414b2075903b140426271e00970043803f414c2001505238055414b20a5b006f8033c14ca0a4d0961815bc0a2e0109052984f6c0eea12a48084c2934271e00970043803f425ae0f11052c84e2c27b20df103ac824941e06133d095284f0414b213d909c78025c010e00fd096b83c4414b6001505238037c2716134109328293c1e820f4303bc84cac1e720925099e8219413a20828807ec4b5c1e220a61052c80bbc256e02eb09ed84a940ec60a5c806fc2984227a03e9052981dd4224d00cf89c78298414b20097052d84994149e088900c08297405d6138b096b845441cf2034d01b78145c06be1303000a8291c0576118107a681d0c0ef2077500258013414a60211086584c141be600c5871e81362010f12d7078880054148e0097052d84e3c14c20a5909c584d0424ca0a4f07a283d04146e0a33051c84f6c0ef20eff09468179c0d3e13d901f4849ac1f0a0f3b0300829941d9e123d077584cb4251607b303da824940fba0a630394821941dc2111d0023c1b04107d0015804b8296c271e0a61096b84994149e0f0f006281aa402120a4d00238053c14a2133d000a8019e1cb60a5c8023c4994149e0a59051c81de41d56002982e983e3a002b138f05308025c14b600c500848293424ca0a4f035484b5c14b200ab00a78046c002a075d048e84e02002b0097052d84b5c1e1e12650527803140d52138f053080424149a00ab09818053c09960a5909c584cf427ee13d9052e80d3406ba017f00ba80d8c0b3a0563079183c8414c602010525800540da200fd00238392c0052113d01ec80f3409c604df003384dac0a9a0339019884474019e0a57052483cb40e7e12cd07e04019e147a0f270518828d401be1089072180cdc1c3e00728014c2964012e0a5b0055803f421ca093f000a8392c018a004709c78298402120a4d03688080414960a63096b83c3c24ca0a4f035484c0c029e04cb09c584cf427ee13d9052e80d3406ba017f00ba80dbc06c6051702ce8158c04de0a3d0793828d41e3e021100338021c1be604dd0260812f40bd6114500148386c06fa006500f78069c0a9a0e8d08ce8079a034f057302ba801cc26c900fd800a8080414960a63004b8296c25ae0f0f09328293c018a06a909c78298402120a4d005584c0c029e04cb052c84e2c267a13f709ec82974069a035d00bf805d40236051701af816740ac60f250790824f400a205ed00438138c09be00fd09b581534067200cf03b6829240e8207430956403f6018a138f05308025c14b604cb052c84e2c24ca0a4f035484b5c1e1e00ab00a784cf427ee13d9052e80d340ac6059d028b80424149a130301ae805fc04020015049e8046c06be005102f68021c09be03cd01ec844f40da20a4b0531805d402aa134107a283d041e460f21029e8037c01f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a300d0829241496060f08598191405770ee10137c3bdc0bd607dd0123c3adc0c110245896b84c0c14b211f509b0844fa04830a5903d381edc0eb2138f05308025c14b6001505238037c010e0a5100a6839a401fa0a63004a807fc02260e59096b84c0c24ca0a4f051b828cc1e4a0f2100e8802d409fe01c108968029c09da017d05248222c0c1e) (ReplayFast.packedGroup 1 0x9061cd200fd05318025403fe0e59006782994022612d7098184994149e0a37051981d640f6e07a701208091409d6050b0282807040386112d07be8029c02fa))))
def a4 : List (Nat × Nat) := [(10,0xdd06182a4100054), (20,0x6c035c1aa0b705a8264110018), (35,0xfc07683a81c80cc06082f417606c), (51,0x70030c042019), (67,0xdd0618304100054), (74,0x3f01ba0c305c02000b2054), (98,0x1c00dd06182000fa05802a0124040019), (103,0x1fe0dd06182000fa06802a00e0040019), (111,0x1f00d706a830c0d2029), (126,0xdd06182000a8018), (132,0x12807e83681860c105c02d015009c0340150070008), (134,0x2500a803a81a007a03801a80c0052008), (137,0xdd06182d0100054), (186,0x4001e20ec07402c0142070), (191,0x34018608e03f81840be04e), (192,0x5801c00d0061823810007f03081700b0020), (206,0x44018607f03e81ec0cc064028013406002000e006402e008), (211,0x3e01e20e006e835c1aa0c6062030c10007f03e81a00b805802a00e0040019), (233,0x2800fa06183001780bb05902b410007f02080e0060020), (243,0x2f012807c02a0100079034016007a03801a80c0052008), (247,0x1780a004a01f00c005402000f206802c010407003501800a4040008), (250,0x5841f00c005402000f206802c010407003501800a4040008), (251,0x70835c17c0b7050027c11c01e), (254,0x7083601860b7050027c11c056), (255,0x7c030010007d03c81a00b004101c00d4060019), (256,0xda06b82dc16a0b304e025c12408a), (259,0x7602ec16a0b00568230058025), (261,0x14107e03c41860bb05a82c015008c04001f40e806802e013408203c01c00c0052008), (288,0xfc07c03841ba0d706a830c1800b805402000f206802a0104070029), (291,0x37817c0af050027c12c01e), (311,0x3841ae0be05b82bc13e01e), (349,0x3841b40d705f02e816e0af04e024811401e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61307d24091625ae11e3052983a0c002a133909608442c23920241875d8464a03fb00a7052c802ac0f0e078b03c4829841d520ea703b98401402260a6502618074c0f0a0a53096b84c0c1e22001509a0849941e4a0f1f019e807f409da04f1089e80fa42286108503a8848d40bb6004b02c7815fc26ee020b877784b9a03fb00a7052c802ac0f0e078b03c4829841d520ea703b98401402260a6502618074c1e8e0f4304468005425ae130308ab8298c1e060925079c83c4424ca0a4f079283c7c0b4604ff00258013421ca003903a88075c0e5201ab037384bbc14960e6302228072414ae017700bc81f541492109509454075e0e1213a680e9c298414c612d709818005414b20f25078f82934254604a103a8813c421ca13128089c3aa41d4e0a59005581dcc200a0785052981e240f160787053184b5c014e13030781824941e720f11000a84d0424ca0a4f07a283d040dd60729008481b340d7e06cb05248399c021e080907418478c0226113d084183e3414360843042282864107e0a5705258281c03e60e2108838069e04e20e1900d0c09f41c690113852983a0c002a12bf096084724234d010f851b828cc102e10ad07f24042614b20f25078f84a8c230a07508055c298c25ae00a7098183c0c124a0f3907888005424ca0a4f052c83c941e3e0f8303aa8206c102610e9052684394068206a1087e84b7423ee02e900558174413a61279039081c7c2022117d037381b7c0faa0a4b09178295c1c42030f00f980d5c06e609d900298111404e100ab851b842a4221d00a7878184b5c124a0f39000a84994149e0a59079283c7c147213db034f81e241f06075703aa8206c10260a4d02eb81744264a034107418029c10de087b0530803f414ca12f50278814140a26051701ab802ac148e03e907058494402120a49079f848bc0da608350187823aa01570a390992829640f121265052781a7c27b60f03096b824941d520ea7005583dec1d56100507e884e4c239a1182807ec4b5c124a0f3907818206c1e221265052781bac0fc612630067c45dc0e5100a7851c84f6c002a0f03096b824941e720a5903c48204c1d06081b01a084c941e4a0f1f03aa817441f060a4d09328293c0d3e0f110531843a423ee1279005381c840e3e10110993845f40dce06df0532803160faa0a4b09178295c1c4204450187807cc1f7603568053c3c0c1e3e0a59000a83c941472078907c18293424ca0a4f034f84b5c124a0a6308fb81d5c096210e909ed83ce410260e83040d80d04264a075502eb83c4426820a3d0793828c4146a1359050e8014c1442008705238382c012a1007008a8208407a203dd00ed8165406d608af08428072406ae0887050d80684012f031109b94025614c60081004182924245e030f01ab80db40ac6037301b080dbc0392054902a18499c034211208043c287414b20a3903c484994149e069f096b824941e22081f07ce83aac13d6126f04574014e14b20f25078f81e240eaa05d1096b824941e720f03040d84994149e069f0788828dc14660a65044081bac0fc61263093f81ca41dc2081f078983c540d1e0903042284a5a002b12d709328293c14b2138b09c782984012e0a5b000a8291c01be008705288053401fa0e5900898043c14c60095006781a6414ca005300d382974018a0a5303ba84e84014e0df107be839e4237501a7807e84e3c14c2001505238021c14a2014d072c82964012e0a5b006f8043c14c600cf053284994149e0113004a819341cd20a37051981d640f6e07a709a48029c038201c3089683df402fa01a300d082924149601d3015d4029e00a6126505278044c021e0095034c8021c14a200fd072c84e3c14c2001505238053414b20097052d8037c03a2050b09974014e021e0a63007e84e3c14c2001505238021c14a2014d072c82964012e0a5b006f8033c14ca120f09328293c022600950326825840d32094504e18270425ae130304b4839a412ee09a304a88263c1376138b04cb84d04135e09c504b3826341e46098107928262c1e42097b078f825e41d520ea7051b828cc05de12b70175825f414a6099508888449c27a2099f052e83cdc12c607b703d981e9c0e5a098507f484d241d960ebd0761807f41dc2005304d88069c0d8e017704b78255c149201d300eb8142c014e04f303078222c12920635031c826dc0ed61245088e8215c1e2e06290316817b40cee07d903ef8269c135a097304ae8254c1282094d04c48266c125901d380e982942034f0a630523829441cd2020b00e04014e14b200fd09c78298405d60a5d03db828dc146607a709328293c012e12b7017783c7c1e420a53096b83cdc0e5a0ecb075e807f41dc20ec3089384444002a0a47004382944029a0e59052d8037c021e0a63006782994012a0113026d844fc0cba065b0029805dc0a720a49031a818e40c52085f0525820541efa07df02cc84daa00a7010f004a8044c14b2138f053084adc227e065b04b781974129205db049e8136c136a114304d9803f405d60a5d03db828dc146607a709328293c012e02ef078f83c8414a612d7079b81cb41d960ebd00fe83b84002a0a47004382944029a0e59052d8037c14c600cf09a481ecc130a069909e88258c133e112708888265412fa0a6509078193412c2094504e182704260609690734825dc1346095104c7826ec2716099709a0826bc12ce098d0791826041e4a098b04bd825e4038201d10029817b41286076d03b581f640fbe0679033a8262414ae099b04a6825cc1f2201a704ad8292c0c7e06290317848d410ae095904a9826ac1352093a80d3c067c088a134a8087c044c010e0a51007e8396425ae1303000a8291c1cd2138f05308053414b20097052d8037c0f6a075d052e8043c05d610fb01b680d7c06ca12b309d0807040096004d0053802a40e86130a804ac021c14a200fd072c84e3c14c2001505238053414b20097052d8037c271612d7079083c7c14c600cf053280254034e138f053082964012e0a5b000a8291c01be00870528805340481) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1b017781ca4035606e707a78214c0b3a0a09039f83aec221502ef852c802ac0f0a0a5303c38298425ae0f39005384c0c14c6078b03c483aa41d4e07730802807f4002a0f0304928205c048a03e9052384d040226113d09bd83c4410ca0a6502618074c22ae1265052783d141e820189036582924107e0e67050380724220e019f0761819220577) (ReplayFast.packedGroup 0 0x3fb0a6500fe8205c1d0611e30122844f4210a))))
def a5 : List (Nat × Nat) := [(10,0x6e830c100054), (41,0xf907083701860c104c81f80f0054), (67,0xf9070830c1820a90308150082018), (74,0x10007e03e41e20dc06182c010007f03a01c00c205e02c014008203c01c00d40600290128080028008), (75,0x17e07f02000fe07d03b01b80cc06403081780ba042011007802400a), (83,0x70830c18208002a00e0040018), (85,0xfc07083601860c10400150070020), (98,0x1e20e106f83701b60c305702b410007f03e81840bc05802b8140092020), (103,0x2000fd06d030c1820be05c02c014009e), (126,0xff07e83841b80d80618304170054), (132,0xfc07c03701860bd05a02600a8019), (135,0x2000ff07083701a00c305d0280138060), (137,0x3fc1f80e1061830417008002a0104070020), (208,0x53c0a00300100038018008), (211,0x33811a06e02f014009e046018008001c008), (233,0x7e03e01860b404c02000ec05802a00e0040019), (235,0x1ec0f506082f41700b705a8258082036), (254,0x8003f81f80f807883a81cc0e106e03401940c8063030c1820b805b82c014009804001f40f207002c015c0a804902080e0040008), (261,0xdf06b030c130097), (288,0xde068030c11a04e), (290,0x7c03781a00c8061826010007d03401840b005702a00e0040008), (349,0x7882e016e0af05482200d2028)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33100d440e2614ba0a61017584b5c26060a63000a82964146e0f23079283c7c2546075108728012c2152035f08158295404ab0f33039b4025600aa12d7007e84c0c14c600a7052e83c44002a12650527829641e4a0f1f035082484235a131707c181d5425d210f1096e8293421ca0ee30174847dc0096071f039480744035606e7030c8072200ab00fd05318029c14ba12d707888005424ca0a4f052c83aa41d4e0f25078f828fc27b6069f099283a0c00aa0a61087481de40bf605f9098881784200a113d01f481d44238e110309518450c0a2e06570278841a40992068c802ac029c14ba13db074184c9425ae00fd09818298c002a12650527829641e4a0f1f03c8849e40eaa11c7087280d7c00aa003100198095413ae0094812ac296414c60a5d099284f6c1d061265052781e4424f211c701b78158c1e4a0015078f81d540ba2075708da8293409620eff034f84b5c124211f7078884d040e3e1011099381b7c25b60a65091780954223a041d02a481484084613e3041080f4426f5009589328293c0d3e12d7007e84c0c26b20094807ec298c014e0a5d096b83c44002a12650527829641d520ea7079283c7c147e0a3909ed83bfc0d3e13250741803f414c210e903bc84c440bc21005089e80fa40ea211c7052384a8c228605170755813c42206106902618198414ca09150394403f6014e0a5d051c84f6c1d06132509328293c0d3e0eff053184b5c1e220015052c83aa41d4e0f25078f828fc124211b503c8849e4149a075703aa8471c23c611f70258817440ac60389044f803f40e42071f080884c9c20d206df096d848bc04aa1382807ec29641e4a0f1f000a828e40f22075701c48227c111e12d7078884f6c24ca0a4f034f846d4149a0a63005382974264a0e83093c8471c06d604b1077f8248423ee075502eb8045401fa011901b280db4246209dd04fa807240dda068d0347817d413c2110304f78402a0877136f08e484792071312d70788828e427b61265052781a7c236a0a4d052c8298c014e0a5d099283a0c0f22127908e380dac1e4a0f1f000a81d5c09620eff0490847dc0eaa05d7008a803f406de056302e88478c26820389038f84044264e06df096d82994245e0255088e810740a9204230410822bc110e13828211c28f41e4e0a31051a84dbc10ca081d01088084c03c601fb00fc837b406f2134c81c4c4b5c1e220a3909ed84994149e069f08da8293414b20a63005382974264a0e8303c8849e4238e036b079283c7c002a0757025883bfc124211f703aa8175c022a00fd09188025201fb0ea90753828fc1c1a0e0b05238207c24050095896b824841dfe1265052781a7c1e220a6308da8293423ee0a59005382974264a13db074181e4424f211c701b6807240dda072901b583c941e3e001503ab812c40eaa05d7008a80dbc06ca056308f184d041d520ea7051f803f414ca009500cf8291c1496081f0309841841ee900fd88da8293414c60a59079283c7c002a079103ab812c40eaa12650527849e425ae092109ed83a0c264a069f077f83c4426820881085382074103e082108928472425b60a57088e802ae1e5a084304344029e25ae0f1109a084994149e0a5907a083aa41d4e0f43051f83ce4124a00a70981802ac02260a610833803f407120695034e82934148e03dd03c28294c07d208290432820d4106e0833052483fa41cca0e170928802d40a0a00dd00258107e203a04ea81eec291c14c212d709818005414b20f25078f81d5425d210e5002584c84227a03e9089340e26014e00ab007e8044c14c20f03096b824941e22001509328293c14b20ea9075383c8c1e4a0f1f051f80e240f0a077305298401407ba0721038f8461c0dd606e7037681ba420d207510525845dc119a0337080440f761d520ea7052c80e240ee6100503c28294c014e00ab007e828fc02260a61083384b5c26060f03049283ce41e22001509328293c1e4a0f1f01ee83f7410f206cf03a881ca40bb605d9037581b9c20d2004b0945829941496058f019b84d8c25dd03dd875483a9c14b2038903b9840140f0a0a530053802ac01fa0a3f00898298420ce12d7098183c0c124a0f390788800542682126505278293407ba0a6502618455c083e072900d581b9c14960e6300e4805b41492122f041a839f410ca0869089e848d425d9041f8053802ac01fa00150089828fc1d520ea705308419c25ae1303052c81dcc200a04c308ab81e1414a60925079c83c4426820f25078f806240da606d50524843b41cce075100e48450c11b6019f02788485c10ca0a4b0286839f4227a12f281eec3aa41d4e0a5901c481dcc200a078505298029c015600fd051f8044c14c21067096b84c0c1e060925079c83c44002a134109328293c1e4a0f1f037581ca40d8606d508768043c0ea20e83046d8219410d2113d042184b0423cd03898053802ac01fa0a3f075483a9c02260a61083384b5c26060f03049283ce41e22001509a084994149e0a59079283c7c1f060755089784ba4149a10e508c381ca4009601ab03738074409fe0a4b02758398c227a01c909238219201fb0113053083c0c25ae0925079c83c44002a12650527829641d520ea7079283c7c27b6069f03c4849340eaa081b007e8274c0ba2117d053281c84220212f5037381bb4200a037f819b8292a02270a5903c38473a015712d7005384c0c124a001509328293c14b20f25078f802ac0f0e078b03c281e2414c20a53008981a540d3a0a4d095180424148e075101f4843942642004a8089c3aa41d4e0a59005581dcc200a0785052981e1c14c2078905318029c1e0612d7049283c44002a1265052783d141e8e0a37051983c8c1e4a0a3f008981c840e3e1011037581b9c0dda06e9083480424067b0a650525841cc24760337853280cf40faa0a570194c07cc1cee02ef8222807f61c420fb88089c3aa41d4e0a59005581dcc200a0785052981e1c14c2078903c58298c25ae00a7098183c0c124a0f3907888005426821265052783d141e860f2307908044c03f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa3f08e3800e40a2e13390278844f407d202b7083481324148e07a3034683abc0cae11028182c03f4014e0a5d004a8298405d612d709818298c002a12650527828c4146a0f23078f8074400ba00d701af840ac1be2034f052a8485c245e0305018883ccc10760a49039b8399c02ee0e1900e4838d4019606ed0729839bc01c20e3f0525806c4236e) (ReplayFast.packedGroup 0 0x1e8c4b5c1e221265052783aa41d4e))))
def a6 : List (Nat × Nat) := [(42,0x7e030c1820990400150070020), (74,0x7e03e41860c10400150070020), (83,0x3841860c10400150070020), (85,0x4001fe0f1076033c160070), (126,0x7e030c18208002a00e0040018), (137,0xfd07c8384186054), (254,0x7f033810007f03b01b80bc050027811807c02f), (298,0x3c41b80cd065031011804c), (375,0x3f819c08003f81d80bc050027811807c02f), (386,0x2320fc06183041000540280104070020), (404,0x3f819c08003f81d80bc057027812407c02f), (411,0x3f81c20df06d830c10007602b812407c02f), (414,0x3f81f80f207503841b80d2065030c1820bd05d02d415c09e049022810007d03b015c09203e), (447,0x3f81c20df06d830c15c08003b015c09203e), (452,0x3f01f00e006182d013008002a00e0040019), (488,0xf807a83801b80d906a830c1820b805a826010007d03c81d00c205802b81500a004901c0080032017), (494,0x10007c03601860a804c02000b005401c00d4040019), (527,0x5e02580f805602000f206c034016007003501800b402a00c), (529,0x5202000f907883b01860b003f81f40f607003401900b00570280134092008), (541,0x29010007f83c41d00c806182c00e006802c015c0a0008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7026f8298420ce12d7098182474002a0a5d00cf83c44268212650527829641e8a0f4107a1828dc14660f25079083c7c149a01ab03aa81d4410f6033907a580d7c0a2e035d099c8012c009a04f1089e80fa4002e0a47029382994098604c5052d817b40ed212c9029c81b8c0a7a0f870432848d4106a08db0429841740fce11030945841641d860606829ec292c14ca0a4707a283d041d520ea707a183b3c1e5a061f052b84174088a08350429821b20a73091d078883d041d520ea7029b82194106a08db082e84b3c0e510537852383d041d520ea7076883b3c0e520111030f4149e1d4e0ea907cc828fc14c21067096b84c0c123a0a5d078884994149e06eb092d813cc1e6e02b703d140ce614b200550792800541e3e0751043d81d541d4e0ea900eb83e64147e00a7026f8298420ce12d709818297426821265052783c8c1e4211e3052d8138c227a03e9052380ce4009a05ed088681da41112088b0532813c4066204fd052b8149c1e5a073f03418452a06730a4700538015403ae04df089e8297425ae11e3052d8296410f60ea7075483e64147e0a61083384c0c26821265052783c8c1e4a0f21002e813fc09e2088b029381bac14ca0339019881da414ae068108a04149e25ae11e3048e83c441e460f2102798299406720331052b83cb40e7e0865075f8236c0e5104f3852d84b5c1e2212650527829641e46057d08998275209c712d708f18296c14c20ea7075483e642606001500cf84994149e12c10275813fc263901ab8526801541d4e0ea900eb83e64147e00a7026f8298420ce12d7098182474002a0a5d00cf83c4424ca0a4f052c83d141e8e0a37079183c8421ca10ed0025842a41dae0ed9077183ba403a200f101af83eac0e52034f00d581bac0dce0a6505258076406720331073184d8c14ae01c9079681cfc02da0e230524803a4106a08eb031b827c4118504df896b8005414ba019f052c83c941e3e086f098b81d5a03af0055000a829641e4a0f1f00eb8132e0ba604b1843c81d4203af00a7052e84c9425ae001500cf803f4069e0517002a8025414c21265052781a7c1dfe13db048e83c4414b20f41075483a9c1e4a0f1f051f812740ef205e10988840140ea2113d01f4821ec148e04f10755841a403ad049d800a8025414c21265052781a7c1dfe13db096b824741e220f41075483a9c225e04f1027584bd4227a03e905328291c0dd60eab00ebc1ca42206011183698417201fb12d709328293c14b211e3052d81de4261d0095852c83c941e3e0791043781d5a00ab12d7000a8029c14ba019f09328293c01fa0055004a80e240d2a011080cfc3c8c1e420f1f071d83a0c1cf20e7f024e8294a0223019f007e8029c14ba0095053080bac002a10e9002a84b5c26060a63052c83aa41d4e0f25078f828fc02220a53079b81dd4200a11c701af8145c2672004b089e843942796075107658450c09e210690261840c414c9011180cf8029c01fa0055004a80e2414ba0a61017584b5c26060a6307888005424ca0a4f052c83c8c1e4a0f21078f8075c14b604b1048a8299403b2056301af8145c06ba1339002580134227a03e901ec80f3421ca05ed052381d44228604f1044584b240ed20a4b025e8132c0e160707008882954245e07370857829241c32128b072f838d409b707e700cec388414ad011185238296421ca12d709818298c24ca0a4f0187806741492060b03128440c0cf60ec30337818d40222135080cec298c08420e5f02a1815341c96019c8265c293c0d1a0653032b84b3c0e4d04bd852383aa41d4e0ecf079983cb422060fe9052b8182c21020a488258c075c14b6019f0053803f400aa009501c48297414c202eb096b84c0c14c60f11000a84d0424ca0a4f052c83d141e860a37051983c941e420f1f01e880d7c0a2e1339002580134227a03e90872817b4148e075107cb8450c09e2088b03b4812c410ce04bd0532848d410a607f103f38469425161073077d81c7a097b06eb03f48469209630ed1076781c7c0cc2110281e8c297425ae0f11000a84994149e0f23078f840ac03b20a55053283ccc0e6e06eb0182c3b140e4101d7807e8029c14ba0095053080bac00aa12d709818298c002a0a59079283c7c238e035f00258013421ca03d103a84067e002a0095087482984014e0a5d096b829641d520ea7079183c7c03ae091505328067c14a60f3703ba8401409860305073f82954242e0737042f8417a060b00fd005382974012a0a6101758015425ae130305318005414b20f25078f80c1403b2004b028b84552033f12d700eb8245414ca070f038c8029c01fa0055004a80e2414ba0a6101758005421d21303053183c4424ca0a4f052c83c941e3e0e8301828012c009a10e503a88450c07a20a5b02f681104227a03e901ec80f34148e01d901b68158c0a2e035d02788222c2592068d05258195c1cc6019f0881807241d86017700bc82924245e06350187806740943111d02a64076614ba0f23078f840ac069e0a55019c80cc41e660241039b4075e014e0a5d000a84b5c1e460f21078f8076414a60f3700eb839e41cfe049d852b82954242e0737075d8417c10ae073c80ebc3aa41d4e0015004a843a414b201d9052981dd4200a12d7079b8029c01fa005501c48297414c202eb09818298c1e221265052783c941e3e0a3f01828471c0096004d028b84ce421ca0039089e81d44279611430765813c420d204c900eb81ca203b300a7007e80154012a0389052e8298405d60015087484b5c26060a63078884d0424ca0a4f052c83c941e3e0e8301828012c009a10e503a88450c07a20a5b02f681104227a03e90523807642056030f02b1840a4149206cb03058189422060ecb0767844c410ca067b09a9819ba03b30a47078883c8c1e3e0a55090b848bc1e660737041d829241d8a0e1907618399c02ee11030306819840192072900ec81266035601c88220c2974002a1339096084c6c069d03d1852c8025414c211430053829741d0600fd002a80e2405d60015087480f4414c5) (ReplayFast.packedGroup 2 0x4df05308419c25ae001500cf84c0c002e0a59079283c7c10f2075102ed8012c06be034f08f18296c221a0f8303ba837c409fe0221002e81b3c123a0f1109328293c1e460f21089e813ac042605410474820d410c20833042b829241fd20e1700d581bac241a0a6480d5c1ca40e4a0ebf07338464c04da0e34800bc01541d4e0ea900eb83e64147e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8e9041a820cc14920fe9070b806ac0dd606e705328292c06620e5f052b838d41e5a04c5871181cfa035707290768806aa067300a7052e801541d4e0ea900eb83e64147e) (ReplayFast.packedGroup 0 0xd5c084c0a82))))
def a7 : List (Nat × Nat) := [(11,0xc306082e016808002a0124070020), (42,0x3f01860c10400150070020), (74,0x1fa0f906e030c132054), (126,0xc304c81840be054), (136,0x7e83901820bd05a029410c084), (206,0x67030c05e00f), (207,0xf106e030c0c2051), (213,0x14808804001fa0f407883781b80ca06403181860c105e02e016e0b004302100ea068030817c0ba0580280124040008), (235,0x30c1820990400150070020), (236,0x5801e20e006e030c10007f03e81600a0020), (386,0x4001820be05c02c011a040), (412,0xe9061830417008002a0124070020), (488,0x16008003801860c105c02000fa05802a0140080020), (544,0x7c03801b20c304c025810006802c01500a0038010005c02a008), (588,0x14006082fc10004101e00e0060020), (590,0x5e01fa0d8061830416809904001600a8038), (592,0x2f80fc07883b418608003e81e80e805c), (600,0x7e83701aa0d206202d4128054), (606,0x11007883a01a20c305c02d416006101780a0040008), (610,0x3781a00cf065031809c00f), (613,0x7e83701aa0d206202d4132054), (621,0x1be0db06b830c05e00f), (623,0xfd07c83801860980400150070020), (625,0xf806c830c13008003a01a00c205f02c0150070020), (633,0x2200ff07e83a01860c105f02e00e006102b0150040008), (667,0x4001fa0e8068830c1820be05c02d0160028), (670,0x10007f03f41e20e8068830c1700b405802b80e0028)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x651032f81b9c0dda0a4905258397c09ca07a3029cc208c09cf0eaf08814139614960a4f0753817b40ebe07e70270c1a2c14ae0f95021dc1114208503dd85328298c1e8a0f47091c40c4624ca0a4f096b83c4414b205d909e68291c27ee0ea7075483e6426060f25079081bac0e420725076584e640cbe1103089e81cac0f4611c902f681fa403f3088903b44028e25ae0ea70754801241f321303000a8014c14ba019f000b8015414c61265052781a8c1e221341052c828f41e4e0a31051a83c8c1e4a0f1f04908028c09c204e702728052402aa014f05268291c07a20f83043a8207c22f6056302ce80d7c06ce036f03c681ddc0ea20211010984014234602b300fc84d7c0876136f00188292c14ca136d09bd84dac061e0311029f82954245e1089039b829241d220e19019ec397c019100a3896b824841d4e0ea9002483e6426060015002982974033e0017002a8298c24ca0a4f035183c4426820a5907a283d041e460f25078f80cf407a2059d01af80d9c06de03dd075f83b141d960ed1077d83bd421e2075b03c681ddc0ea2100509738439421da11e309c380144279a0a65015a822cc10ca0867044384474246a057f02c381bb40a520725080481b2c0da20651032f81fe41492083f03488440c10920e65039b84a5c1c2e00a3006440ad614ca0ea90753829640eee100503c68294c25ae1265052783c8c1e42081f04108224c23920213052b846dc056a073d094b848d40a4f06890279c1bb40afd03dd896b824841d4e0ea907cc83c44002a134109328293c14b20f25078f84a1c0e3e0721053284ba40dce06ed037481d6c0eee12e703a8840141dd211e3087681b2c0ca203dd045984574110e0423891a815fa07bb12d709328293c103e089301a0c4a5c0d15033d896b824841d4e0ea9002483e64002a0053052e8067c002e0055053184994149e06a3078884d0414b20f25078f805040366014b05268291c1f060875040f81ddc1166130d08028221c14ca11c708f18167401cb057f091a8219c22ba0ecf0043c182c22050049896b8005400a60a5d00cf8005c00aa0a6309328293c0d460a59075483a9c1e4a0f1f09ed803f4069e056302ce8145c06ea00870530843a40ef205e1080281d442286033d048a82994098604f5005680f64148e0049007240cf614c20015002a84994149e06a301a08053c06790341852c829841e4a0015078f843a40bc2075108a184a8c1d520ea703bc840141dfe12d7078884d0424ca0a4f051f84c9c0e3e0721053281b2c0dda106907a7813d4246a113d08ae40cf614b20a610792800541e3e10e902f081d44228612a3075483a9c0ef21005077f8015424ca0a4f035184b5c1e22014d00db8291c1d56060302f280cf4098604f5089e83e940c3e0681033081ca2067b0a47053184b5c1e22001509328293c146e0a33053281bac0e52113108398198414921103031381a1405da0a55090b820ec10ae054b045f8240a05db030f08144021e00a60a5d000a8005c00aa12d700cf803f4069e0563077f8298c24ca0a4f035183c4426820a59079283c7c1242079108da81d5c0eaa0a4d043b8021c113e014300a384c9c0e3e101109bd84b6a010f11b5052683c94002a0f1f052c81e440eaa12d7049083bfc24ca0a4f000b81a8c1e220087053280bb4148e00c5040f83aac1f3e0141094240bb61dfe0a6309328293c002e06a3096b82484236a0a4d08fb829641e4a0015078f81e440eaa05d103ab821dc24f20053052e80154033e00fd01a780dbc0ac613db078884d041c16013f080a81c7c202200a7037384b6c245e0a4b088e81074061e0e6102a484e74084601d7841082192018b0a5903c884b5c24ca0a4f05238207c1ef60eab097083e7a010f12d7049084994149e06a3078882964110212870853804fc24510053853184994149e0017035184b5c1e220015052c83d141d520ea707a3828dc14660f230792828fc124a0f0300298298421d2078503c481dcc14a60f99080280524029e0a4d087381c7c202206eb037381bb40dd21069019e4014e1e0612d7049283ce4002e001509328293c14b20f25078f81e1c0eaa081300438174424f20053050e84c9c018a0a648043c3c7c14b20f2507c1829341e0612d7049284994149e06a3078883aa41d4e0f990974805040e3d0053878f82964002a0f2503c383e0c149a0f03096b824941e72081303aa8005c24ca0a4f02e8849e400a600c504e98021a018b0f03053184994149e0017035184b5c124a0f1f052c800541e4a078707c18293423ee0f3904098206c068212dd087e801541e2210e708be8029c0dce00c48043c021c25bd00a7838f840440dbd0055896b83aa41d4e0055052e84c941f320057017680ba425ba0a60802ac4b5c14b20ea9075383ce4124a0f0303c58204c21d212dd099280ba41f310017896b83c44002a12650527829641d520ea7079283c7c147e00a7052e8067c00aa091d00eb83e64260604df05308419c07ba0017034a81a74149a0a4700d580fa42672034f02718450c0ea210e508768012c1dd2132081eec137c14c212d7075383aa41f321303000a82974033e1341052c83c941e3e0a5309fb83cdc0356077508028478c1e96035f028b80d742672004b089e8439424b607510532821ec067304c30278406ae1d4e0ea907cc8005414b20f25078f83e0c07ba0a4c800bc01541d4e0ea900eb83e64147e00a7026f8298420ce12d7098182474002a0a5d00cf83c44268212650527829641e4a0f1f000b821e40d9e075102ed8012c00ba035f01a78478c14b6110d019c806ac07d204f3037581b9c14ca0a4b00ec80cc4097a08e908c9820d410660ebf0711829241fd2071f07338406209e712d708f18296c221a091d0788813cc0e520a65075f83b44245901ab80538297400aa0ea707548075c1f320a3f026f8298420ce12d7000a8067c26060017052c83c941e3e087903a88176c0096035f01a78478c14b6110d07c181dd41be204ff0110801740d9e091d078884994149e0f230790806ac09d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf25078881764279a0f23076f80f7420120541076883b2c1d8a05e301ae8291c26820f4507a083d0c1e3e05ed03af81f9c25920a5705258111410a60869088e815c40e0a057302bac2924107e1081039b415ce02aa0a4700a482934259a0fb1033d819b20ae3072502afc19440d19054189328293c25ae0f11052c81764279a0a47038f81c842322) (ReplayFast.packedGroup 1 0x1616002e06a3000a8015400a600490051843a41d4e0ea907cc8298402aa014f00a48293414c612d7052e8067c07a20369052c84c0c06be11a301b780c4414ca))))
def a8 : List (Nat × Nat) := [(11,0x1860c10400150070020), (36,0x3f01860c104c82000a8020), (41,0x3f01c20c306082000a8020), (42,0x3f01b80c306081640a8039), (67,0xe806182e016a0b005682a4110028), (81,0x3f01f20c306082000a8020), (83,0x4001f80c105c02d01600ac050027008003c), (98,0x2000f906182e014009903c0150050018), (114,0x2fc10007f03f01e20e806182e016a0b005482000fe076038017807c028), (213,0x4001f00d806182a013008002c0150070020), (235,0x8003e41e20ec06802c00e0069), (252,0x7f83781ae0d206302dc12c056), (346,0x5f82900fe07c83a41b20d0061830417009604702000bc05802a014002e008), (374,0x17c07e02000fa074030813408202d), (392,0x29010007f83e01c00d906183041700b504c02540b00540280100050017), (412,0x17807c02000fe07903a01600ae038), (414,0x9602b00d803c01780b404800c), (416,0xf606182e016e0b205702a012c036), (494,0xfe07e03ec1860ba), (529,0x2fc0fe07883bc18608003f81d80bc03e), (541,0x9702b80fe04f01f00c005e026), (624,0x9703d819c0c305c02dc1640ae04b02100fe03e01b00c005e028), (626,0x4b81be0db06c835c1860b805902b80fe03e01b00c0050017), (627,0x7403241860b805802a4148028), (633,0x2fc0fe06082fc16e08003f81d80dc05e), (659,0x2fc0fe07b03041700b7053025810007f03b01b80bc036), (668,0x7883241860b805802a4148028), (672,0x4b82000f8070037c1b20c306082e016a0a004c02540fe05802a0100050017), (687,0xf605f02f41700b705a825812a036), (696,0x8003d81820be05c02dc16a0b004b0254080036), (697,0x3d01860bf05e02e016e0ad04401e4072019), (698,0x2200fc07683a81c80dc06803281880c305602300d806102780bc040008), (706,0x4001f80d7061830416e095040015006c020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cf03924094e0e42072900a184b52041b005f096b80124123a126505278005c0d460f11000a84d0414b20ea9075383c941e3e086f00898025409d2075703a8829741f32077704538014c033e014f080283eac0e4a11e3076881bac0dda034f07c3829940b3a0183891a83d3a00bf12d700248247424ca0a4f000b81a8c1e220015052c83aa41d4e0f25078f8298410de0113004a81d5c0ea20a5d07cc81e4c0f1a077708728067c26060a5308028478c069e059d01af80dbc00a2003900298017c0dd606e703768292c0146014b073083eac273a0ebf015a8015201470a4b05308044c14ba0a59079283c7c002a086f03ab81e4c25ae019f075483a9c0eee100508f180d3c06ba059d004a83e642606134105238207c00aa04bd029e4017e14b20049000a82984012a0f25078f821bc0ea200530089829740eae0793096b8067c1d520ea703bb8401423c6034f02ce83e64123a126505278005c0d460f11039481c941da201b3002a8052c2451005585308044c14ba12d7075483a9c14b20f25078f8005410de075703bb8401423c6134109328293c1166130d04438299408460f868029c3a9c1d520f99036781b5421d9004989328293c002e06a3096b83c44002a0a59075483a9c1e460f25078f8298c00aa0053052e8067c00920f9909818028c14c2014900aa82934148e13f701888245414ca01d902b18145c06e2035d01b7809540ea21143029c8060c1d7e0ec5076583b440e16020d05248094c0c42061305258017c22090253896b84fdc002a10e909328293c10b604c102b84083602aa0a4700a482934029e1265052781a8c25ae0f1107a2828cc147e12cd094f814a40cdd0183896b8005424ca0a4f000b81a8c00a60a5d075383aa400920f9900518298402aa0149052680c4414c6005500cf8245414ca01d902b183c941e3e0a59012a81d442286053901ba80dbc06ba0371028b81674148e13f700a7843a426060f11079181c9c0dc606e7037680f741496054105248397c098204bd01068017c14aa073708578386425160e35026d8402200bf0e5f0531828f41e4e0a31051a83c8c061e04bb02108385c2102101900c1815341c3e0e1b09b28148c0a4a005f011e837b4046601e301294083614ca0a61052e84b5c147a0f27075483a9c200a07a308f18130c1e9e136b027a810f40886052101ec808341d1602bf01cc84de209830e5f05308067c14c60a3d0793828c4146a113d03958217c042204f5090b807840982030f025d810842032018309f4815320a830a4b00aa8291c02920a4d096b84994149e0f450519828fc259a05eb033783b0c0cf610cf042f818920a730a63078883c8c1e3e06cb036881984149204bb052a8485c1e660737042f813861d861102825dc0c3c247d0255896b8005400a60a63000b8015414ba019f01888245414ca01d901b780d7406be0ea70754801241f3200a3053080554148e01490526843a426061265052781a8c1e220a59079183c7c0bc611a3012a83afc1d8a0ecb076881c540e160ef5027081dd40bda05390524812ec0c4211030309819541496068d03af81504232504bb896b84fdc1d4e0ea907cc84c0c14ba019f09328293c227a085b042f812ec04220213090b8078c1bee04d90726840641cbe057189398292a0a730155052380524149a014f09328293c0d4612d7078883d1414660a3f096684a7c0cda052988818184c0c8a085f08678292a09c30a65053084b5c24ca0a4f075483a9c1e860f47080281e8c25ce04c3029c8223407a3065503464095614b20017075383aa400920f9900518298402920a4d096b84c0c002a005500298298c14ba019f01888245414ca01d901af8468c0bb205e301ae8053c02aa10e909328293c0d460f23079283c7c07a205ed027081b8c0dce0707094580f741496100903f38295c1c42052905248397c21020e35052a8386404a9052989328293c0dce0a4b00aa8291c02920a4d00a784b5c260606a30788848bc259a05730840819b41d8610c909f74138625ae0915052383c4424ca0a4f051b828cc1e460f25039381afc0d960651032f80f741492068d034881d7c0c2610090525841cc1cbe0e43030483af41c461103080c8217c242d03d1800b83a9c1d52004907cc8028c14c201490526829640bb212d7000a8014c14c60055052e8067c0622091505328076406ba059d00aa8291c029e10e9098184994149e06a3078884d041e8a0f41079183c941e420f1f080281e8c23c604c3079b8208c0a7213ed09668197c14960a49039384dac1cbe06ed037484a2c0a520f4f0804848d4088a07f9043581cf4223a083f071183aec203207368188c3a9c1d52004907cc8005c01460a6100aa8291c02920a4d00a78005421d212d709818014c14ba019f002a8298c24ca0a4f035183c4426820a5907a283d041e860f23079283c7c07a2056302ce80d7406d2031103a88450c0ae20a65027083b141d960ed1077d84f341dbe03dd0804816140ebe07e703b084b2414ae0a4b02228214c10d2111d02ca81c140aea05eb80aa8291c02920a4d09668176e1f620599833d819ba0b2b13a70392416161d4e0ea907cc8298402aa0a4700a482934029e001508748297414c61341096b83d141e820f23078f840140f460823029c8219426f6136d0966820fc061e07368270c2994148e10e9096b83c4424ca0a4f075383c8c1e4a071f039084044232206cd0329819840dce06ed094580f7414920a4b08048397c0a7207a303af81f9c0ec204e0829cc14e4148d0571852384b5c1e221265052783c8c1e3e06eb039081c941d8a0ecb076884e640d96066105248189c0c260a4b02a0c42042209031180298298c002a0017002a84994149e06a3075383aa400920f99005182984029e12d7052e8067c07a2036f01b480d7c0b3a0155052380524149a10e9098183c4426820a5907a183d1c1e460f2502ec8468c279a0edf076e80c4414ca03dd0804815041da20585080281e8c25ce04c304118223410ce0571091a81bb41e9d0585893281614149d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58081ccc19ec06230655031340afe09ba053b02c140ad60fd6122c812ac4b5c123a1265052781a8c1e220a59079283c7c14720eff00a381c7c028604cb05264051e14720eff096b83c4424ca0a4f03518247404a60a5907a083aa41d4e06cf03698293420ba0147052383aac0c4e0681082583dea04a70ea907538094c1dfe0f9900a48053c149a) (ReplayFast.packedGroup 1 0x18383d1846a41046059d00c183e1a056b12d7000a82974033e130305258299424ca0f23079280ad4069e059d01af80da400a204e509b1840241176))))
def a9 : List (Nat × Nat) := [(36,0x1f80c306082000a8020), (41,0x3f41aa0c306082f4130095), (42,0xbf04001fa0e8068030c1700b004001e00a803e), (47,0x1860c104001e00a8020), (81,0x10007f03f41860b805802b810007802a00f8050020), (163,0x7e830c1820bd03c8150072018), (193,0x1fc0fd07c03c41c00d906b03401860b0054826010007f03c81c00c205802b814007c020), (262,0x1f20c306082000a8020), (297,0x10007e830c1820be05c02c00f2039), (298,0x7e83701860c103c8150072018), (346,0x1fc0fd070036c1b20d7068030c1700b2057026011c08002c015007c0300140080032014), (351,0x5f81fc0fd04001fc0fa07903a817807c039), (392,0xb805a82cc1600a90530254110028), (460,0x17e0b805b82d41660b00548254110028), (488,0xf605f02e016e0b5052825812a036), (605,0x17c07e02000fa074030813407802d), (624,0x3a01860b8058029011a028), (716,0xbf05e02e016e0b50538290128034), (749,0x5f82f01700b705a82b41520a404a0220068028)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19f000b829441cba0a59079283c7c1f060755096e8293421ca02e900a08012c06be01d88072c4b5c002a091f052e8067c002e0a51072e8243414ca138d041884c9426e2036d00ec4022614c20a63000b82944002a12d7052c83aa41d4e0083004483e64028e0787052e8067c262e0151096b829841d4e0ea9004483e64002e0a51000a8020c14b20a6300a381e1c14ba019f098b8052c148e081f078781ddc200a1303079283c7c0eb60751087281e4c23c6034f01af8014400720141052681674268212650527822cc261a0887053284ddc01c90147896b83a9c1d520f9909818005c14a2001509328293c14b20f25078f83e0c0eaa12dd08788293421ca0ee707718050402aa019f01748443c23c60a5b044280466221a12448044c0054002e0a5100418298414c61341096b84994149e0a5907a083aa41d4e0f25078f84f6c0d56079108da849e426b2075703aa8498421fa0a4d01698478c10ee05d700b88017c148e0f0f040f83aac115e110304408417414ca122f093d84dec061e10f4802fc2944149a0171009f8070403b6036d008a80d5c0102030f015a4005e002a1341096b84994149e0a5907a083aa41d4e0f43079283c7c1e220017071b8017c123a00890530804641f320e59072d82974231a0f3903c28294c028e043d834e81a4c148e072301f48014c1052075100c1c236c10c90147875483a9c002a12d7000b8017c0112011907cc8396c231a0a59052e81dcc200a07850529838dc123a0f39040b8396414c20f1109328293c147e0fab039081b54223606eb037381bb420d2037e808cc0054002e005f0044829841c6e12d709328293c0d3e00ad072e83eac02320e5b00a34046603061265052784b5c1e220017071b8017c123a069f0056839740e420fab036a84a2c0dd206ed09938299401fa1325000a8022414c21341052c83aa41d4e0f23079283c7c0232077902f0840140ea204c3043d8236c119a04f108048168c0ff2057f07968108e246a0868808cc4994149e12d707888005c1c6e005f048e81a7c015a0e5d039083eac0daa128b072381b9c149606cf052681bb4264e0a65036b803f4264a0e57072a8005401120a61052c828c4146a0f25078f81d5c0eaa112f097a8127411c208cd02eb8168c0a0e050902c1804641d4a0e730845809561c7e053502974060e24ca0a4f096b83c44002e0e37002f824740d3e00ad072e81c840dce0a4b07d581b54251606ed09938299427b6001500448298414b20ea9075383ce40f12081b03e984bd4066e10048056c4b5c14b20a5d03c484932011312d7048e838dc1e2212650527829641e4a0f1f0350821bc012a0049038f8014c0ea1005f800b838cc1c6e12d707888005424ca0a4f052c83aa41d4e0f25078f8017c0112092104928245421d20a5d053284adc1cb60a39034f81de40bc200fd080281d4409861143012a81b9c0dda06e905258060c09e204f5089e802b4148e0eab031080d560d02060280c1c29941d520ea708028130c14ba0a6302d18145c1e9e058301aa84d8c0a7e030f03fc8060c056b122f0524409561e8e12d70044824541e860921000a843a414b200170492829741cb60a3903bc8017c14ca0ea90753840140986088d079283c7c0bc2075108a184a8c01fa1265052781a7c27b60e5d095b838dc1e220a37051983c8c0e4e0653033081afc0d9606d1034680f7414920fd102f2817dc20e6100903fc8095409e204f5089e802b422050255879683aa41d4e1005053183c8c1e420f1f02b78144c097611cd052a8485c0e6e08590106c3aec0e790089800b838dc25ae0f11000a84994149e0ea907538020c011206a1034f81a540d260f99008481c8a01130015000b8020c00be0e37096b83c4424ca0a4f052c83aa41d4e0a370519828fc0e421011038f81bac0dce06ed03748292c01120f9909748396c14ba0155087083ce40f0a010908028205c14a61073083480cda01131265052784b5c1e220017071b800540106072103738292c0dd6101101ee81ba40dda071f002f829641d520ea7051b828cc1e460f25078f828fc011210e9095b81e240ef205e1052e840140ea200fd083484a8c22860661036581b4420e60a49080481fe4030604f1027a844f4015a01e389138440a03070f2d05328298c1e460f21078f815bc0b460f4f025d848d4088a0a55039e803161d7607368044c4f6c24ca0a4f096b83c44002e0e37000a8020c0e4206e7052581bac14ca101101ee81bb40e3e005f0531838cc14b20f23079283c7c02aa079108da849e40eae0755097a8293410ee089f02e8847dc251606df0804848bc066e030f09198158c0b3a12db09b383d3a01070a59072c8397400920a39052e81e2421d1005f85318005c1c660e2f0716838dc25ae0f11000a84d0424ca0a4f052c83a9c1e460f25078f829840d420921002481c84250e1011038f81b9c0dda0a6501ee8292c02aa0e5b072a8395c147200c5004184f6c0f2211b5093c84c9401fa075703aa8293410ee05d702e8847dc0112128b036f84024245e005f0187848cc0ac6037301ac80dbc25b6054908908078c00010155896b8296414ba0f3900a4c1e1c1025008389328293c25ae0f11000b838dc14c209210350800540092072103738292c250e101101ee829940dda071f0531838cc1c5e1341052c83c8c1e4a0f1f051c8031427b6079108da849e40eae075509308293405a611e3043b8175c0ba20e55072b847dc251606df0804848bc061e005f09198158c06e6036b01b784b6c0a92011500418448200bf0a650530838cc1c4e0e2f096b84994149e0a59019b81f54110e0a5708538111403e6081d04108015e23a602128024c4b5c14b20e59072e828e40f221260800bc4b5c1e22001509a084994149e0a59075483a9c146e0a33079283c7c002e06a300248247400be020d012981b8c0dd606e703768299414960255002b8052402aa014f05268291c258a0f83043c81b3c14ba0751038f8067c0ba610e5075f83b2c1da2105902b9829241cbe0399015a8060c2009) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x94509078270c1342096b04d2826e41382097704cc84d04135e09c505278259c131a0f2304c08262c1e42097b04bc83d1414660a3f034681a240c8a06470328819541f2a061304af825bc1292110304a58257414960ec309bf8398c02ee095705248433c223a0859041c8269c135a09850497810ec130d02b5896b83a9c1d520f9909818005414ba) (ReplayFast.packedGroup 0 0xb4e06d2036d0448826dc1366099103c6825fc1326))))
def a10 : List (Nat × Nat) := [(11,0x618304100054), (36,0x4001f20dc0618150082021), (43,0x6703200dc06802f01600a004f024811801c008), (47,0x7883701860c005a02000fa07403081780b005001800a4040014), (65,0x4001f80dc0618150082021), (68,0x2000fc06182000f0054), (86,0xfd06182640c0054), (98,0x3701a00cd065031011e04c), (114,0x4041f20c304c82000fa054), (140,0x3d81b00d706181840be056), (163,0x8003e41b00c304c02000fa054), (164,0x8003e41c20dc06a8340140060), (170,0x4001f20dc06182800c0054), (193,0x10007e83d41e20e806802f4160070), (241,0x3a01860b80580290132028), (262,0x3b81a00cf065031811a04e), (298,0x3e80f807b03901a80b403a00f007002400a), (346,0xf9070036018609804001fc0fa054), (361,0x77837c1b40d4065832816108083f81f80f907a03c41d00e006e03641ac0d506903101860c005f02e016a0b0054826012c09504202000fe07d03c01600a804101f00d8050020), (426,0xbf05c02dc14e0a004c8250110018), (529,0x10007883b01a00c305801fc0e006f), (542,0x8003f41f00f107303901b80d506903401900c406183041720b705802801300790380150092040)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19f01228296c0ee605ed0220844f401be0a4707878137414ca01d901b68158c06ce0f7d014684f1a09bb12d7052c8298c002a001705288020c00be0089075383aa41f32014f00a38091414b6044300cf84c0c21d212b709328293c04fe004d02f68012c0ee60441006f8291c1e1e113d03ba8294c1e4a0f1f087281d442286017d09a083c8422a2088903b4844340fde034f01b68158c06ba0367089680a34149211030312848bc1d9e061301878219414961353073183884201e0e3506fb84592048b12d7000a8110c033e0a59004483c941e3e0ea707548017c1f32001705288053c01060a6300a3843a4256e1303013f8012c21ca075108a18013402fa134109328293c23c60039001980914069e044101b68158c0a2e037101b7844f4225a04f1052480adc098e04c30264812fc1e1607a3053284eac1e6e03e907348219c27ee01c304228136e252e04c1837f81a22048b0089000b829441d4e0ea9002f83e64029e001500418296414c60147087484adc25ae1303013f801340062003902218478c1e4a0f1f0025843940ea2114309a084994147a0f27051883d0c146a0f47079c81e140ee60809052980914227a03e901ec80f34148e0f0f04338130414ca04c3091a8455c111a04f107728168c02f213728260c478c033e01db04228210c108e01f305258398c1c420271013e80dcc23be0e348221c29640112001505318005c14a20083002f83a9c1d520f9900a78051c21d212b7096b84c0c14ba078503b98294c200a0443073e839dc245e01db052482994225a04c308ab4110e1d520ea7000a8298c002e0a5100418017c01120f9900a78051c21d20a59052e81dcc200a0785052984b5c1e72017d095b84c0c2682126505278110c14ca04c308ab844b41efa0a49052583c2c236e041d089e80fa410ca0a47041c8184c21b5044380448005c14a20ea707548017c1f32014f000a8020c14b20a6300a3843a4256e12d70981809fc009a0a5d03b9840140066003903c28294c009610e500be8076c03e6041d089e80fa425ae0a5d079c83c94002a0f1f052c81d44002e0a5109a08291c1e1e0867043282114223a0a4b07318110c102e0ecb08818182c0c1a0667052484594097b112d0222c05dc1f590443896b8076c108a0a4b07108211c10861265052781f9411f608f7013881a3404fa065908b2838d2083b12d7075383aa41f321303000a84b042391027f80be829640112001505318005c14a20083002f83a9c1d520f9900a78051c21d212b7096b84c0c03a20221013f80d7c09fe112d0524848bc083a019f0187840ac06ae077308f184012083b12d7000a848bc14b212b7075483a9c14ba078503b98294c200a0e7d020e80fa421a211c900ed82992083b12d7000a848bc14a60e7d07858005c14a2134109328293c148e060b015e8299421a20f7d089e84f1a057b0a53052e83ce403b601f308e4844f410ce110304228210c108e0ecb05258205c1c4202b583f2809c203b70f2307908295c0fc2114c80bec29640112001505318005c14a20083002f83a9c1d520f9900a78051c21d212b7096b84c0c24ca0a4f079283c7c149a12a301c48074c02e2075103b98439421da1005002583b54098604c900e884b9c14ca01c1083b839a41cc606ff04728291a028f0015096b82964028e0787052e8067c262d005f800a8005c14a2008300448298c25ae12650527829641d520ea7079283c7c00be10e9095b81e240ef205e1052e840140ea2019f09518450c238e069901b68158c0a2e0367008a8053402860a47078783aac051a1103089e813d409860a6500be8053c03b5028d853183c8c1e3e060b03068292402ee0e67017682954242e0f33039b820ec05170e190064405f6148e0a51037f81bec14960e6300e2805dc02fa0a4903058176a03b70089075483a9c14b20015002f843a40ef21005095b8005c14a20083053181e2414ba12d700cf8471c0a2e0f25078f817840ea21143089e813d4097e04c9008a80534148e0eab07878050c06ea036f01b484994149e12a3034c803f40f1e13db051e83c9c14620a35051b828cc03b602b5030d83e540c26066f0525819140cfa0e63030183be41de6139907708388403e611c908658391c1c0a0ded014680104051602bd001e8393c01ce040d842380b4e12060f3f047e40ad60d1e065703134076e01120ea9075382964002a005f087481de4200a12b7000b8294401060a6303c48297425ae019f08e38145c1e4a0f1f02f081d442286113d027a812fc099204c7008a80534148e0eab07878158c06da1265052784a8c0d320f2300be819840ca6062703468184c0bca0a4b073180714032601db052480bb414aa1217079981cdc1076085707598152c120608c103704076e14c60a3d0793828dc1466122f036c81b14061e0ee102a48150c1c8e08bf020e8103424410115852c8298c1d520ea7000a843a40ef2100503c480224256e0a5d096b8067c238e036d09328293c1e4a0f1f02f081d442546069909ed8005c14a213110896844f407d20a49052383c2c0c160eab08814017e002a001705288020c01120a63096b84994149e0a59075483a9c1e4a0f1f051f81aac0f2211b5093c84d640eae0755093082934279e11e3043b8227c0bae019f00a1805c400be01c105238076c1e1e0eab008a841842205008985318005c14a20015096b84994149e0a59075483a9c1e4a0f1f0530802241062138d048f8243414ba0a65072e8067c01ca0f99098180ad40f26077703ad82244262e01d9080281d440282014b01b680d7c21ca0a4d0523801441e1e003901698110c088a067b0309842cc1496060b09bf8127602ee0a488222c1a2c0caa06248221c2944149e017d032884dfc255e068a8169c49941e4a0015078f8296414c20a63096b80224123e090d053280394056a075b03a8820c4002e0a51075483a9c0eee100507cc84c0c14ba0e5d087281e4c033e01d901af801440072131700a584e3402820a4d052383c3c26ee097104a1824f423c6099b04a78258c05a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x773080281e1414a612d7079c805f4256e130309a084994149e0f25078f8076c1cee041d089e80fa4148e0f0f034b8219c149a12a30422805c40ea20a4b08728398c03b3119b0025405f614b20089000a8298c002e0a5100418017c1d4e0ea907cc8053c028e10e9095b84b5c26061265052783c941e3e017d013f8012c009a10e503a88450c0886) (ReplayFast.packedGroup 0 0x245802f802241f32014f00a3843a414b2))))
def a11 : List (Nat × Nat) := [(47,0x2000fc0618264100054), (68,0xfc06182000f0054), (138,0x7e03e01860990400150070020), (163,0x10007c830c13008003e8150070020), (190,0x2000fc06182e0100054), (236,0x60026010005802080f00700300100064028008), (237,0xff078838418604e), (290,0x2000ff07e03841b80c3060021810808003e8150082020), (325,0x9602b011a06c01e00c005a024), (326,0x17c09603f01e20dc06182d41520a504001d00c2041), (346,0x29c0ff070837c19c06e028013c08c00e), (350,0x53829010007f83e01e20dc064030c1700b005201c00c005802b8140050008), (361,0x4001fe0f6077036c17c07e), (518,0x8003fc1ec0f106d82f80fc06f), (526,0xf8064030c13008003401600ae054028013c070020), (546,0x14105601f40d804101800b404800c), (590,0xc305601f408203d), (606,0x6002b010007d0360104070030016809004000c), (608,0x7f83d81700b7053025807e036), (621,0x1fe0f606182e016e0ae054025807e036)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d079c84d0403b6041d089e80fa4148e0f0f07c68465421050179852a820cc242d0151852c84b5c00920a6109e78028c0f0a005f048d83ce4002e0a51075383aa400aa0f9900a7839642606001509a08054414ca04c308ab84d541efa0a49052583c2c106a11b70432844f408390151852c84b5c00920a6109e78028c0f0a0a53079c8005c14a20ea70754801541f32014f072c84c0c00be134100ed81074227a03e9052383c3c1f1a1083041a820cc108a0a4907f48292c022b0e67070b84d5401fb0e210056c073c1c6900a3896b8017c12360f39002482984002e0a51075383aa400aa0f9900a7839642606001509a0829641e4a0f1f07c181d54225e01ab0526843941e1e004b00e8813fc26aa04eb0524844f41f79005580248298400be001705288005425ae12650527829641e4a0f2109ed802b41cba019f0173803f400aa034f028b80454149a014300518296c0ef205e70897814b2022b005f000a829641e4a0f1f0265403960ba607508051c017c015a00fd09ed8012414c202e7096b80054033e001705288397400aa034f01b98145c06da134109328293c14b20f25078f8028c0bc2131103a8844f407d20879043d84f4c148e0a4d027883c3c1d561355026183e9414920a650309820d422b21395052584ee41f1900a3802f802b401fa13db00248298405ce12d7000a8067c002e0a51072e80154069e0373028b80db4268212650527829641e4a0f1f07c1844bc149a04eb027884d54227a12f50524829941e1611e108ac4015600be00ad007e84f6c00920a61017384b5c002a019f000b829441cba134109328293c14b20a37051983c941e3e0f39048d81e241e020f8303aa844bc10360a4d02e88050c00aa0a5b093581f4c0fba0a65077084bd409e2050b02d18145c26aa0357052483c2c245e0835036480c3c10d208eb091a822f40b0d0055800b8294400920a61078f82964002a0f2503c483e0c149a0143096b8017c12360f3907808206c225e00ad007e84f6c05ce019f072e84d0424ca0a4f051e83c9c1d4e0a31051a801541c1a0e2507048382c1bfe0e050523837b40d4a13ad00f483dec046e0fd100518299425ea04f102858144c1efa11cd08dd4028e148e0f0f079c83d041d520ea700ed81f8403e600a3089e83e3422060835082e4028e14c202e70793828c41e4604eb0286814440a2e0217013a809c406ae0e89011f802261d3a0234802ac005c14a20049053083c7c14b20015079281e241f060a4d00a184b5c00be091b079c83c041036112f0056803f427b602e700cf839742682126505278015414ca12f502788142c0a1a0511028b84d541efa035705248292c1e16083508db8219410d201f3039d844f4249e0218802ac29641e4a0015078f81e240eaa05d107c18293425ae005f048d83ce41e02081b0024844bc015a13db05308005c26820f41075483a9c146e0a3309318076c0fc60ee1045c80154227a03e9052383c3c1d560f8d041a8417427a61102802ac294414c20143048d80b9c033e0e5d02758142c0a1a135508e482924145a083507fa4012600be001705288005425ae12650527829641d520ea7079283c7c10de0113048c802540eae0751052e801241f3204df03c981ddc21ca019f098180544029e014100a584014149a0a4708f183c3c103e034f09868167406be0a650028800e426ee00a3002a8184c1d9e0f9e802fc005c14a2001509a084b5c24ca0a4f052c83aa41d4e0f25079083c7c0112005f007283e6426060e5900a78045421d212b700e9829741256038900cf8215402f20a5b02be82224048a113d006f8291c1e1e116b00258013421ca05ed03a881da4221a07e9047880d3c06da115f034b8293c146e0a330346819140ca6065707708440c1c820eb107658181a048b12d7000a8074c14ba019f052c8022400be0115087484adc002e0a51075383aa401ca0f9900a78396426060a63099c84b04205604dd0917807861cce0a4880bcc017c25ae0015004480454002e01d304958215414ba019f052c843a4256e0a51075383aa401ca0f9900a78396426060a6309a083c941e3e11c701b68158c06be051701b884ce4225a004b0026844f4149210e5001983c2c245e075108ad80c3c228604f1015b81e8c1e6e0f8d088e84d4c0a86116500bc845b203a70a5900448005400be0115087484adc002e0a51075383aa401ca0f9900a78396425ae1303053184994149e091303c281dcc14ca0a5308028130c22ae01d3089683df414920a4b0785848bc236e0e7d020e844f407d20a47034b805f60c16118e808ac29641e4a0f1f044c8228c0ead00e5802f8022414c6001705288005425ae1265052782964147a0f27075483a9c14620a35079283c7c27b600e5087484adc0f12077903c78178414ba092b080281d441cba019f007e82154238e12a308a1804540ac6051701b980d9c06de0477034c80534148e0f0f075580a3422060627089e8218c10be0613027a8485c149604c7025f80bb4028e01f308e483884219602170702807841bda03790745810fc0462027680a3c2924146e0a33079183c8414ae11a7039e81fdc0fda0ebb031a842c4010706d907704017e01120a63000b82944002a12d709328293c14b20ea907538020c00be0f9909818053c028e10e9095b805f4048a0a5d01c48067c0d2e0a4707348110c14b600df099c84b0409bb131f09914110e002e0a5100be84994149e00150041802241d4e0ea9002f83e64029e0a6300a380914071206970523839a425ae0a5d00cf8296421d212b7098184d04238e036d01af80dc4267212b30896807040096004d089e8037c07d20a4900bc84394006607a30832848bc22ca1145079b82194061e0df30220c447404ff083901254091602fa0a5900448005414c6001705288020c00be0ea7075483e64029e0147087484adc25ae130309328293c0f0a0773052984014048a0a6502618455c03a6112d07be81a5c14920a4b0523848bc236e03e9073e81072048b0ea907538005414c6001705288020c0489) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa303c281dcc14a60e7d00a88293410f2075108728012c03a2058f0163813fc03560a65026183df421a20a4b089e80fa4236e0f0708758291c03e6033b02bf81a5c0572003909bb406ae00920a61000b829441d4e0ea9002a83e64029e0e59096b84f3c26060a590792800541e3e005f00bc8028c0f0a0a53073e80544149a087903a8843940096) (ReplayFast.packedGroup 0 0x54614b20f25078f83ce41236))))
def a12 : List (Nat × Nat) := [(36,0x7c830c100054), (42,0x618264100054), (47,0x7e030c100054), (65,0x6d02f41740b5056827812408a), (68,0xa503280de05a026012c08400a), (81,0x1c20d806182000b0054), (86,0x5040a00300100038018008), (114,0x7a03701aa0d206202d4132054), (126,0xa0814009e0300178080018008), (138,0x6002000a004f026810407003501780b4040008), (163,0x2e00ff07703b01a00c305a82c014807d030814009c02c), (168,0x1fa0f807883841b80c306002dc13008003c81c00b005702a013408203801b0080032008), (188,0xfd078837018604c), (190,0xe805c02dc16a0b005782b4152028), (240,0x6182b0082031), (319,0x2980f107682b40d805c028013408800c), (544,0x5301e20ed06182b40fa05c028013408800c), (622,0x5802900f807003641860c004c02000d00540280104070030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1f040e8207c10420a4708e4839a4045e022101138467c0096004d037f8439400720753044e84f540d110055852c81e9c0f6607b7000a8298402260a6300c3816e40f0e12a709328293c110212d7049183a9c1d52001707cc84c0c1e2201bd078181a840dd61017086b822bc0e520a4d09118207c10421343036f4005e002a12d709328293c002e0a5d002f816b40b7e005505324017e002e0a5d000a84b5c24ca0a4f052c83aa41d4e0a3f053081aac1246005f0532816c40b4e0a5107ff83c441dfe009507d581b54277e0720802fc005425ae0a610491829640f221265052781aac002e0a5d0440822c410de0a6302dc80152002f0015096b84994149e0a59049381e24002e125f052883c440d3e1327099e829940b5a1260800bc3c0414b20789096b84994149e0a610355846d4149a00490532849fc002e081f0523804fc00a9004980898298c002a12d70493829640b5205a7092e80552002f0a6108da8293424ca0a4f052c81e2424f206ab07808005425ae092709ed8220424fe01db045882074103e0821073b821dc148e0e0b000b84724044e1251052483c2c00920055899382942009312d700ed839dc2392056109328293c11020113053180054124e0f39052c828dc146605b902d48061c02aa081509c581edc0f4e134503f184d3c1dc21243037b8151411820902800bc4f6c25ae081f05238382c236a1347052c821dc10421265052782204149a0113053181e2424f206ab000a84a9c1e020927079c828dc1466034b016a80554102a107509c581edc0f4e125d03a481f8c1dc2135902d48061c1f020ebd076183b34002e0a49090f8006e01ba1250800bc4994149e06f7096b8005c252e068f078d83c4c1e320903042b818ea002f1265052781bdc14c612d7052c821140c52124304818190c118213bb02ad81512002b12d7052c83aa41d4e0f25078f80054002e0a51002f8012414c2005507cc84c0c1cb2014f005182974033e02eb00e98006c10f2075108728012c06be0f4b0085829941efa01e88085c028c14ba0151052d8012414c20ea70754801541f3212d7000a8067c002e0a5100a78396405d61303052c83c941e3e005f000d821e40ea210e5002580d7c1e96110d02ec84994149e0a37051983c8c120e057d089982224229e0ee1037b8041e11720900800dc074c02a20a5b052c806ac0eea0a5304bf83a9c1d52005507cc8012414c200a3052e80bac132612d7000a8067c1342098f000b82944029e0969072c84c0c128a09bb002f825dc1332134104d78271424ca0a4f04b3826341e46098107928262c1e42097b078f825e412ca0a4d00b98270c14ca01cf04d2808d401be094f052383c3c26aa0f7d04ab8292412b60a4b041a808c4236e061304d480cc4129a099b01a780d7c0a2e037300258013421ca001b02f6824fc0ea20943043d82354118e08d704d8813c412de09bd04df8222c0af609b703b48041c0216095f04a3809141f0e12350424826ac1312027300d1818f412e20955049a409ce24ca0a4f07a3828dc147e07fb034383b7c0c95024585268012414c20017052883a9c1d52005507cc8053c1cb200a3052e80bac25ae1303000a8067c02e60a6500e983df4149611b7019880d3c06be004b000d8054414b60a5900d581dd414a601cf01b98017c009a0235006f8291c1e1e0517079283c7c21ca0751043d813c40af6010b04a38041c12be126505278222c136e13550524808c411ae09bf0463826f411aa096f04d8817b41286093f04cd8184c129a083504d48256c12ae094f04d28270c12ca097f04c982684131e096904a2826ec12ee099909a0826bc138a096704c683c8c1302098b0790825ec12f20ec9079983cb410ba063704c282624135a062b04a9824c203a70ea70754801541f32004905308028c14ba02eb096b80054033e0151052d8005c14a2014f072c84c0c24ca0a4f08ab8222c03a50231802f84b5c106a0f0b00a88296c14b201ab03ba8294c00920a6100b982994046a03cd01ec8073c1d4e0ea9002a83e6401460a5d017580054033e0179000b82944029e0e59098184d0424ca0a3d0793828c4146a0865043683cb4246a0a57019880d3c0b3a035f01b98012c009a111f000d813641bda0e4d072780de404e6057f011883dfa046b01ab075383aa400aa0f9900248298401460a5d017584b5c002a019f000b82944029e0e59098184ce4258204dd07a58398c03d3033108dd4073e1d4e0ea9002a83e6400920a6100518297405d612d7000a8067c02a20a5b000b82944029e0e59079183c84227a133900e783d2c10b6110d0906405ce25ae0015005182974033e0151052d8012414c20017052883a9c1d52005507cc8053c1cb21303002f84d0424ca0a4f048382224039e113d00e984d541492139500b98070203a70ea7075483e6414ba02eb052d83c941e4201d101b6801341e9605ed088681da202e71341096b8296400920151052d8017c120e01cf006f8291c1e1e113d041a83e341d920ed10791844cc24ca0a4f02be806ac00aa0017052880054146e0a3300b8805cc02de12b9047581d1c1172060707704073e03560ea70754801541f32004905308028c14ba02eb096b80054033e005f00bc8005c14a2014f072c84c0c14b213390960813741e96102b07338138c14921143041a84ae203570ea70754801541f32004905308028c14ba02eb096b80054033e0151052d8005c14a2014f072c84c0c24ca0a4f052c83c941e3e07550897843940096035f027f83d2c09e2110d04458491201470151052d83a9c1d52005507cc8012414c20015096b829640ee6118d01758028a02a3004905308005c14a20ea70754801541f32014f072c84b5c2606005f000a84d0414b20f25078f84f3c02a20a5d00cf8478c069e036d01af8145c2672004b0026844f421ca075503a8821e410f60a4d027884d54098602b70524829940f460f0b041a84ff202a312d7002482984279e0015002f805e4002e0a51075383aa400aa0f9900a78396426061341093280544149d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x901078a823041e3a0545031c8154c1c2e1024804ac4b5c03b60845052583884108e0843079c83a9c1d52001707cc84c0c24ca0a4f051b828cc102a106b09a281f8c11f612e7013883b840d0e027d078983c64204a0e19070b818e200bf12d7052c81e1c25ba01db073b83a9c1d52001707cc847b42712011305318396424ca0a4f044084c0c1e4a) (ReplayFast.packedGroup 0 0xa3840283b840dee))))
def a13 : List (Nat × Nat) := [(10,0x30c100054), (11,0x30c132054), (13,0x9682a00d003801a80b4052008), (36,0x7c83841b00c305c02800fe054), (42,0xff07083741860c103c0150082038), (47,0xff07c83a41c20c30600150082038), (74,0x2000ff07b03bc1c20da06c030c1600ad053029014009c030015c0a80500268118052020), (81,0x2000ff07e03d81c20dd06d02dc1600ad052028413c09c049023011407e03e81d00d805c028013c09a03c01780a4040008), (131,0x8003fc1fa0f606f02f817607e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6502d6816bc0b4a05ab052883ffc1e220f0303da843740f0a0a53021e80124002a005f0532816b414b20ea7051f83aa40b4a0fff03da84b5c1e72092702d7829441e0608170788816ac002e0f9909328293c1e8a0f43079283c7c230e072107d481d440dce06e9046d845dc10d207d509b44017e002a12d704938015400920ea707548005c1f32130309328293c14b201db002f829441e2206eb078181c8c20620671035181a74149a12f1052381d64256e078503b98042414a610050369839dc07d20a4908e48035e044e1250802fc4b5c03b60015049383ce400aa0049075383aa4002e0f99098184994149e0a5907a0828fc0b7a05bf02da839641ffe07b500bc8017c1cea12b703c281dcc14a6100500f98055c01ae01a300a2844f407d20f8707c68291c108a08430423820d40d2e061705258292420ba06230731838841c2e0ecb071a8205c04fa02b480d1c4b5c03b60ea707548005c1f320e59051f80054009205b507ff829640f6a01790493816fc00be12b703c281dcc200a0157006b8294c1cea05bd079c8015426061265052783d041e860f03034e8205c148e07e501f4820a4269e108480abc294c1cea0049096b83a9c1d52001707cc84c0c1c720f07078783c2c14960a4705248388407d20e1708e480546043e0e34806bc035c1d520ea7052c8005425ae09270024816fc147e05b507ff81ed400be0773080281e1414a612b700ed805e41cea001707cc8396402ae05bd079c8015426060f41079283c7c028a113d01f483e1c1f1a0845041a8292c14920e6307108385c1c6a005d013e8087c009602bd0872812c420b90145875483a9c14b20015096b8249c009205bf051f816d41ffe07b5002f81dcc200a0785095b8076c02f20e75000b83e641cb20157002a84c0c1e4a0f1f08e4808840a1a028300258013421ca0751043d813bc028a084504218211c27ad0145875483a9c14b20015096b8249c009205bf051f816d41ffe07b5002f81dcc200a005500ab81e14002e0f9909818076c256e0179073a847240a1a0f25078f839640442004b087281d4410f604ef0264821e4149a022f02d7816f41e7212650527841e410d20a4904648399c02da09030089c1bfc038d00d7800a801240b7e12d7079c8249c14b20ea7051f83aa40b6a0fff03da842b424ca0a4f078881bac1e06072907ea845da00ab0049075383aa4002e0f99000a84b5c24ca0a4f052c828fc12460055052e816b40b7e05b30532829441ffe0f11035081bac10de12d2802ac005425ae0923002484994149e0a59008981e1c14c605b302da8169400be0a51053281edc0f4e0f11035084362009312d7075383aa4002e0f9909818005424ca0a4f052c828dc14660f25078f828fc14c20923002a8299401ae0a51078881a8400920a5d072d846b4067e05a707ff821bc2702075700bc81d440f26078d03bb8014c14a61005039281c7c11da08e9037383afc1da20efb041a8292c1fa60a4908c984d8c03e610810710809f406ba021f013b80d4c047e02148024c4994149e0a61006b829440d4200550532829640f0e0f0300244035e00aa0a650530800541d520ea7051f816c40b520a5d008983ffa00ab0015096b8298412460ea707548005c1f321265052782964147e0055052883c440d4206eb03928035c1ffe086f09684035e25ae0a61052c84994149e001504918015414a206a100b98207c148e0821040e83c44250e0f03052e846b41c6e1337075383aa4002e0f99018d8054401ae0145052d84354149901738440822bc0eb6130c80a8c296414ba11ad09328293c11020ea707548005c1f3212d7040e8208414a602e9006b8296c0eee0a5b052e84b5c1d4e0ea9000b83e642606126505278495c248a05ed08868403201af0ea707548005c1f320a5d052980ba425ae130308f184724012b036f01a94015614c21265052782204002a12d7049183a9c1d52001707cc82964147e0055052e816e41ffe086f004a81ab40296122904594025600aa0a5d096b83aa41d4e0a61052c84994149e0881051f800540b720fff0437802540eee100508f181e340f2611ad000b83e641cb20923098183c941e3e015100bc81d4421ca004b002e8035c0442035f01a9805cc261a06a7034d8291c149a10ed073483ba411d20835041b82924030f016d0940405ce14a60ea707548005c1f320e59096b84c0c1e460f210410847242722136f01088295c04860843071a805561c46073c80a8c3aa41d4e0a61052c84994149e0881051f8005400aa0a5d02dc83ffc10de009503bb840140f1a0a5303c9816c40b8611ad000b83e641cb212d7049184c0c271607af03e281f0427460fe901b680d7c06ba036701b78013400720151035081a9c0d3608a50523829341cd20155078383c2c14960a4900b68385c010210190070c071c019b00e10066405561d4e0ea9052c81f041fd207c503d784e2c14ba12d7000b83e642606126505278496c24b20673094b8211410da08cf0481405461d520ea705308296424ca0a4f0440828fc002a0055052e816e41ffe086f004a81ddc200a078d03c9846b425ae0923000b83e6426060a37051983c8c1e4208b3040f8208423920a5708db8210c252e1153034481fdc1f150095800a84b5c14c20923075383aa4002e0f9909328293c1162069b08ec4015614c21265052782204002a12d7049183a9c1d52001707cc82964022607870531816e400be005503568052c245208ae802fc4b5c1e720ea707548005c1f320813077e843c200ab001505308044c14c6018702d4816e414b2078708f684b5c25ba01db00f9839dc254e0ea707548005c1f320e5909328293c11020923098181ecc1fd20055002f822bc116a06a7034d821dc148e0a4d09a3839a4012a0f0707858292c14920e21070b8042e084200dd80408028e1c6a00d5006440256148e0ea70754829640f660fe903d381edc27160a63096b8076c1e72001707cc84c0c24ca0a4f07a283d04146e0a33043382194108a111d052584a5c107e0095076283bdc0145) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa5d02d6829940b7e0a51037584b5c1e220ea7051f83aa40b660fff02e0816ec002e0f9901758015414b20f23079281c840e4a0ed1077a81b3c22ee12f108ed81ebc116e1133046d840240f4612e707db821a410460845047b80426252e0688802fc015400920017000a84b5c24ca0a4f052c83d041d520ea707a183c941e3e0a3f079c8249c00be) (ReplayFast.packedGroup 0 0x3470a3303b281b4c02af105903914051624ca0a4f00248005400be))))
def a14 : List (Nat × Nat) := [(36,0x30c0f0054), (42,0x3e4186054), (47,0x384186054), (74,0xa483800c205e02e01600a0020), (81,0x2b00d805001e00c005a0240100038018008), (102,0x2580ac01f80f006002f016809001e00c), (107,0xa482a00d003801a80b4052008), (110,0x5601b00a003c01a80c005a0290100038018008), (112,0x28012c06002b008203c01c00c005e02d012008001e00c), (132,0xf606182f81700b705702a012c036), (133,0xac03e814009a03c01a80c005a0290100038018008), (137,0x2800ff06002fc16e04101e00e0060020), (162,0x30c170054), (168,0x5240a00300100038018008), (170,0x3b81a00cf065031809c00f), (171,0x2000da06082f81780ba0580248114040), (185,0x10007f83e41e20e806a82e016e078), (195,0x12c05601b009a04101a80c005a029), (209,0x2000ff07e83d01e20da061830417c0b005682480f8040)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5d05308068c04e3079508eb4068e14c206b7000b8005414c60319052e83c0c1d520ea705298021405c2077d08028068c0dd6027103944068e002a0a61035b802140e8a0a5d05318297c0b6e0a4f00d1804e40461027180c481c2414be0a5307428298414c605b707358005424ea12b502b5811bc095e021f88e4847040a850085852f8294c1d0a0017052e83c0c14c20a6302db839ac002a08af08f68015424fe087f016681ca4149e06ef08ee8292c239204350029c11bc08a50017852e8298414be0f4107a183c841e3e0245000b8383400a60a4704158382c0f2a11be8029c297c14c20245000b838c41c1a0e2b052e83c0c002a0a3d079383aa41d4e0a31051a828dc0d6e08250529838241c160dff0702828e41bda079b0045847b40bfa05ff016681d341dd60fd1002981ca40dd606f103778293c043e05ee8029c005414c60319052f816dc1cd60a3d00c48014c149204170228815ac08ce05430064812b409560085032f82932048b03e704138294a002f0015053180c6414ba0f0305308297c0b6e0e6b07a083aa41d4e0f43000b820ac0f2a0f35094e847b4102a0f3b03f181f8414ae0e7b0228815ac08c2046500cd8090c0e5206b9035981aec1f320a4d072c80b4420a50243852381bac0dde023585278292c027210f880cdc298c002a0a3705198062403350017800a8298c06320a5d07818298414be05b7073583aa41d4e0a37051981adc104a0a5307428005c0dd612750394815ac08de0189002a80b840efa07ff04058084c219a100500f98295414ae119303d4844641d72019b88398150c01e304ad05264005e14be0a6104128294c1d0a06b705318005c14ba0f0302db839ac002a0ea907538293c0346061d009c808c423da00550166827a40e52019b03778292c0126023507cc800d401e2023f872c8013201e30a4b052f803c408c2116f0963408d61d4e09cf0929817fa04630a5f073583aa41d4e079b006f8074e1cb20f9880d1c293c14c206b7052e83c0c1d4e01d300d1839641472079b0755847b400aa05fd02ff81ca41dd60fa3037784904043f1171043f8271c0c4e08b100f4c19941fd501d38527829840d6e0a5d078183a9c02760137051c829340f360eab002a817f40bfe072907d181bbc24821171043f8073e0c4e066504584068e149e06b7052e83c0c14c60a5f02db839ac1e8200df08f6801540e52019b0377845c4028a01c900b8805dc149a0a4907d88182c1d9e0ec3040a818d41e760419091181eec21350145800a8294c059a0a5f0742808bc08da005e806fc297c14a60e85000a83aa41d4e02e103cd81df41f321005001a80206009a022102308017e239212c6802ac062414be0a530742829741e060a6302db839ac002a11ed01668014c149204170228811bc23de11c908c48205200a70eed0529829741e060a63052f800540d960a4d02568425c14aa0f3103d48488c10290017852e83c0c14be05b70735800541e820ea9075383d0c146e0a3303a6848940f0e07b703d981e9c141a11ed07f483a0408a204610232811bc002e0a47041583cd413fa081508fe81f8c1f320ee1072c80b440296004b002684c1c003e003504ed82934149e06b30839801260c8a066e800bc1e1c002a117b08eb80b3421990015875483a9c147e1265052784b5c002a001707cc84c0c0092005f052e8396c0b7605ad02e0816fc0b660a65052883ffc1e2206eb00a281a540d3a0a4d05238037c02f20055002980fa414a60f3707db8496c205e13cb041b8035414920ecb0732802041c2e019d8391802ce0dae00c88029c015424ca0a4f000a8012400be0a5d02df82944028a069d052381a54149a06a302d6829940dd612d7078883a9c147e0ea902d983ffc0b8205bb000b83e641cb61303002981c8c039e0ed10928802cc24b50053802a84b5c1d4e0a3f075480124002a005f052e816cc1ffe00df00bc84994149e05bf0528805140d3a0a47034a829340d460f1102d6829940b8205bb000b83e641cb61303052c83c941e3e0053036981d44149208db0732849441f6e086d005983cb4108a019c802ac4b5c1d4e0a3f075480124002a005f052e816cc1ffe00df00bc84994149e05bf0528805140d3a0a47034a829340d4605ad053281bac1e2205c1000b83e641cb602eb002a84c0c14b20f4107a183c941e3e113d04148068c0e460efb077a84e6421da129b03a881dd410f6100500e7849440a0a00b302778420409920a4b0422845d4116e090280e7c4994149e0049000a8017c14ba05ad0532816fc14a206eb02e084b5c1e2207230762805140d2a069d09a383a9c147e0ea902d983ffc149201bd841a818d2034712d709328293c002a0049002f829740b7e0a5100a281a741e860f41002a844f410520f370753828fc1d5205b307ff8037c02f20a47034a829340d460f1102d6829940b8205bb000b83e641cb61303052c83c941e3e0053036981d44149208db07328494410d200b304228210c033b101900ce8292a01bf12650527800540092005f052e816fc14a20145034e8291c0d2a0a4d0351816b414ca06eb096b83c441d4e0a3f0754816cc1ffe05c102dd8005c1f320e5b09818068c149200df039183b2c1da201bd092d84f2c016601c781f484942037b001500248017c14ba05c1006f83a9c147e0ea902d983ffc14b2075d02d682994146607af02df82944146e1265052781bac25ae0f11039184164117208ef09cc8068c149207c107f4839fc27160145034e8291c0d2a0a4d03518005c1f320e5b0175801542606113d042b8494411fe036500d5c0cd406a500df80d18292400be0a5d075383aa4147e0049000a816cc1ffe0a5903e083fa41cfe001709328293c0b7e0a5100a281a5400aa12a503d784e2c0d3a0a47052681a8c25ae0f1102d6829941f320e5b017584c0c11c6117702be8478c06a603650928844f401be1057079b81e8a03470ea7051f83aa400920015002f829740b660fff052c81ebc0eba12650527816b414ca05bf052881bac25ae0f1102e0828dc0345) (ReplayFast.packedGroup 2 0x17052e83c0c14c20a63052f816dc1cd6001507a083aa41d4e0f47052983a14010202e103a281e6c0efa0f9908028396402960231052781bac110206a1095a81ca4095e087d036584ea414920039020b843bc00990081852f8294c1d0a0a5d05308298c0b6e0e6b000a83aa41d4e11ed004280b340d4206b9035d8293c1f320035072c802020347))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf1f00d18291c01020795079a84a742736072f08f6820541f320e85016683cec0fc60e5900a5811440ad6046102328066c009a0243001a81ca40d420a4e8040c068c148e) (ReplayFast.packedGroup 0 0x2061e42))))
def a15 : List (Nat × Nat) := [(10,0x186054), (11,0x8003fc1f80f007483741860c105801e00c0041), (36,0x5e02ec1700b705a8290128034), (41,0xa483c010007103701a00a0030), (42,0x10007f83f01f20f006e83601900c306082f41700b00340180082008), (47,0x1700a403c01c20c806182000d005802b8140060008), (64,0x10007f83f01f20f007403841ba0c306082c014008604202000fa07803881a00c005c02a8104060008), (89,0x2580fd06082f415806c01800b404800c), (111,0xf907803841b20c806182000d003801b80c0040008), (120,0xc305a01f40ea055), (162,0x2820f00708320186080034015c060008), (205,0x5f01f80da061830417a09e04001b00b8041), (206,0x25810007e830417c0b005602800d804001800b404800c), (213,0x160070037c0c205c02c014009e020), (222,0x7e83c41780b0056829011802c), (227,0x12805401e409203801a80b4052008), (231,0x10007c83d81b00b805a82c01520a604a82200f0028), (233,0x980430210082021), (244,0x3d41a80a504e0254108014), (271,0xbe05201f80c806182000fa07403881a00b805802b8140078008), (280,0x7c83c01c20d9064030c10006802080e006e008), (282,0x12806182d815c0a80340104052008), (287,0x8c02600b004101c006402c008), (289,0x12807f830c1820bf05401a0082008), (290,0xf9074830c0e2069), (312,0xf907083241860a9)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1293048183a2c1e7a035382958231206770e0d052f83a1c002a030b072e816dc1cd60ea7008c811dc08a20453088c84a7404fa0a57052983b44086a0e0907058292c14720a47037781ad405c2072902fe829341dda031b83a6809ce004e0fea8052c065414be001707438298c002a030b072e829840b6e031b016e80d3408ee0273012280cec014a033f876583b44279500a5852f8005c1d0e0a63000a80c2c0b6e0e5d00ca80c6c05ba034d023b809cc1cd6033b052984a7408aa0e93075483a9c14c2077f080281e7c1f32024501af80294148e03d700a584aac2156004d05268293c007206b3044084ea4256900a5852f8005c032a031b053180cec14a6129d02db83a1c002a030b072e80b74069a0477073581154067e0ea90753829840efe100503cf83e6404e6024501af81adc06960729005281bac21560a4e819dc297c14c2001707438298c002a030b02db83974032a031b016e80d3408ee0273012280dd406d6036d03a2839ac07ca0a47035b80d4408aa034b077d81c340f9a0f3b079e8469c2402033a81a8c2984148e06b7000a80b741cba0a6302db839ac1e820ea9075383d1c147e1119013e80b8414ae0ecf05268440c095a01710830821f4256a08b3052781dc411060137080284734202601c881a5c291c14be0e87053180054061605b7072e80b74069a0477073583c8c1e420455019f81ca40dd606ef05278292c22e20435021c8188414ae0ecf075e81cf2067f0e87053180054061605b7072e80b74069a047702b181d140e12018907768151c0f9a0577079d83cf4234e033b821b823fa06370195052f8005c1d0e0a63000a80c2c1cba0a6102db83d041d520ea707a3804640ac6035f023b809cc048a11cb08938291c05ae06b70938822bc0e9604af0440821fc10fa0a4f080280b840a8602c700db83bfc21560f988170c1064082e027d052483b2405ab06cb095e40b1e1d520ea708028298c002a030b072e8297c0b6e0e6b02a1806240e5206ef08ee840d414950273852f8005c1d0e0a6302db839ac04e602b38950811420233001506f880d4405960a5b043f8046204e70195052f8005c1d0e0a63000a80c2c1cba0a6102db839ac147a0f450793828c4146a0f47016b80d3406de047702288114c213a126d088c84a74082e0411013e8295c23860211052483b042196042f021a810dc14b601e50525821fc1bda06ef048180de4252611350462814ac1d150195852f8005c1d0e0a63000a80c2c1cba0a6102db839ac1e820ea9075383d0c146e0a0b078182034100e080f08f6809f405960a0f00ca8383403460273050083824142e082b051c811440d6e05fd02b5811dc0bfe0eeb04e480d5c1fa205dd01958295c23260eb902f781bac1102072904fb8413a032b001705308203423da0a0f000a80b2c14be0a630407809f41e060e870185839740b6e0e6b01598285c23960a47035b822bc24fe0a4f00ca81ca40dde11dd052580cac086a126880cac3d1c1e820a61000b80acc142e027504068297c23960a47035b849c4002a0a0b0531812bc10fa11ed050780b2c101e0807078183a1c032a066304e9848da05670017000a82984101a11ed01658297c14c6080f013e8201c1e060e870185839740b6e0e6b051e83d141e820f27075483a9c14620a35051b828cc1e460f1f0228815ac08ee045f023780d5c06560a5708c983af41c460ebb075c838d403460a01010984334042201fb01598295403ca07bb03d481cd41bda0fd700cd821040016072904f9800240d7206bb0724845fc1f3101a3879083c7c226d001785308298c14be001507a083d1c14ba0f03000b8466414ae02d50122809d407ca0a47035b80b1c1c1a0e090881828e40f3605fd093881d3c034502c785308298c14ba0f03000b8466414ae02d5052f8091404ea03e5052381adc1cf6120702db839ac1d520ea7017081e6c0f3a079503c381df41f321005072c80b1c0e5206eb03778293c1496030f809d800d4086a004d0175c118408a902c7852e83c0c23320a570530809d41d520ea70802807cc1f320e590531800541e820f47051b828cc031202eb040b842b40fca07d7083982934028204ad000f821f4009612b5045980b1c149e0883015cc00d4057102eb8531800541d92110701898077c042a056101318150c051a04ad070b80ba6149a02e783658292205c30a61035b8297404ea0f0308cc8295c14c6001508f68204c21be11d70457807cc059a0ec903f181f5c11f21107039480c4c03be019b02b08085205ab0a5f073d8481c14ba05b7073583aa41d4e04510238811bc03a20e2b01468204c057b079b03ca80ade1f320e09052940a36002a0ec9079a83cc4220e0a530141c0c4c04ef01df01254074614ba0ea90753802040f3a079503be8472420090081852e8005423da0813079a847bc059a0a52800bc29741e060a6105318297c0b6e0e6b000a83aa41d4e0017013a83a1404e6008101f28291c0d6e0277017081d140f36077d03ff8202c1f321005072c809f4032a0729037581bbc149e0a4b08b8804ec006a0621002683af408c2119300ccc10d408a90195852f8298c04fa0a61052381adc002a031902db839ac1e820f47038480624032a0881095a812bc10fa05430330815ac0c3e0455075e8480423260437047e4065603120709075383aa41f320e5908028005414c60319052f816dc1cd60a3705198293c0276003502f88013403a205550230807240a86045500cc80654032e04ad05258293410a208ff079e8091c20e5027d879183c7c08320415020b848aa04ef0a61052e809d407ca0a47035b83c0c14c6001507a083d1c24e208af093f81d2c095e0a4f043e809dc0e5206ef047c845c4102a0ecf0310409de148e0a5d0781828dc14660661030f83b3c102a0f3b03f1841ca04eb0a5303ca8449a04e70e0d07818298414c6001507a083d1c1c120e0b051c8291c0d6a079b04568440c0bfa074b00d1c12bc010b0665043e40206002e0015053180c6414ba0f0305308297c0b6e0e6b075483a9c0101) (ReplayFast.packedGroup 2 0x20f035b828e424e20eff03a5812bc0bfa0fcb02ea821f2067700a500ca8297c002e0e8705318005406160e5d0530816dc1cd60a3d07a283c9c14620a3507a380cec0e8a02dd01a680db406d6036f01ba811dc08a20453084e849b42232129d020b8104404fa0a570529829241d82042f021a810dc21960e0b07028292c06a20ded03778224c06f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2dd01a680dd406d6036d03a2809141c120e0b051c8291c06a206b501a54083e048a0e0d07438298c002a030b07a083aa41d4e0f47051b828fc23961127052380b5c1c12) (ReplayFast.packedGroup 0 0x1a5c0cec041e))))
def a16 : List (Nat × Nat) := [(11,0x2000ff07e03c01860c105801e00c0041), (64,0xa404001fe0f906e03601860a003401800a0008), (66,0x7e03d41e40e406a029412a074), (82,0x4001fe0fc07803741860c105801e0082008), (140,0x5801fe0f9070036018608003081700a0020), (202,0x4001fe0fc07803841ba0c306082c00f0041), (204,0x17007802000e206c028013c06002f), (209,0xd8068030c110048), (232,0xa404001fe0f906e030c140068030014009e008), (263,0x2000fc07c83801ba0d806183041000710348184040009), (313,0x35016809c04a82100aa035), (314,0xf90740384186048), (315,0x14c06601b00b8055028013409200c), (318,0xd006181f40e206d), (321,0x14c06601f40d8055028013409200c), (326,0x14c07083701a20c303e81b00a000c), (345,0x2e00f006182000fa0710340140090030), (347,0x1900c304c0218108009), (348,0x15606b01d80bc05802b811806e019), (350,0x3e41c20d90618218108009), (355,0x5f02000ff07e03dc1e00e006b030c1820b805802800e806c0308160082037), (362,0x76030416a0b005682a411802c), (368,0x61830416a0b005481f40e206d), (371,0xc306082f416a02c), (372,0xc306082f406802c), (373,0x8c83c010007103701b00a0030), (391,0x78026010007103601600ae050027810406e0300178080032008), (397,0x37416809c04a82100aa035), (413,0x4001fe0fc07803741860c105801e00d0041), (415,0x74030c142048), (421,0x2000ff07e03e41e00e006e830c1820b005002000f007103081700aa0500248104040009), (425,0x7e03ec1e40ea06d02e80fa073)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5d018580b641d0e0153050e80324069a0e0d02b18145c08ee019b052984a7420f6054302288293402ee03e301f081acc24220a4880cdc298c14be0e6b02db83d24002a049f051e83c9c14620a350705837fc1c0a03df0523837b408a2109d017080de42232041105268295c028601710217813dc0a920ea307454054e14be0e87000a80b6414c6030b072e8127c0b6e0e6b00a980d340ac60517023b8066c14a6129d083d8150c08a20a4d00bb844f407c20a49052381abc1d5e008680cdc005414c6049f052f816dc07be019b02758446404fa013d00a68295c1d820a4f094a8291a01930a5f002a83a1c002e0015016c8298c06160e5d024f816dc1cd60ea9075382874069a056301af811dc01920a53094e841ec0a8604510526806dc02ee11eb01f081acc149208a103cf8291c255a0f9901a5c0084009500c9800b8298c14be0e6b002a83a1c0b6e001501858397405b20a1d01a6811dc1e920a25051583d141e8e03df05018114423861207088c8105c04fa0a5b052b829241d82087f021a8292c0dde1293089a8240c144e08c4802ac005c14ba0153002a80cec148e00c9019fc09c414a500c9800b8297402a60055019d8291c0d6e0e3100ca8297c14c60189078180054093e05b7073580b7c1c1203df051c811440f36056b028e847b40a8600c904fc81ca206770e0b07038294c1472079508fd40b761f620a4680a9c065414be0a6300c4800541e420f1f00cd8294c2532073100a980b3e07c210b507578291a02a70ea707548005414be0a6300c48065403361299052981e5c1f32014f03cc8127c0b6e0e6b079183c8402a604eb073d8147414ae12bb022c4066e093e02df074280f7c02a50195852f8298c0312001507a283d0406260319052a8441c242e0eb5042040626082a027d07988295202a705b70735811440ad6051d02a1806dc09d50055852e83c0c002a0a63000b8127c14be05b707358015414a6027503ca83cd4253a08a901f5847b41026081501678284c1e7607e303f08295c1cf6045102b581474033600c9039440156002e0a2b052e83c0c002a0a63024f8297c0b6e0e6b07a283aa41d4e0f47016f83a1407be0a03002a822ac112e077d080280d2c00be07ff0064824040e520f3d05138039e1e2a08c4802ac005c14060a5f01ef83a14002a02df052e8298c093e05b70735847b400be005503508054c149e11e9027b4015614c60a5f02db8005c002a049f016f80f7c14ba11ed073583a141406005f006480d2c1e0600550394403261d520ea7051f81bac20d20a4f0052c04f409ed005f82868147400bd001785318297c0b6e0e6b000a83aa41d4e0a61000b8397406160e8700528481c01ce0195016e80d3408ee04510122806241c1a033b052984f2c0f3e0ed107cc8381c0191033b80c4838341c160e0901c48032203130a5f05308005c1d0e0a6300528481c1cd605b7000a80c2c1cba00e700ca80b74069a047702288091406be0563075483a9c06760a5303cf81dfc1f32100501638293c0dd606a1095a812bc0a860189019f81ca206770a5f000b83a1c14c600a50903839ac0b6e001501858397401ce0195016e80d3408ee0451022a83a4c14c2024502b183d041e8e03d501f28291c0d6e033b076583bfc22060375052d81ddc0ee208b302578150c10fa017708b140dd61d4e0ea907cc8298c002a030b072e80d3406be0563053080b1c25560a4f052684ad40c1604af01b3c409c1491033b85308297c002e0e87053180294240e0e6b02db8005406160e5d00738065405ba034d023b8114407ca0a47035b80f5408aa0e9301228158c1e820f47006483aac1d5e033b052d81ddc0ee208b302578150c10fa018900bb81ca4149206eb03778182c149e1171031240cee1d4e0ea907cc8298c002a030b072e80b74069a035f053084aac149a02c7052782204256a13a903ad81d9c0f4902c7809d842aa01930a61052381adc14be001707438298c014a12070735816dc002a030b072e8039c032a02dd01a6811dc08a2024501b38158c0c421103006480af60e52028d837581bbc0367117105274032614be0a630903816dc1cd6001507a283d04031205430256829340c22060d05248210401920e17090b4065601ce0a5f053180294240e001707438005406160e5d0530816dc1cd6011902b1811dc08a2024508e58449c148e02d7035b849c4115e04af0440821fc20f6054305278293402ee02c7052483b2c010d00e780528005c14c20a63075483a9c01ce02bd0706838ac1e060a5f090383a1c002a030b072e829840b6e0e6b08f680b2c141e0195022884754142e11cb01ab809d4148e0371070481adc051a0a3902ff849fc1036124b0527406561e06001501858397408e2047701468065406ad00e7800b8288414be0a6300528481c1d0e001501858397414c205b7073583aa41d4e033b03cd81e740f2a077d0404820441f320a53080280d2c142e03e5052381adc01ce045508ea8469c14360357021a807cc06be036f01ba8292c042a06ef00ef8431c11fa1107001a8220420b500e785238294c1d4e0ea907cc83974002a0f2307908118408ee0469023780d5c06560a5708de8464c22a60a4b075e8388c1d760a1b03108441c13be01df007380854036612ea81a5c294c14be0a630903816dc1cd600150228811bc219a1282819dc3c0c14be0a6300528481c002e0e87000a80c2c1cba0a6102db839ac23da02cb05078083c142e11cb013a8291c0d6e1271093f822bc095e0a4f019d8115423aa035702b18150c0312072903778487423b9033b800b8283c002a02cb07818029414be0e87053180c2c1cba05b7023b847fc06ae01890195847740e51020f800a80b2c1e060a5f0743839741cd60451023b811bc06ae11ef00cac2854103500a5853180054002e030b072e8298414be05b700ca802941c1a033b01228083c0e8a035101b98382406960389877f828e206e70a53079784f2a06a307c9076c81f4206970a5f000b83a1c14c600150185816dc1cba0195053080d2c0149) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xabd0556414b615860aaa8295c2af415550529855d82aa20a4b0abf0553410f615760aa6820cc10f4083104338219810620a47043d05444148608660a888289c40fc1509041d820e82a120a23103f05414142e083a0a828210c1084150103d581ea82a02082f0a7b020b4142614ea041681f4c29ec07d10507853a80fa20713038906f34130e09860c388282c3dac1bc104ef87b2813ba09eb0dcd0277c370c1b6904e986df836d209cb0d51069e4138e19720ca481bac324c19120374826fc321406e903e7863e80f9a09bb0c7d063b40f6607b20c7281ebc0f6418e1037581eb80dd207cf0c7501bac0f9c06e904c9863480dd2079b03cd07e44131e079a0c5e8261c315c189104bf862b8311a09630c150606412b6182a0c0a8255c304c1811046786098301a08b30c1106024110e18220c02821fc303c18010379855b80de2087b0aa1054b410ce153e0a948210c2a741525041d854e82a4207ab0a9b054740de607aa0a8b01bc41066150e0379853e80de207d70a7901bcc0fac06f10417853680de2082b0f6d06f2410461ec20c5c81f5c29c414d503e98537829aa07cf0c6d063340f8e18d60c6681ecc320c18f503d7863f831e207ab0aa3054c40f361ec60c6081c4c3dbc1bd1037985348299a06eb0c65063140d361cca10328196c0cb41f5d030b8219839ac213d02e1848483f52036f0f1108954066e1e0611988064c3cac232d0055816c80052002f0a63052f816dc1cd60015000b8127c00aa) (ReplayFast.packedGroup 1 0x2a2c2b1415650541856382ac20a7f0ac10558414f6158e0aae829dc2b04155d0539856182ab20a5f))))
def a17 : List (Nat × Nat) := [(11,0x8003fc1f80f00618304160041), (42,0x6181e40c2059), (47,0xbc83c01c20c806182000d005802b8140060008), (82,0x17804001e40ec0740340160082037), (100,0x4001fe0e106e033c140060), (115,0x3f01f60f2075036817a07a), (169,0x1fe0fc07c03c01860c105801e40c2041), (196,0xe106181f40e206d), (202,0xfc078038418605d), (205,0x1fe0e106e033c182060), (217,0x6182d815c0a7), (219,0x3fc1e20c105e02e015e0a0), (263,0x4001e00e106e03601860c104001b00d006102e015c082008), (326,0xff061830417e0a7), (350,0x10007f830c1820bc05c02c014e0a0), (355,0x8c02600c205702080dc032008), (359,0x68032418c0c406181e40e2069), (366,0x30c1700b50568298110028), (368,0x3fc1fa0e106d8340140060), (389,0xb803c00fe071034014008202f), (406,0xb003800fe079030815c0a0020), (413,0xf9070830c052009), (415,0xf9070830c152048), (421,0x11804c02540b005501c0080032008), (422,0x2e20ac05401b00d003c01680a404c024), (424,0x1f80e006e835019805c), (435,0x2f80fc06182b010007d03a01b00b8041), (441,0xe8066830c110048), (442,0x165042620b043021000c004), (444,0x195085c42a20f0460220018008), (452,0x1dfc1fc07e), (486,0x4e908003e810007a), (490,0x61c2d3), (491,0x15f0a7e213), (492,0x15f042620b), (497,0x14f810c006), (499,0x568043021000c004), (500,0x16a083c11800c), (501,0x2d40460220018008), (520,0x13ac1f407a), (522,0x1dfc1f807c), (523,0x16a083c110008), (524,0xc5042e20f0460220018008), (526,0xc405a6215), (528,0xc405a6217), (537,0x62420f0460220018008), (542,0x66c30f), (543,0x900459), (545,0x90445b), (556,0x12088b225f), (563,0x90845d), (597,0x12108b625f), (598,0x90c45f), (600,0x12188ba25f), (607,0x13a097e277), (609,0x27412a44ee275), (611,0x13ac200080), (612,0x14f8108004), (622,0x15a0a7e20b), (623,0xafc20b043021000c004), (625,0x1738b4a223), (626,0x19c0c8e243), (628,0x1cb0e06265), (631,0x38189ac4ce265), (634,0x3a11c0c4ce265), (642,0x1dac1f0078), (643,0xb4811800c), (644,0xb48110008), (645,0x6202d5), (648,0xc485aa217), (649,0x1890b4c42e215), (656,0xc485aa215), (657,0x18a0b5442e215), (658,0xce061e225), (660,0x66c221), (661,0x670311), (662,0xce8622225), (663,0xce061e221), (668,0x19d0c3c44a221), (669,0x674313), (670,0xcf0626225), (671,0xce8622221), (672,0x19e0c4444a221), (674,0x678315)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdae8429c214c1b5d07c383e1834520f5b07ad068a41e4e0f260d1483ddc1eec1a2907a983d48345211170d27068a41e160f0a0cee83bac1dd419dd075f83af833ba110f0cfd067741d3e0e9e0cc683a4c1d24198d075b83ad8331a110b0cd1066341d060e820cb483a7c1d3c1969074983a4832d20ea30751065a41d360e9a0cb483a3c1d1c1969073b839d832d209c704e3065a41cbe0e5e0ca283a0c1d041945072383918328a10fb0cad065141cbe0e5e0c968393c1c9c192d072583928325a0e3f071f064b41c560e2a0c8a843dc3244191507d983ec835320fa307d106a641f960fca0d4c83eac1f541a9907cd83e6835320f9307c906a64139609ca0d4c83eec1f741a9907d983ec834ea0fa307d1069d41f960fca0d3a83e1c1f0c1a5107ad83d6834a20f270793069441ede0f6e0d2883d3c1e9c1a51078f83c7834a20f17078b068141de60ef20d0283b9c1dcc1a05076d83b68340a0ecf0767066d41d860ec20cda83acc1d6419b5075583aa8336a1087084306ce4212610920d9c841fc20fc1b390839841c83672108b084506ce4210e10860d908425c212c1b21084984248364210f310bd06c84209e104e0d84840fc207c1b090833841983612106b083506bc420a610520d78843bc43041af108038401835b20ff707fb06b641fae0fd60d6c8407c203c1ad9080384018357a1023081106af41ffe0ffe0d5e83f8c1fc41abd087588628357a10db0dad06d3421ae21760da681c4c0e241bc50415820a8378a10d30ddd06ec4219e1ed20dd88432c37741bad086386ef8375210c30ddf06e9413a61b9e04e8842fc372409d1085d86e78370210b70dc906e0421661b960dbc842bc372c1b75085586e3836e210a70db306d4421461b620da88425c368c1b350849885b8366a108f0da306cc42116216e0d988421c36941b2d083f86d28365210770d9f06ca420e61b420d92841ac36341b050833885f8360210630d8d06c0420a61b120d7e8413c363c1af9082386c4835f2103f0d8b06bd420761b0e0d7a8408c35d41ad5080f8861835a2100b0d7506b44200e1aee0d6683ffc35c41acd07fb86bb835920ff30d7106b241fc61ade0d6283f5c35cc1ac107e786b7835820fcb10b906a541f7e1ab60d4883eec42e41a9107d986ae8351a0fab0d5d06a241f4e1aae0d4483e8c35641a8507cd86ac835020f970d5306a041f261aaa0d3e83e2c353c1a7d07c3869c8348a0f770d35069141ede1a720d2083d7c34d41a4107ad869b8347a0f530d31068f41e9e1a6e0d1c83d1c34c41a39079386998346a0f230d2d068c41e3e1a5e0d1683c6c34ac1a2d078b86928344a0f130d25068841e161a160cf883bcc343c19ed07778685833da0eeb0d07067a41dce1a1a0cf283b8c341c19e5076d8684833c20ed70d05067841d9e19fe0cec83b1c33fc19d50761867d833a20ebf0d01067341d7619f60ce683adc337c1999075986728332a0eaf0cdf066541d5619c20cc883a9c337419910751866b833120e9f0cd9066141d3619a60cc283a5c334c19810749866a832fa0e8f0ccf065f41d0e199e0cbc83a0c32ec1951073b865d8329a0e630cb7065341cbe19660ca08393c32bc1941072586558327a0e470cb1064e41c8619560c9c838fc326c19190719864c8323209bf0c8f026f41c56192a0c86826ec323c190d04c9826e8132207af03d7026440f8e09ba03e28387c0f5c07c5070b87af831420e0f0c59062841c161ebe0c4e837bc3164189d06ed862d831320dd30c55062641b9e18b60c4a8371c3154189506e18620830d20dbf0f5b061a41b6e18820c32836cc310c186106d7861e830c20da30c43061741b3618760c2c8365c30fc185506c7861d830aa098704c30614412c6184604b08256c3d5c095906c58611812b209570c25025541b06183e04aa8233c309408cd06bf860f8119a08b30c1b022c4110e18420442835dc306c0885043f860e810fa0d5b0c19021f41aae1ea60bea8354c2fec17d506a785fd82fa20d4b0bfd05f341a8e17ee0be6834fc2ff417c9069985fb82f920d2f0bf905f141a4e17e60be28348c2fe417c1068f85f982f820d1b0bef05ef41a2e17ea0bdc8343c2fbc17b9068585f882f6a0d070bf105ec41a0617a60bbe833fc2f4c1779067d85ea82eea0cf70bcf05dd419e6179e0bb8833bc2f44176d067585e582eda0ce70bd105da419c617960bb48337c2f341765066d85e382eca0cd70bcd05d8419a6178e0bb08333c2f24175d066585e282eba0cc70bc305d64198617520b90832fc2e941721065d85d282e3a0cb70ba705c64196617420b8c832bc2e9c1715065585d082e2a0ca70ba305c441946173a0b888327c2e8c170d064d85ce82e1a0c970b9905c241926173e0b828323c2e641705064585cd82e020c870b9505c041906172e0b7e831ec2dec16c9063b85bb82d920c730b7b05b1418ce16ee0b628317c2de416c1062d85b982d820c570b7905af4188e16e60b5e830ec2dd416b9061785b782d720c230b7505ad4183e16de0b5a8306c2dc416b1060985b582d620c030b6905ab417ee16da0b5482fcc2da416a905f785a782ce20beb0b4f059b417c616a20b3482f6c2d2c166905eb85a882cca0bcf0b4b059941796169a0b3082f1c2d1c166105e185a682cba0bb70b4705974176616920b2c82ebc2d0c165905d585a482caa0ba70b43059541746168a0b2882e0c2cfc165105bf85a082c9a0b770b3d0593416e616460b0e82dac2c7c161905b3858f82c2a0b630b210584416be16360b0882d6c2c6c160d05ab858e82c120b530b1705824169e163a0b0282d2c2c5c160505a3858c82c020b3b0b1505804165616320afe82c7c2c5415fd0587858982bf20b0b0b13057d4160e15ea0ae082c0c2bdc15bd057f857882b7a0af70af1056e415de15e60ada82bac2bb415b50573857982b620ae30aed056c415be15d20ad682b1c2bbc15a90561857482b520ab70ae705694155615d60ad082a6c2b9c15a1054b857282b3a06f30ac901bc41526158a0ab482a3c2b2c1565) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cb01db40f26079203b6828dc146c076d03bf81df80eda078b056701db40e9e078a03b681d0c0e9c074103a381d180e8208f3047901d040ebe075e03a081d5c0eac074103a981d480e82076b03b501d040ec6076203a0828cc1464074103b381d980e82074b03a501d0410260aca03a081d6c0eb4074102f7820480bda09270493017b411d608ea02f6817dc0bec05ed037781bb80bda06030301017b40bfe05fe02f6828ac145405ed0303818180bda05f302f9017b410060b3602f6817ec0bf405ed016182008058208d7046b00b0408b6045a016080b4c05a402c1016580b28058202cf016700b04058e02c6016082aec165c02c101dd82ae8058200e701dd00b04000e000600728000c000400e50079803c801ca059302c900394118e08c600728112c089400e501258092801ca01b700db0039403d601ea0072805cc02e400e5036381b1801ca050302810039404d6026a00728130c098400e505038281801ca055b02ad0039401ee00f6007282acc164c00e501d582ac801ca00db01d50039401a600da00688035c01ac00d1006f8037801a2074f03a700344088e044600688079c03cc00d100d9806c801a2016f00b7003440d8606c20068812fc097c00d105018280801a200e3007100344162e0b22006882abc155c00d100138009838d200230011071a4117e08be0e3481fbc0fdc1c6903bd81de838d2058b02c5071a401e600f20e348091c048c1c6900d5806a838d201df00ef071a401be00de0e3481aec0d741c6901338099838d204b7025b071a413f609fa0e348155c0aac1c69005d802e838d20aa7058d071a401de0aa60e348001c01dc000503bb81dd8000a07eb03f5000140b0e05860002822ec11740005021d810e8000a00270013000140486024200028069c034c000500ed80768000a00db006d0001402c60162000281adc0d6c0005027b813d8000a0263013100014096604b20002827dc13ec000502a981548000a00b7005b0001415460b16000280e6c15440005007580e68000a00030075000040ee6077200008160c0b040001045b822d800020437021b000040e8e074600008008c00440001011f808f8000201a300d10000403ae01d600008035c01ac000100af80578000206b303590000409e604f200008097c04bc00010257812b8000209f304f9000040a9e054e0000802cc01640001058982c4800020a9f054f00004072e03960000833ec19f417810677833b82f020cdf066f05e04199e0cce0bc08339c19cc1781066b833582f020cfb067d05d5419de0cee0baa8337c19bc17550667833382eaa0d03068105d5419ee0cf60baa833ac19d41755066d833682eaa0ccb066505d5419860cc20b92832dc196c17250653832982e4a0caf065705c94193e0c9e0b928324c192417250645832282e4a0c83064105c9419860cc20b7c832dc196c16f90653832982df20cbf065f05be419660cb20b7c8328c194416f9064b832582df20c7b063d05b3418be0c5e0b66830ec187416cd0639831c82d9a0c57062b05b3418460c220b668306c183416cd05fb82fd82d9a0c7b063d05a9418be0c5e0b52830ec187416a5063b831d82d4a0c5b062d05a94185e0c2e0b528300c180416a505f182f882cea0bcb05e5059d417660bb20b3a82e8c1744167505eb82f582cea0bc305e1059d417560baa0b3a82dfc16fc167505f182f882c920bcb05e50592417660bb20b2482e8c1744164905f782fb82c920bdb05ed05924178e0bc60b2482ebc175c164905c182e082c920b6305b10588416ae0b560b1082d1c168c162105a782d382c420b2b05950588416c60b620af882d5c16ac15f105a382d182be20b7305b9057c416d60b6a0af882d7c16bc15f105a982d482be20b3b059d057c4161e0b0e0af88352c1a9417d90697834b82fb20d0b068505f641aae0d560bec834fc1a7c17d90691834882fb20d17068b05f641a0e0d060bec8352c1a9417ad0697834b82f5a0d0b068505eb41aae0d560bd68354c1aa417ad06a3835182f5a0d27069305eb41a360d1a0bd68451c3d4417ad058182c082b8a0aef05770571415ce0ae60ae282b1c158c15c5055582aa82b8a0b0305810566415de0aee0acc82c1c160c1599057f82bf82b320aeb05750566415be0ade0acc82adc156c159904ab82558305a08cf0467060b4110e08860c16821fc10fc182d04ad82568305a095704ab05ff412c609620bfe8360c1b0417fd0459822c82ffa113b0f5505ff415060a820ab8829cc14e41571054782a382ae20a7b053d055c414b60a5a0ab88292c14941571054182a082a920a7305390552415260a920aa4829fc14fc1549052f829782a920a530529055241b660db20c36836fc1b7c186d06d18368830da0d9706cb061b41b660db20c268370c1b84184d06df836f8309a0daf06d7061341b360d9a0c26844cc3d64184d037981bc82a320833041905464148e0a460a8c8289c144c15190511828882a3208430421054640de606f20a7e8291c148c14fd05138289829fa0a430521053f41076083a0a7e81e6c0f3418a504bf825f8314a0ddb06ed062941c2e0e160c528373c1b9c18a5070583828314a079b03cd062241ba60dd20c448376c1bb41889070b8385831120e0f07070622422461eba0c4481bcc0de414e50419820c829ca0867043305394105e082e0a7281f4c0fa414e504c3853b829ca079b03cd026141ba6079a06e8825fc0f34097d06e381e681b8a06eb0375064041c560e2a0c8081ecc0f64190103d781eb832020e1f070f06404137609ba0c8081bac0dd418dd04df826f831ba099304c9063740f8e07c60c6e81ecc0f6418dd086384318376a10cf086706ed4218610c20dda8447c434c1bb5086384318374210d3086906e84219e10ce0dd08446c3d9c1ba104ef82778371210bb085d06e24216610b20dc48274c13a41b890857842b8371210ab085506e2413be09de0db6827ac13d41b6d085d842e836da10b3085906db4216e10b60db68274c13a41b5d04ef8277836ba09eb04f506d74217e10be) (ReplayFast.packedGroup 5 0x101f051d41716145e106282d0c00fc1fdd059f852183ffa0b370a4507fe405ee02f60fcc82cbc3efc0b270fb307c9400fe007e0fd08251c128c20410591849483f3a0b1b103b0520415b610421138826bc3ab420d9044f841b83fea01f300f9074540e0607020e8a8005c002c1d15042d82e783a2a07e304d7074540e7e089e0e8a81cec10b41d15039b81f883a2a072f039f074540e56073a0e8a81c9c0e6c1d15039181ca83a2a071f0393074540e3607220e8a81c5c0e3c1d15038781c683a2a070b038b074540e0e070e0e8a81bec0e141d15029181c183a2a050b037d0745403e6072e02848061c030c01f1007d8148803e200cb0065003e40c96064a007c82b4c173400f9038181c0801f200c70063071f4001e000e0e3e829ac172c1c7d04d3829a838fa097304d3071f4113609720e3e8215c11341c7d03ef8215838fa069303ef071f40c8e06920e3e817ac0c8c1c7d028f817a838fa047b028f071f40826047a0e3e80f8c08241c7d01b180f8838fa032301b1071f4057e03220e3e8082c057c1c7d00fb8082838fa018700fb071f4028601860e3e8048c02841c7d007f8048838fa00cb007f071f4003e00ca0e3e8006c003c001904d182e480032096f04b7000640d1e068e000c8190c0c840019023b811d80032035f01af00064063e031e000c80aec05740019042982148003205e702f3000640116008a000c804fc027c001900c1806080032089704d1000640816040a000c80f6c07b40019037b822580032011f008f00064040e0206000c8016c00b4001900638031800320017037b0006400260016000880c6c0634001101ad80d680022063f031f000440d16068a00088299c171c00110239811c80022084f042700044010e00860008804ec0274001100bf805f80022099f04cf00044080e0406000880f5c07ac00110449822480022011b008d0004404060a6600088030c04040011002b801580022000f0061000440016000e0004804dc026c0009053182e2837b2099b053106f6412d6099a0dec8249c12d41bd904478223837b2084b042506f640fb607da0dec81a1c0d0c1bd9031d818e837b205e302f106f6408de046e0dec80c5c062c1bd9015b80ad837b201ff00ff06f6402f6017a0dec804cc02641bd9008b8045837b20083004106f64003e001e0dec8005c002c1bd900078003837b208ff0493023f412460922047e824bc125c08fd048d8246811fa090f0487023f41216090a047e8241c120c08fd0495824a811fa09130489023f4147e0a3e047e8247c123c08fd04818240811fa0acf05a1023f4122e0ada047e81f9c122c08fd02f7817b80fca02c3016101f940fd607ea03f281fbc0fdc07e5047d823e80fca080b040501f940ff607fa03f281ffc0ffc07e503fb81fd80fca080f040701f940fe607f203f282b2c167c07e5040382b480fca0777040301f940ede077603b681dcc0ee4076d03bd81de80eda08f7047b01db40f1e078e03b681e1c0f0c076d03c181e080eda0797))))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x46f00a9c433414aa07b900e88066c14ad0017875483a9c146e0a3f000b81c741222091705308054c1f4d0017852f8298c0b6e0e6b000a83d141e820ea9075383c8c1e3e0017076983b1c1e1211b1013e83f7c10820177018980c64093e054302b5811441d0212f6818cc298c002e0313075383aa41e1a0f9b05308173c1c1604ae8189c3b1c1da60015079183c7c0626031908824173e14a611af039984442095f0a61053183aa41d4e0017078483f7c02ee0f0d07cd83c1420060a5f0769809f40e3611b102db800541e820f43074284a3c0ad6046502a1812bc0b9a0a4f044084ad41162072b041541736027210f68166c00540f3a02cd08f640916048a113c82e5c4954149d05c9882f8294a0b8f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6eb080180c3c149d0841823080132106f0a5d07818242c0e5206c3036a81b3c0a6e010e8410c3c0c12160a37051981eac11ce07bd07ec41c761e06090b0456822bc11c208df0394823e421bd071b853083aa41d4e12b504568293c0f36077d07cc815ae14b60543872c812be006a0319809d8013202ef0a5d016683c0c14be0e8504858005408a2) (ReplayFast.packedGroup 1 0x30f82db8281403120177012280f94148e06b7038e81e6c0efa0f99052d839641042019b0800820dc0dde))))))
def a18 : List (Nat × Nat) := [(0,0x13c08402f011007c024010007c02c0140070030010005), (1,0x4f02180bc04601f009804001f00b0038010007), (2,0x2200900420140088030012005002400c004), (3,0x2300b404c01d00b003c01c0090034014004), (4,0x2300980420160088038012006802800c004), (5,0x8e03901a80cc064027010805c02200f003c014006), (6,0x23809c042017008803c012007802800c004), (7,0x4540b403a00f007002400a), (8,0x2100a004401800900400140070030010005), (9,0x2180a004601800980400160070030010007), (11,0x1fe0fc078030c182041), (21,0x8a823009802c00e0034014004), (22,0x8a823809c02e00f003c014006), (31,0x4c825c108017), (32,0x45c084022009002800c004), (33,0x8b823009802c00e0034014004), (34,0x8b823809c02e00f003c014006), (44,0x8c821008802400a0030010005), (45,0x8c821808c02600b0038010007), (46,0x4640a00300100038018008), (48,0x99823009802c00e0034014004), (49,0x2380b404e01d00b803c01c009003c014006), (50,0x2800c005a02000e804201e00e006002400a), (52,0x13808602e0118078026010007402c0140070030010007), (53,0x4e02100b804401e009004001d00a0030010005), (54,0xa082780bc03e010007c02c00e), (55,0x2700b805001e00c004001d00a0038018008), (56,0x8c82700b803c010007402800c), (57,0xa082e80f403e01e00ec06402a), (58,0xa0821808c02600b0038010007), (59,0x5f40a00300100038018008), (60,0x2780bc05001f00c004001f00b0038018008), (61,0x8c82780bc03e010007c02c00e), (62,0xa982c00e004001880b8058028), (63,0x4940b403a00f007002400a), (69,0x494084022009002800c004), (70,0x92823009802c00e0034014004), (71,0x92823809c02e00f003c014006), (72,0x49c0b403a00f007002400a), (76,0x49c084022009002800c004), (77,0x93822009002800c002400c004), (78,0x93823009802c00e0034014004), (79,0x93823809c02e00f003c014006), (80,0x4ac0b403a00f007002400a), (87,0x94821008802400a0030010005), (88,0x94821808c02600b0038010007), (91,0x9482700b803c010007402800c), (92,0x9482780bc03e010007c02c00e), (94,0x4ac084022009002800c004), (95,0x95823009802c00e0034014004), (96,0x95823809c02e00f003c014006), (97,0xb0038016808003a01880b805802800f007002400a), (104,0x96821008802400a0030010005), (105,0x96821808c02600b0038010007), (106,0x4b40a00300100038018008), (108,0x9682700b803c010007402800c), (109,0x9682780bc03e010007c02c00e), (117,0x97821008802400a0030010005), (118,0x97821808c02600b0038010007), (119,0x4bc0a00300100038018008), (121,0x9782700b803c010007402800c), (122,0x9782780bc03e010007c02c00e), (124,0xd003901c00d406603201800a204e0260120084022), (125,0x4cc0b403a00f007002400a), (127,0x4cc084022009002800c004), (128,0xbd823009802c00e0034014004), (129,0x99823809c02e00f003c014006), (130,0x4e40b403a00f007002400a), (143,0x9a821008802400a0030010005), (144,0x9a821808c02600b0038010007), (145,0x4d40a00300100038018008), (146,0x9a82780bc03e010007c02c00e), (151,0x9b821008802400a0030010005), (152,0x9b821808c02600b0038010007), (153,0x4dc0a00300100038018008), (154,0x9b82780bc03e010007c02c00e), (169,0x14808003fc1fa0f907083201860c105001a00c005802a8140092008), (173,0x4e4084022009002800c004), (174,0x9c823809c02e00f003c014006), (175,0x4f40b403a00f007002400a), (176,0x7502e80f406e03601ac09403e01e00ec06402a), (177,0x8c82e80f403e01e00ec06402a), (178,0x9682e80f403e01e00ec06402a), (179,0x9782e80f403e01e00ec06402a), (180,0x9a82e80f403e01e00ec06402a), (187,0x1fe0fd07c83c01900c306082000d80680300124060008), (189,0x5e82d407a01d), (197,0x4f4084022009002800c004), (198,0x9e823009802c00e0034014004), (199,0x9e823809c02e00f003c014006), (200,0x4fc0b403a00f007002400a), (214,0x9f823009802c00e0034014004), (215,0x9f823809c02e00f003c014006), (216,0x5140b403a00f007002400a), (229,0xa0821008802400a0030010005), (230,0xbe821808c02600b0038010007), (234,0xbe82780bc03e010007c02c00e), (238,0xbe82e80f403e01e00ec06402a), (245,0xa2823009802c00e0034014004), (246,0xa2823809c02e00f003c014006), (248,0x51c0b403a00f007002400a), (257,0xa3823009802c00e0034014004), (258,0xa3823809c02e00f003c014006), (260,0x52c0b403a00f007002400a), (269,0xa4821008802400a0030010005), (270,0xa4821808c02600b0038010007), (273,0xa482700b803c010007402800c), (274,0xa482780bc03e010007c02c00e), (278,0xa482e80f403e01e00ec06402a), (283,0x52c084022009002800c004), (284,0xa5823009802c00e0034014004), (285,0xa5823809c02e00f003c014006), (286,0x54c0b403a00f007002400a), (290,0x74830c0e2069), (299,0xa6821008802400a0030010005), (300,0xa6821808c02600b0038010007), (301,0x5340a00300100038018008), (303,0xa682700b803c010007402800c), (304,0xa682780bc03e010007c02c00e), (316,0xa7821008802400a0030010005), (317,0xa7821808c02600b0038010007), (320,0xa782780bc03e010007c02c00e), (322,0x4540e406a0330190084022), (327,0x5640b403a00f007002400a), (328,0x4940e406a0330190084022), (339,0xaa821008802400a0030010005), (340,0xaa821808c02600b0038010007), (341,0x5540a00300100038018008), (342,0xaa82780bc03e010007c02c00e), (352,0xab821008802400a0030010005), (353,0xab821808c02600b0038010007), (354,0x55c0a00300100038018008), (356,0xab82780bc03e010007c02c00e), (358,0x1fe0f9070830c0b2049), (376,0x564084022009002800c004), (377,0xac823809c02e00f003c014006), (378,0x5740b403a00f007002400a), (379,0x7503680f406e03601ac0bc05c02d814809402a), (380,0x8c83680f405e02e016c0a404a), (381,0x9483680f405e02e016c0a404a), (382,0xa083680f405e02e016c0a404a), (383,0xa683680f405e02e016c0a404a), (384,0xa783680f405e02e016c0a404a), (385,0xaa83680f405e02e016c0a404a), (391,0x7f83f41f20f0070830c1820b004302100fa07803881800b00500248104060008), (393,0x6182c40fa05d), (396,0x11804c0160082037010006402c008), (398,0x574084022009002800c004), (399,0xae823009802c00e0034014004), (400,0xae823809c02e00f003c014006), (401,0x57c0b403a00f007002400a), (402,0xae82800c00400108078038018), (417,0x57c084022009002800c004), (418,0xaf823009802c00e0034014004), (419,0xaf823809c02e00f003c014006), (420,0x5a40b403a00f007002400a), (428,0xb0821008802400a0030010005), (429,0xb0821808c02600b0038010007), (430,0x5840a00300100038018008), (432,0xb082700b803c010007402800c), (433,0xb082780bc03e010007c02c00e), (442,0x594049022810c084009002800c004), (443,0xb083680f405e02e016c0a404a), (444,0xcf812c094047023011001600a0038018008), (445,0xb7823809c02e00f003c014006), (446,0x49c0e406a0330190084022), (448,0xa003901a80cc06403001080800220108078038018), (449,0x4ac0e406a0330190084022), (450,0x4e40e406a0330190084022), (451,0x4f40e406a0330190084022), (452,0x1dac1fc07e), (453,0x4fc0e406a0330190084022), (454,0x5140e406a0330190084022), (455,0x51c0e406a0330190084022), (456,0x52c0e406a0330190084022), (457,0x5640e406a0330190084022), (458,0x5740e406a0330190084022), (459,0x57c0e406a0330190084022), (461,0x5a40e406a0330190084022), (462,0x5b40e406a0330190084022), (463,0x5bc0e406a0330190084022), (464,0x1c809c03a01b00d006502e0110078024010007402800c), (465,0x7202100e806c034019408802400a0030010005), (466,0x8c83900e806c0340194088024), (467,0xa083980ec06e034019c08c026), (468,0x9483900e806c0340194088024), (469,0x9683900e806c0340194088024), (470,0xa083900e806c0340194088024), (471,0xa483900e806c0340194088024), (472,0xa683900e806c0340194088024), (473,0xaa83900e806c0340194088024), (474,0xb083900e806c0340194088024), (475,0x7302180ec06e034019c08c02600b0038010007), (476,0x1cc08403b01b80d0067023011004c02400a0030010005), (477,0xa083a80f406e03601ac09402a), (478,0xe603b01b80d006702801180600260100038018008), (479,0x8c83980ec06e034019c08c026), (480,0x9483980ec06e034019c08c026), (481,0x9783980ec06e034019c08c026), (482,0xbe83980ec06e034019c08c026), (483,0xa483980ec06e034019c08c026), (484,0xa683980ec06e034019c08c026), (485,0xb083980ec06e034019c08c026), (486,0x49508003e81ec0f404001e80ec074), (491,0x57c0490210024004), (492,0x57c049022802400a), (497,0x5680450218014006), (500,0x2d4047023001c00c), (502,0x5a4084022009002800c004), (503,0x5b40b403a00f007002400a), (504,0x5dc0e406a0330190084022), (505,0xa083c80f407603a01cc0a4032), (506,0x1d408603d01b80d806b025011805402600b0038010007), (507,0xea03d01b80d806b028012806002a0100038018008), (508,0x8c83a80f406e03601ac09402a), (509,0x9483a80f406e03601ac09402a), (510,0x9683a80f406e03601ac09402a), (511,0x9783a80f406e03601ac09402a), (512,0xbf83680f405e02e016c0a404a), (513,0xbe83a80f406e03601ac09402a), (514,0xa483a80f406e03601ac09402a), (515,0xa683a80f406e03601ac09402a), (516,0xbe83900e806c0340194088024), (522,0x1dac1f807c), (523,0x2d4047022001c008), (524,0x31404b023811808800b0038018008), (526,0x1880b4c128014), (528,0x1880b4c12c016), (530,0x5b4084022009002800c004), (531,0xb6823009802c00e0034014004), (532,0xb6823809c02e00f003c014006), (533,0x5bc0b403a00f007002400a), (534,0x6040e406a0330190084022), (537,0xc4811c08c0440038018008), (543,0x24b11641d0068), (545,0x24c116c1d0068), (547,0x5bc084022009002800c004), (548,0xb7823009802c00e0034014004), (549,0xbb823809c02e00f003c014006), (550,0x5d40b403a00f007002400a), (551,0x3f41da06d), (556,0x24b11641bc05e), (557,0xb8821008802400a0030010005), (558,0xb8821808c02600b0038010007), (559,0x5c40a00300100038018008), (561,0xb882780bc03e010007c02c00e), (563,0x24d11741d0068), (565,0xb882e80f403e01e00ec06402a), (570,0xb883680f405e02e016c0a404a), (572,0xb883900e806c0340194088024), (573,0xb883980ec06e034019c08c026), (574,0xb883a80f406e03601ac09402a), (575,0x7903680f407603a01cc0bc05c02d8148094032), (576,0x8c83c80f407603a01cc0a4032), (577,0x9483c80f407603a01cc0a4032), (578,0x9683c80f407603a01cc0a4032), (579,0x9a83c80f407603a01cc0a4032), (580,0x9b83c80f407603a01cc0a4032), (581,0xbe83c80f407603a01cc0a4032), (582,0xa483c80f407603a01cc0a4032), (583,0xaa83c80f407603a01cc0a4032), (584,0xab83c80f407603a01cc0a4032), (585,0x5d4084022009002800c004), (586,0xb083c80f407603a01cc0a4032), (587,0xb883c80f407603a01cc0a4032), (593,0x7a82d40f2075), (597,0x93445b07403780d005e), (598,0x117c1d0068), (599,0x11804c01600ae04101b8080032008), (600,0x24d11741bc05e), (602,0x5dc084022009002800c004), (603,0xba823809c02e00f003c014006), (604,0x5dc0b403a00f007002400a), (607,0x12fc2000fa07b02000f4076), (609,0xb4811c00e), (612,0x5680450210014004), (614,0x5ec084022009002800c004), (615,0xbb823009802c00e0034014004), (616,0xc0823809c02e00f003c014006), (617,0x5ec0b403a00f007002400a), (619,0x264112048), (622,0x2c915a4124012), (623,0x1648114086042002800c004), (625,0x2e71694144022), (626,0x338191c184042), (628,0xe8470307503900d4064), (631,0x1c0c1d40e607201a80cc064), (634,0xe8470307303900cc064), (636,0xbc821008802400a0030010005), (637,0xbc821808c02600b0038010007), (638,0x5e40a00300100038018008), (640,0xbc82700b803c010007402800c), (641,0xbc82780bc03e010007c02c00e), (648,0x1890b5412c016), (649,0x6242d304b025002c014), (650,0xbc83680f405e02e016c0a404a), (652,0xbc83900e806c0340194088024), (653,0xbc83980ec06e034019c08c026), (655,0xbc83c80f407603a01cc0a4032), (656,0x1890b54128014), (657,0x6282d504b025002c014), (658,0x19c0c3c148024), (660,0xcd8140020), (662,0x19d0c44148024), (663,0x19c0c3c140020), (664,0x604084022009002800c004), (665,0xc0823009802c00e0034014004), (666,0x6040b403a00f007002400a), (668,0x67430f0520280048020), (670,0x19e0c4c148024), (671,0x19d0c44140020), (672,0x6783110520280048020), (673,0x8c02600b005702080dc032008), (675,0x19f0c54148024), (676,0x19e0c4c140020), (677,0x6bc337), (678,0x6c0339), (679,0xbe821008802400a0030010005), (680,0xbf821808c02600b0038010007), (681,0x5fc0a00300100038018008), (682,0x1b10ce415402a), (683,0xbe82700b803c010007402800c), (684,0xbf82780bc03e010007c02c00e), (685,0x1b00cdc14c026), (686,0xbf82e80f403e01e00ec06402a), (688,0x6c433b), (689,0x1b20cec15402a), (690,0xbf83a80f406e03601ac09402a), (691,0xbf83c80f407603a01cc0a4032), (692,0xc082800c00400108078038018), (693,0x11806b030c13005802080dc032008), (694,0x3c41d2069), (695,0x1b10ce414c026), (696,0x6c833d), (697,0x1b30cf415402a), (698,0x1b20cec14c026), (699,0x6cc33b0550298054026), (701,0x6cc33f), (703,0x1b30cf414c026), (704,0x6d033d0550298054026), (705,0x1b40cfc14c026), (706,0x710361), (707,0x1c40d7c160030), (708,0xbf821008802400a0030010005), (709,0xbf82700b803c010007402800c), (710,0x67032018e0a3), (711,0x714363), (712,0x808304102079), (713,0x54829c108027), (714,0x1c60d8c164032), (715,0x538210050027), (717,0x7f021810807e), (718,0x1c50d84160030), (719,0x7e021810807c), (720,0x4b8210030017), (721,0x71836105902c0064030), (722,0x718365), (723,0x1c70d94164032), (724,0x1c60d8c160030), (725,0x71c36305902c0064030), (726,0x71c367), (727,0x1c70d94160030), (728,0x72036505902c0064030), (729,0x720369), (730,0x1c80d9c160030), (732,0x1c90da4160030), (733,0x760389), (735,0x1d90e2417803c), (736,0x1d90e24170038), (738,0x45021810800b), (739,0x60828c132028), (740,0x74030c11a048), (741,0x6182d81500a7), (742,0x9402a00d004101b80bc052008), (743,0x7c830c162048), (744,0x76838905e02e0078038), (745,0x76838d), (746,0x1db0e3417803c), (747,0x1da0e2c170038), (748,0x76c38b05e02e0078038), (749,0x76c38f), (752,0x1dc0e3c17803c), (753,0x1db0e34170038), (754,0x77038d05e02e0078038), (755,0x770391), (757,0x1dd0e4417803c), (758,0x1dc0e3c170038), (760,0x77438f05e02e0078038), (762,0x774393), (763,0x1dd0e44170038), (764,0x7b43b3), (765,0x1ee0ecc188044), (768,0x1ed0ec417c03e), (772,0x7b83b5), (774,0x1ef0ed4188044), (775,0x7bc3b7), (776,0x1f00edc188044), (779,0x1ef0ed417c03e), (782,0x7c03b506202f808803e), (785,0x7c03b9), (789,0x1f10ee4188044), (790,0x1f00edc17c03e), (791,0x7c43b706202f808803e), (793,0x7c43bb), (796,0x1f20eec188044), (797,0x1f10ee417c03e), (798,0x7c83b906202f808803e), (800,0x2020f6c19404a), (801,0x8083dd), (802,0x2030f7419404a), (803,0x80c3df), (804,0x2040f7c19404a), (805,0x2030f7418c046), (806,0x8103e1), (807,0x2050f8419404a), (808,0x2040f7c18c046), (809,0x8143df0650318094046), (810,0x8143e3), (811,0x2060f8c19404a), (812,0x2050f8418c046), (813,0x8183e10650318094046), (814,0x8183e5), (815,0x2060f8c18c046), (816,0x81c3e30650318094046), (817,0x858405), (818,0x21710141a0050), (819,0x86040506903400a4050), (820,0x860409), (821,0x21910241a4052), (822,0x218101c1a0050), (823,0x86440706903400a4050), (824,0x86440b), (825,0x21a102c1a4052), (826,0x21910241a0050), (827,0x86840906903400a4050), (828,0x86840d), (829,0x21a102c1a0050), (830,0x86c40b06903400a4050), (831,0x86c40f), (832,0x21b10341a0050), (833,0x22c10bc1b805c), (834,0x8b042d06e03600b8058), (835,0x8b0431), (837,0x22d10c41b805c), (838,0x22c10bc1b0058), (839,0x8b4433), (840,0x22e10cc1b805c), (841,0x22d10c41b0058), (843,0x8b843106e03600b8058), (844,0x8b8435), (847,0x22f10d41b805c), (849,0x22e10cc1b0058), (850,0x8bc43306e03600b8058), (851,0x8bc437), (852,0x22f10d41b0058), (853,0x43506e03600b8058), (854,0x928459), (861,0x92c45b), (863,0x93045d), (864,0x24c116c1bc05e), (866,0x93445f), (867,0x97c497), (869,0x260125c1dc06e), (870,0x25f12541d806c), (872,0x26112641dc06e), (875,0x260125c1d806c), (876,0x98449707703b00dc06c), (877,0x98449b), (879,0x49907703b00dc06c), (880,0x26112641d806c), (881,0x4c108003e810007a), (883,0x27513041ec076), (884,0x12fc2000fa07a02000f4074), (886,0x9d44bf07b03d00ec074), (891,0x9d44c3), (898,0x130c1ec076), (899,0x27513041e8074), (901,0x4c107b03d00ec074), (903,0x57c0490218024006), (906,0xb2856904c0248030012), (908,0xb4857d), (909,0x11808003fc1e80e8070830c1820b803c0160082008), (911,0x2d315f413801c), (912,0xb78595), (913,0x2df165413c01e), (914,0x2de164c13801c), (915,0x2df165413801c), (919,0xb8059504f027003c01c), (920,0xb9c5a7), (925,0x2e8169c144022), (928,0xba05a5051027804401e), (929,0xbcc5bf), (931,0x2f316f4144022), (932,0xbd05bd0540288050022), (933,0xbd05c1), (934,0x2f416fc144022), (935,0xbd45bf0540288050022), (936,0x2f51704144022), (937,0xbec5cf), (938,0x2fc173c15802c), (939,0xbf05d1), (940,0x2fd174415802c), (941,0x2fc173c150028), (942,0xc205e9), (943,0x30917a415c02e), (944,0x308179c15802c), (945,0xc245eb), (947,0x30917a415802c), (949,0xc3c5f7), (950,0x31017dc168034), (952,0xc405f9), (953,0x31117e4168034), (954,0x31017dc15c02e), (955,0xc445fb), (956,0x31217ec168034), (962,0x31117e415c02e), (964,0xc74613), (965,0x31d1844168034), (966,0xc8c61f), (967,0x324187c17403a), (968,0xc90621), (969,0xc9461f05d02d8074036), (977,0xc94623), (979,0x326188c17403a), (980,0x325188416c036), (982,0xc9862105d02d8074036), (983,0xc98625), (987,0x327189417403a), (989,0x326188c16c036), (993,0xc9c62305d02d8074036), (994,0xce0649), (996,0x3391924184042), (997,0xce464b), (998,0x33a192c184042), (1000,0xce86490610300084040), (1001,0xce864d), (1002,0x33b1934184042), (1004,0xcec64b0610300084040), (1006,0x193c184042), (1007,0xcec64f), (1010,0x64d0610300084040), (1011,0xd34673), (1013,0x34e19cc19804c), (1016,0x34d19c4190048), (1020,0xd38675), (1021,0x34f19d419804c), (1023,0x34e19cc190048), (1025,0xd3c6730660320098048), (1026,0xd3c677), (1031,0x19dc19804c), (1032,0x34f19d4190048), (1038,0xd8469b), (1039,0x3621a6c1a8054), (1041,0xd8869d), (1043,0x3631a741a8054), (1044,0x3621a6c19c04e), (1048,0xd8c69f), (1049,0x1a7c1a8054), (1050,0x3631a7419c04e), (1051,0x3fc1fa0e806e030c1820be05c02c00c0028), (1052,0x3761b0c1b405a), (1053,0xdd86c5), (1055,0x3771b141b405a), (1056,0xb882600b0038010006402c008), (1057,0xddc6c306d03580b4056), (1058,0x1b1c1b405a), (1059,0xddc6c7), (1060,0x6c506d03580b4056), (1061,0x3771b141ac056), (1064,0xe286ed), (1065,0x38b1bb41c8064), (1066,0x39f1c541d406a), (1067,0x3a01c5c1d406a), (1068,0xe8071507503980d4066), (1069,0x3a01c5c1cc066), (1070,0xe8471707503980d4066), (1071,0x3a01c0c1c8064), (1072,0x3b51d041e4072), (1073,0xed473f07903c00e4070), (1074,0xed4743), (1075,0x74107903c00e4070), (1076,0x3b51d041e0070), (1077,0x1bbc1c0060), (1078,0x3811bb41c0060), (1082,0x19dc190048), (1083,0x1a7c19c04e), (1084,0x1b1c1ac056), (1085,0x2c915f4130018), (1086,0x2de169c13c01e), (1090,0x2f31744150028), (1091,0x30817ec15c02e), (1093,0x31d189416c036), (1094,0x1d0c1e0070), (1095,0x1d0c1e4072), (1096,0x130c1e8074), (1100,0x126c1d806c), (1102,0x117c1bc05e), (1105,0x10dc1b0058)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8505308005c12160e6b079183c84061a0df101af81e940e2e07e9012280f9404ba0a47007481ca4051a00c703108295c1d9e0ebd039f823ec0e7900e981f28291c048a0f41075483a9c0d9e06d3010a8417409cd00c7852380da406be0e5d000a83aa41d4e06f3037780a342006062103128388401d20eab01ae83e64018e014103f9c29240fdb060b07f34085607ca0a470122829841216001507a083aa41d4e06cf03698237420ba1271010a822ca0e2f044f0485800541d520ea7051b828cc1da20eff038b809f41f32014107f3821c411de08b9079e841620fd30a5f0742806ec002a01b5016b839740b86030d06f8811dc1cd60453053080d7c0f4a036f01b28005c12160ea90753828dc14660f23079081fa414ae084f08a981fb40fee117703948090c1fae07c707f48410413c6033283f4c297c1d0a01bb000a806d405ae0e5d02e180c341be2047707358114c14c2035f03d280dbc06ca0017048583dcc086a0437052581bbc08aa072901998278c0dc907a580ac822fa0dcb0ea9075381b3c0da60a4d07ef804fe027e12508199c2984148e0825019941156002a0a3705198433423920a55052d81f1c0f62087f047e8240c0fe6101a8218c06ec036a0e5d000a80b5c14be05c3074282984002e090b073583c8c1e4206e5001b8091407ca0a47035b80a5c08aa0333075f83b2c1da2062102188295c0ed3084f039e410c61d4e0ea9077f83e641dea070d072e8170c12160a37051983c941e420435021b810c4149606130527804ec2212103d052d821fc0ed2090303f4846e206670a61052381adc12160f23079081e9414ae033304278454c1d5e07ed03fb8188422ee02bc83d2c291c0d6e0e5d02e18242c002a0f41075483a9c086a043702188292c0dde0729036781b4c149a105d03128440c0c260eab052783e64026e0141081e80d7c14b6034f03fa81dbe10fe08fc8199c2984148e06b7048583c8c1e420a5704278454c0fda07f703f7845dc0e52028d047c81884116608af0755821bc0f490297872e82984002a0ea9075383c941e420461023b837c4069e030903a280cac066a0a5b043f81dbc214a078300f2c293400a3014107cc400de002a02d7052f83a141e4a0f2102288118408ee046f06f880d3c06120745019a80ccc006e032b052d821fc0efe076e801bc00541d520ea7079283c840422021300f280a5c219611c9052d821fc2246076903c183e6400a20037026c41d1614aa0f23079083c7c14ae104d08e241b96037601b5072e8005405ae0a5f02e183a1414c200170485839ac1d520ea70186837c406be0477022881154048a03e50523809741dfe0f9900a083f9c10e210a5095a821fc149e02c7052d4050602821054812ec298407ca0a47035b8091412160f41075483a9c04ba0eaf02efc18842206028d0394813860d9e0110812ec298407ca0a47035b809141216001507a083aa41d4e025d021a810dc08620a4b037781ca40d9e06d304698237420ba09030938808562206087f03a28085204bb0a61052381adc12160f2307908295c109e1153079d81fdc0fde117703948484c0dde06eb047c806cc115e0621010ac3aac0f4901bb80da82984002e090b052f800541d4e0a3707818287c1416025d012280f94148e06b700dd82864114a041b052481b4c20e206ef037582084036612190474818841c821095043883aac139205de80ddc298414be01b5012e80f94148e06b7012283c0c0b860e85000b8242c1cd6001507a083aa41d4e01bb0372811541436071b021a8292c0dde1071039483f7c0d9e0215082e81384220d021585008397405ae030900ef8281c04a202150131c098c04d70e1701254094604ca026b012880dc606e20356838dc3c8c1e4212e48372c2984148e06b7000a8282c14020e5d016b8242c1e820ea907538118408e60477023781c6c10e60871052681b9414aa08a50883820f41d860787882e8440a0dcb0015016b80c2403be02a301ab80a74042a02b1000f8296c23da0783051c409761e060a01000a80b5c14be05c307428005c12160e6b075483a9c04ba046f045d811440da60a1907ef8106c1149025d800a80b5c1e460f1f0866829541e6207b9039b83aec04ba080903be8464c061f11c9052d4097623da12e3040d406d614be0e8505308005c12160015075483a9c146e0a5d078180c3c036a024501f28291c0d6e025d00dd820dc0e1206e5037781bac03660621076783b0c1d56081704098043c1f3208f903c383904214a06070134c00840bbd025d8523829741e06090b02278229408360a490369841c40dde06eb0410806cc11d60621047a808ae1d9e081680ddc2984059a0f030485823041042025d0394823740e3501b5852e80b341e060a5f07428005c12160e6b075483a9c117a01bf00dd806d402a602210115809a4117e044f04528106c149206d3083881bbc0dd61003052782084033608eb04748400411ea116f040b8206401260ecf044d8482210430a37051981eac0f7a0fd680a9c2974059a0f030485800541d520ea700a981e541e6a08208134c2974059a0f03052f83a1412160015075483a9c0442026302378115c117e08c100cd84004086a0a4b0377841c40e520fdf036181b54021e0ec907988441c03be0e1700a88093604d2024c8460c3c0c002a0ea90753828dc146607ab03df81ee40f7a0fe907eb8077c20e2024b070b83f7a117f0015075483a9c0d7206b307cc8414c14990153852e80b341e06090b00a980052117b0a5d016683c0c14be0e85000b8242c1cd6001500bb8113c114a041b00ef829240da608bb010c808440f2a0f3508f68462c102908bb87818005c12160a5f0735800541d520ea70110811bc08a612c7021a8292c0dde072900ac81ae40d660f990526822d61cb210528452c29540f72121680bbc2974059a0f03052f83a1412160015075483a9c02ee045103ca83cd408de082188f680204102a07b903f083fa42002071d80ef816de03e602188187c298414ba02cd052f83a14002e0e6b075483a9c061d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa15018480d5c041e035f01b28106c0f4a0243010ac41c4149101bb800a80b2c1d4e0ea907cd83c0c1cba090b040381efc10421193019580d5c06be036503d2806d60dca07288074c294c12160015075483a9c146e0a33052e83c0c04ea0795079a80914104a11f908f68068c102a02e1040983e6c1f320ebd03f181ef41042014b072c80b4422ee0ee1039481acc0d4208bf05268293c0b9600b50928843dc1492135b05254031e14c2001704858297c002a0a37051983a14036a05c3016b839740376043102278031c240e1217020d80c2403be0a4906f881b4c06be08e9047581e9410de08730438822e4116e0fe3052684164004e0023084a84862018f043100dd806d41cba0015016b8297c0b86) (ReplayFast.packedGroup 0 0x3770ec300dd8206c220e))))
def a19 : List (Nat × Nat) := [(27,0x1fe0f907803801b80c304001b00d006102480c0040008), (40,0x11804c021810806102a810406a008), (99,0xff078030c1820b003c0124082008), (116,0x3fc1fa0f906183041600710300120082008), (159,0x9402a00d004101a80b4052008), (160,0x8c02600c205502080d4032008), (169,0x5201fe0fd07c830c1820680300140092008), (187,0xff07e83e41e00c306082000d80680300124060008), (218,0x25010007e830c1820be05c02c01500a00340104052008), (221,0x2000ff07e83e41e00e106c03401860c105802a014008e04482000e206803081600ae0550280104040008), (242,0x2300c305a026010c0840308154082008), (266,0x7e83841860c105f02e014002c), (277,0x4001c20de06e0280112060), (294,0x2980cc03781b00a004f026811001e00c), (296,0xcc04001bc0d806102e01600a004f026811c088020), (305,0xa483300d805c028013408802d), (308,0x6a02d013009504902100aa019), (309,0xa603300d805c028013408802d), (331,0xb884001fe0fd07403801b80c305482000f006102c0140082008), (391,0x14806b032018606802c014009e008), (409,0xff07e83801920c306082c014007803881bc0c20580280104050008), (440,0xa682000c205e02e01600a0020), (554,0x14808003fc1fa0f907703741900c305f01f80d0058028013c092008), (624,0x3f41c80c105e829410c084), (731,0x14803401600ae0500278124088008), (751,0x4001fe0fd07403901860c105c02c01520a00440218108028), (882,0x2500fd061830417a0a80340104052008), (907,0x11807f83f41f20dd06183041420710368184082008), (909,0xff077038418604e), (910,0x29006802c015c0aa0500278134092008), (930,0x5801fe0dc06182000c20580280138098020), (948,0x7f834019e0ca06302380de04e), (951,0x8003fc1f20ee06f035c17c07e), (963,0x3a01c80c305c02d01600ac0440218108028), (978,0x11807c830c1820b902c0104040008), (1014,0x15a0a90528218108034), (1017,0x30c1520a5043021006802c), (1040,0x3fc1fa0e106e830c1820bf), (1106,0xfd076038418604c), (1114,0x11804c01600aa04101c00d4032008), (1118,0x7f83e41e00c306082c01000680300124082008), (1119,0x11807c830c1820b902c00e0040008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3df075483a9c0e1210cd010c83cd40e2e081503ed81f8426b9072d80f9840020e2f0a5f07428005405be03df075483a9c0f2e077b07cc8296c03e610e309638293c08c2051d023284cd20e130015075483a9c0442050d011381b9609da10a3005483f9c0d62069507cc8293c0257012b002641b0e002a0ea907538278c0d6a06af086683e64149a0221045a41ae61e060a5f074280f7c12160ea90753806ec03361001031281ca40de606ef03758400c149e06b78049841420c4b0a5f07428005405be03df036a81b3c24360a4d02ffc1474214505df80638005405be0a5f01ef802d40b7a0ea907538291c08620159035a81abc1f320a4d072c814de003e04a7098a410e609fe04ea8218c291c1e060a5f07428031c002a02df01ef802d40b7a00170485839ac1d520ea700dd8066c2002025d037781bac051a10030527810d408a6051d015283fdc0c420a5b076780cc60fb608168152c3d041e86082f079a81cac1025025d87818242c1e820f43041b81ca4105e06c3036a83cd4021d01bb87818297c1d0a0015016f80f7c12160ea90753828dc146607ab03dc81ef410420fdb07f48094c036b1071052683f7c094e00e9820d84112016b0a5f0063816f4002e0e6b005a810c401d206250454822ac224d00e9806380054002e00b5015280b6408620e3107178383414520a5f02de8242c1cd60ea701ef8382c1c120a47051c810e40d6e0eff019881c240dd6028d052781884113e08a7044a823b40bfe08f502d08491414221240805ac297c018e05bd000b839ac002a01b50074806ec0486025d072e83a1c0a6e03e104f7802d4041e03650232837c408a20a13018481c5a041f090b0107414de14a60a47035b83abc0a6d01b5852f8031c0b7a001707358005407be0a03016f83a14117a0e5d050e802d40d7206f1052a81b940bbe09ef00da800dc0e2f0a23090b406d61cba090b000a828dc1466030d03e381ec41be20fd701b2806d20dcb0a55079183c7c1d8a0ed1037281cda0de3001501848433406de0df08372c3974002e0a5f073580054061a0df101af811dc0e2e0450835cc28741cba0a5f07428005405be05bd079183c7c1d9e0ec3035c837c414260309088241ae61d860ecf052f83a14140603df02de839ac002a0f23078f80dbc08ee10410228829541446073482efc005c14be00c702de80f7c117a0e85000a80b7c143a00b5072e8280c12160e6b075483a9c146e0a3302ef80c3408720df104eb80d7c06de0141082083f9c14aa06b3836781f1c0f620fd882efc291c002e0a5f0063816f407be08bd07428005405be0a1d005a839741452090b0735800dc06620a23038480a3411d2089f03104031e002e0a5f073583aa41d4e0a61006380a940b86043102ef818940d4306b9035b8189e1f320e0707cd4189604860a530152838c41c5e0e0d04858297c002a0ea9075383c841e3e05370703828e40f3e072d08e5848141e520fe9080080c240232047702288114c0836043505248292c0da61128829bc090c14a6090b05238209427960621014681ca40d9e053682efc031c1c1a0a61000b8242c14be0f41075483a9c1c160e090523828e40d6e0eff0312809140bbd062580638382414720eff05308382c148e06b7000b80a94002a02d702188297c0b860e3107178383412160e6b021c80cc40e1206eb01468293c0c42062703128226c0f060a5b0199811dc08a2044f0903823a20667001506f880ccc069d0625851c8005405ae0a6107a083aa41d4e05ff02fe816842482087f0458821bc10e60871052684174004e05dd030fc0c240c0701df07f14177614aa083d090b410e614720eff052381adc14be0015075483a9c146e0a33079183c84061a0df1023b8114408a605dd037781bac20060a4f021a810e414ae1153079d81fbc1fae124b02f7c3bac0c0505dd851c83bfc148e06b7048583d041d520ea7039481b3c0da608d307ef841740836061f052a81f040f6211770273817f40c060893077784804120104e7836782934002a00270273410c6054a0e0d019d8291c0d6e0431000a8282c1e06090b0754828dc1472079b02fe847b40bfe09c905078273409ce0729037881bac0bdd04e78753828dc0daa06cf02ee40a961c1a0a5d019d8291c0d6e02a50218c3824067d02a5852e83c0c12160ea90753828dc1472079b02fe817fc0b4202a5086f81f5c0fc607db08bb817bc07cb06eb039440a961e06090b000a83a9c146e0a3303d581ed40f7a0fdb02ee8009c149900f783ce80b3423ae0a528063c2984002e0a5f000a8031c14a600e902e1839741d0e01bb012e803dc048a112703bf81e7c14b602a501af837c406d3034f081680cce0612032b03a240a961d4e0ea907cc82984002a02c700a08293c1fce0871095a403de14c200c701218297c002e01bb012e803a41d0e05c3005a803da04870a53076583b440346073309e5402d61cba0015075483a9c02b20711035981adc117e0a4d09a383e6c016a035f0928837c41492030907f68295201ef02a5052f8005c14c200c700dd8097401d20e87072e8170c12160015075483a9c066206f3037781bac051a1003052780ccc1f360243004980d9401ee116f06f880c240e890333872e8294c14c20ea90753820941d5e1127081c818842796079f052d804e41e520f99081e8400206630a5f07438242c002a0729036a8486c08ee0df101a780c24242e0745046880cac066a0331052d80b6e10fe09008152c297c002e0a610063806ec04ba00e90743839740b860a530485839ac002a0ea9075380c341be2035f01b2811dc0f4a0451022981c5c066602a503948090c0dde082507578400c279604350165c3ca414ad02a5852983aa41d4e06d3037283f7c104a0eaf020d80dcc14a9025d807483a1c1cba05c305298242c002a0ea9075383c841e3e07a1016d80a9422260a39008c80914104a0eff035c80d941f36020f8121806d203770a5f000b803a41d0e0e5d02e18294c121600150781809d40f2a0f35050b8209423da01a3016583af40375) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x621088180a341f42105c82efc3c0c12160a5f022984b1c24360435036a844a41495026587818031c002a02df052f80f7c016a05bd000b8242c1cd605df00a681ae40e220265036181dfc0e2e0e59051c81ac4149a10a30286843340f3b0f3503c1c1e5c1025077f852f83a14002a02df01ef82954114a110707988113c1d660451008781474117204eb039ec127c0e6704a9047641b0e029a0015075483a9c0d6a06af07cc829341cb2050f88518007c26250265852f839ac002e00c702de802d40bbe06b900a683a14002a02df01ef8242c1d520ea703df81ee41fd201df036181c5c1c5a0e59051c81ac4149a10a302868143c0a3a021901278114c04ca12c6838bc005403be0f03052f83a1405be) (ReplayFast.packedGroup 1 0xd730f0307428005405be05bd000b839ac037605df0232811bc219a110702ee83b0c0c4209eb01074188612160f41075483a9c148e))))
def a20 : List (Nat × Nat) := [(90,0x3fc1f20f00618304160041), (99,0x3fc1e00c306082c00f0041), (116,0xf807802000f207403881a00b005002680e006002d), (123,0x1fe0f9070830c152059), (149,0x23009803b81600700370138080032008), (218,0x1fa0f807803841860c105f02e01680a0043021010007903881a00b00550280134070030), (221,0x1fe0fd07c03c01c20dd06183041700b004001e4092030), (263,0x12807f83f41860c105c02c01500a00340104052008), (289,0x7c830c142048), (302,0x1fe0fd07c03c01c20dc061830417c0b805801a00c0028), (306,0x1fe0f0070830c1820b00300124082008), (338,0x4001f00f007483841b80c305001a00c0049), (357,0x68832418604e), (365,0x8003fc1f40f906f035c17c07e), (408,0x8003fc1c20dc06b8340140060), (409,0x5801fe0e006e030c10006102c015c0a0020), (436,0x16007f83f41c00c304001840ba05802b81540a0020), (498,0x8003fc1820bc05c02dc1600a0), (536,0x3fc1e00e106183041700b00300124082028), (540,0x8c83e010007903a01a00b0038), (627,0x1fa0d4061830417a095), (647,0xf804c02000f206802c01540700350148080032008), (667,0x7c026010007903401600aa03801a8080032008), (750,0xfd06e030c15a04c), (751,0x2e00ff07e83c01c20dc06183041700b004001a00a0030), (759,0x6e82e014009d04c8258110018), (767,0x17107c02000f206802c015406a029), (769,0xe006a02000e806102e01600aa0500268124040014), (783,0x70035010007403081600aa0500268124040014), (784,0x3fc1fa0e806183041700b00560280110028), (786,0x1fe0fd07c03c01b80c306082f41700a004001e4092029), (787,0xa804c0218108009), (848,0x1f20c105c8218108009), (857,0x8003fc1fa0dd06683041700b5058028012408a), (859,0x7802b8100071034014009e03e01b80c005e029), (860,0xff07c03c01d00e1064030c1820b805801e40e20680308124082008), (882,0xbc04a02300f806183041720a8043021010007903401600aa03801800a4040008), (888,0x70032018608003401840b00500268124040008), (900,0x5241f00c306082e415008003c81a00b003801800a4040008), (918,0x19c086042015c092047), (921,0x10007e83e81b80bc03e01e40ea055), (926,0x8003f41f40dc05e01e40ea055), (959,0x10007f83f41f00f007083701860bc05002000f20600260124070030), (961,0x8003841b80d00648280132060), (974,0x4001c20dc0648280132060)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5df031083acc0a3a082f00dd813ac093e04a70254809761fce06cf08d583f6a037702d903cc8204a036b0f03000b8031c052a00210718802d414be05bd0485839ac002a0ea90753828fc03760a53094c83cd405ca077b052d806d4101a05df028e813b409d610690253840dc0e5101b5878183aa41d4e0a3f0170806d40bbe025d028e8084620d204ec80dac3c0c12160a5f000a83aa41d4e0a37051981ef410420fdb00da406ee002e00c7014a800841c6200b5052f816f41cd60015051e83c9c14620a35016f838141bfe01bb02188077c0bbe0a0101848281c0a3a046f084c813b409d6021702058104c09360093874b83dda004300b5052f8031c0b7a0017000a83aa41d4e0a37079083c7c147e009305298008402b20211089e847ac07c202e5052381ad40d5e0eaf07cc82934216a0373072c8007c1c760f3507f48012c1f4e030901af837c204230159052f816f41cd6001507a083aa41d4e0f43051b828fc04220fa7016c839741d0e06c3041681ae41be2102d0184829540da603728108c056414a60a5f02de800541d520ea7094c80b940ef60797052d83e641cb210e3052781a740d2a0f9b028782932004300930529802d4018e001704858297c1e420f1f0010844f407c20a470757842d4041f1117076880a3420de06208010c005c018e0295051b83aa4147e0ea7010883e9c1cba0093005a8297c0b7a0e6b07a083d0c1e460f1f010783b141d960ed1077f84f2c0042082c8107c005c018e0295052f828dc1d520a3f0753808441f4e0e87072e8024c14a600b502de839ac041e0a5507978084c04ce06d302ce814240a9a052f01ea4083e05320017006380a5414be0a370754828fc1d4e021107d383a1c1cba0015016c802d40b7a090b073580c241be2051701b2811dc214604eb0107811441fce049f04f68279c13ca044f020d81b3c11d208ef052483cf4255a0eeb03e740a66002e00c7014a828dc1d520a3f0753808441f4e0e5d005a8297c0b7a0e6b079183c7c148e0299076283b441dfe0021837783a9c1d520f99052f828dc147e0fa707438005405b2030906f880d7c0a2e0477082a8012c09d6045107f3800840952041b00d240a6601260a53052383abc0a1203d5000b8031c052a0a370754828fc1d4e021107d383974016a0a5f02de839ac0a5e026502a6829540b3a0f2f013340a561216013d0149c094c04db06eb05274099e14aa0a5f051b83aa4147e0ea707d383a1c002a02d904858131c0dee06db036281a9c1e460f25079083c7c0bae0213090b81cdc089e0e1902288117c0a3a04770275837c4069e0745014a80a4c04da02670306819f40ca50213800a828dc1d520a3f075383e9c05b2090b051980c340f6207c706f883f6c0a2e02128132c291c14be0a370754828fc1d4e0fa7074383974018e0015016c802d40b7a00170485839ac06120df1028b811dc08a2041b01324084601260a53005a8297c018e05bd000b800541d520ea7079083c7c25320f03079a80b940ef60797052d83e64029e0e59016783a9c1d520f9904858005421c60a4f037581ca40d9e053705264024e016a0a5f0063816f4002e0e6b000a83aa41d4e0a37051f80f7c05be0e85010883e9c1cba009300ac81b0c1f36029b035c837c4205a121702278114408c2051d0851813ac1fce0299035881b9600960f98835cc3a9c1d520f9b000a80d7c0a2e0365037240a6e146e0ea9051f83a9c1f4e0a5f07428005405be03df018481ae41be206b1028b8428c14990093851b83aa4147e0ea7010883e9c1cba00b5052f8031c0b7a0017073583c8c1e3e029b00a68024c1d8a0ed1077f81ae40ddf0a550312c1cd408d30739039b4024e05360a370754828fc1d4e021107d38397414be0e8500638005405be03df005a816f4002e090b073581c340c4a0729037981bbc0dd6100305278024c0e22121702278114408ee046908b781d120e230a370754828fc1d4e0fa7072e80054061206f106f88278c06ca020e8386c031c0536014d051b83aa4147e0ea7010883e9c1cba0a5f07428005405be03df005a816f4002e090b0735828cc061a0df1028b80d9408ee10a302758083c08a20fe7024f827b413c6044f0367823bc0de20729079e82954066b07c707eb40a6e146e0ea9051f83a9c04220fa7072e802d414be00c702de8005c12160e6b079183c7c05360335076283b441dfe070d0129844140d730ea7075483e64146e0a3f07d38297c1d0a0015016f80f7c147a0f270518828d4061201df06f880d7c0a2e036f023b8012c009a04ed02758086408a6109d000e83a54094a049b083e40cd605360a370754828fc1d4e021107d38397414be0e8500638005405be03df005a816f4002e0e6b07a083d0c0d72121702ee8113c08a2051d023b80d3c06660745019a8296c0da60621041781cac248a1047044481c26027a0a4e8369c29541e460f1f0767843fa0d730a370754828fc1d4e021107d38397414be0e8500638005405be03df005a816f4002e0e6b0184837c40a2e0477035c8114205370a370754828fc1d4e021107d38397414be0e8500638005405be03df005a816f4002e090b0735828f41e4e0a31051a80c341be2035f028b80dbc08ee04510229842740da60eff038683e6404a6004b0026813b409d6001d074a812940936029b07bb837dc043106d3800a80b7c146e0ea9051f83a9c1f4e0e5d02de83a14061a0df1028b80f7c12160a33035c829540f8e07b107eb83f6c04a60212835cc291c146e0ea9051f83a9c1f4e0e5d07428005405be03df02de8242c0de2041b075780996149206d3039481bac051a0a4f07d8804f4042710a105264084614be0e8500638005405be03df005a816f4002e0e6b075483a9c1e460f1f013283974140206b900ac81b0c1f36070908668084404260a55045283cc40f72044f039b811441c32051d023b8117c09d60745013681b56052a03568361c0564002a0ea9075381ad40d5e0f9905268129c08720140835cc3d0c1e820a5f006380f7c016a02650500820bc0d71) (ReplayFast.packedGroup 2 0xe6b051e83c9c14620a35013280c241dfe0fb506f883e640a2e04770700837ec053704eb022984274094a049b014cc3a541eed01b58010802d4036a0e0b07038294c2532026783cb828e2036b0f03000b8031c052a0021071883834016a0a5f02de8242c1cd6001507a083aa41d4e0f43051b828cc1e460f1f00da82954114a0f3103dc820f40e6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x44f031081144105e051d0797813ac0e6e049f0253812a41d66025c8132c031c002a0a370754828fc1d4e01b507d380b64002e02950010838c41c5e0e0d005a8297c0b7a) (ReplayFast.packedGroup 0 0x21381098485c0bba))))
def a21 : List (Nat × Nat) := [(16,0x3fc1e00c306082c0082008), (73,0x1dc0e406a032011c084022009002800c004), (218,0xff07803841860c105c02c00d0041), (221,0x10007083701a00c905001e40b2055), (263,0x4001fe0fd07403441860c105c02c0110028), (264,0x17807c030417e0a2043021010007903401600ae038), (265,0x10007f83f41f00f007303901c00cd06503101860c105c02c0140092045022010c08404001e40e206802c01540a004c01c00c0050020), (306,0x1fe0f006183041700b00340134082028), (307,0xe106c8324186018), (310,0xff061830417e036), (329,0x2000ff07e830c1820b805801e4072036), (330,0xff07e830c1820b805801e4082039), (332,0x1dc0e406f0350190084022009002800c004), (333,0xbc05c01f00f004001e40ee07103401600aa05002100e0060022009002800c004), (410,0xff07e83741b40cd06082fc12408a), (564,0x7e83b41a00cd065031011804c), (786,0x3f41a00cd065031011804c), (873,0x6e030c11204c), (874,0x2c008003a81840bc05802a814008a020), (882,0x11804c021810805801c0080028008), (887,0x3f41a00ca062030c11804c), (900,0xc305b01e4082039)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4b0524810dc121e002700b7805c4036a07e3075b823f4042f063f04408172a029b0309001ac0cac06ad001f80a18243c002a0a3d0793828c4146a0f230239811c408ee046f000f838ac06760a47007b809c414a60e090702837fc03be0a39011b8085c1e02079b00f98295c0fc20f2b040d820540f7e07b901ab8093c029a0327074d808ca003f046f02308050c121e0015075483a9c037e0f9b00e48294c0f2a11fd07cc8052c05a2004d0025800d4003e0a4f07f38083e110201fb8438822c20393046f023b8050c121e0015051e83c9c14620a35079183c8403be02cd08668086423de079500f9807ec14ae07e1039f83afc1c460eb9040d8205408be01b503df80d5c038b0e11070a83914065e03270849406fe002a00f701388053e219a0a5280a1c296c0efa11ec809ec297c1d020e6b016680054148e02710866811bc08a612c7021a8292c08a2041b0524806240072044f08f98089c0a1a022f000b83aa41d4e0023009b806fc027a014300a78293c1fce0a39030983aac1f6101bf821a8292c1492090f0735828dc146601c300e081c0c0dba01710474823ac114204b3044f822dc21be04f703f1847a41dc20a4f077e84eec10260ecf088b404de086a0a4b0524810dc121e0015075483a9c004e016f00b8806d40fc60ef7047e8220411060897052782054027a0ec9027b818d4094e07ec8011c0b3400720a5f07408243c002e0e6b000a84334045e046f02288114c23e612c702278062408360437021a8292414960023009d804b4149e0881030981bec11fa0689031f81f8c0fb612e7075f83b040f3608128096c3aa41d4e012d009b807141fce06dd00d4c21c411d1013b821a8292c14920437048783aa41d4e00270012805bc02e201b503f183bdc11fa0815044081e6c149e013b07cc405be0d9208d300da8037e0fc608fe8012c243c1d820ec904058200400490027837c81c0403690025831f823fc11a608cb031a8186c11590023852f83a041cd602cd000a8433408de04530963810d414960451020d82924086e042f0209806240072044f08f984274055e022f00ef8243c002e0a3d0793828c4146a01c300e081c0c1cda06dd00b88008c060e0315018b8092411d201510437821cc10e20e1d072882934212601910843800940352029f006f80a2423d90023852481b7414960703048780054146e0a3300b7805dc036a08e90475821bc10e60871045b80a74149a0ee100138008c1dfa01b987588181a036b0a3705198065e0f56019383de83b8202ef090f03f183bdc11fa08150440808c4149d0171821a8292c14921293031483aec0c6d016f852481b741cda0a4b03818243c14be0e6b000a828f41e4e0a31051a83b041d92063f031a8184c0c36060b052782934032e00df00b7847b4115a086f043980a8c02db028700b5c0a24210d0039852f83a04002e0e6b053180654031204510239811c408ee046f001c80cec148e033f00a6c0cec148e00f70717838341c56090f000a8382403be0a39012583c040d7a079b02fe83cc423da11d7010b807cc14ae07e1040d820540f66035704e5802a6056202a0801cc119408c2046d000a83aa41d4e014d0529809d40f2a082508f6847f41f360f99072c8052c05a201c300e0802a4009a0171001a800e41fce0a4f034d8056611020153837f81a240c2a129680a6c11bc08ee046d048780054147a0f27075483a9c14620a3500ef80b34219a0219079a81e5423da01f300fd8295c0e3607e104268464c20060ebf0711820541cba0357022f80cbc064e0e11070a8424c009f016b0010c064c03890017852f839ac002a0f4507a083aa41d4e0f43000b8242c00420ed3076383c2423620713078683f7c1f36012907408106c1c2e004f0530820b40b7a014d08d7811441c1601df016f8147408e2046f027584334093e04a904fd83fe4049609ff04744013e14be0017001083b4c1d8e0129074083aa41d4e0f0907ef846c41cd60015051b828fc0b9e004f07d38170c1cba02d70093404a61e460f1f03774049e146e0ea9051f83a9c1f4e0a5f000a8106c061204510063c11dc1be1004f852f800840b9e0e85075383aa41e1a0f9b070583c1420060f0907ef846c41d8e0ed3000b839ac018e041b070b8013c037201bf02e18054c022f0229023780544019700cb0071c038c08ad00c7879183c7c14aa00b583dc81cda009f002102e780b3414be0e85075383aa41e1a0f9b070583c241fbe11b1000b839ac002a041b00ef805dc08a2030905008281c21310021800b8297c1cd60015051e83c9c1d520ea70518828d4146e0a3f0063816f4016a00210706838bc1c6201b500ac8083c227a11eb01ef80f4c07c213cb01b980b9414a60a4707f483cd40d6a06af034e83e9c1f320a4d052780c241c020dfb02538007c1be2008b01b680d7c0a2e036b0027813c40252012700e48045c02da11608107c3834002a0f41075483a9c1e860a37051f8083c1f4e026507cd820b41c160dfd070180dcc04ba0267818483fa204cb0015051b83aa4147e0ea7010783e9c05b20e31052f81ad40d5e0f990526838041bf604a7012e813ac205a0309028e8485c0427044f02284083e1e820ea9075383d0c041e0f9b04168382c1c0e112701338294a041f0e2f000a83aa41d4e06b5035781a741f320a4d052780b8c1c1204a7000f8294c253204eb03bd813fc14b600350027406d600420e0d005a8031c002e090b052f806d4227a03df01f08083c279501b5800b8031c052a00210718838bc016a0a5f02de839ac002a0ea90753828dc147e01b507d380b6404260e0b06fe8381c1c060a53051c80974205a0309090b82954089e1205022881e0408ee0333052d40976002a0a370754828fc1d4e0fa7016c838c41c5e0a5f051e83c9c14620a3507da837c40a2e0477014d4084e036a0017006380a5400420e31071783834016a0a5f02de839ac1e460f1f01328295404260ec507688189204270a55000a828dc1d520a3f075383e9c05b2090b052f83d041e860a33079183c7c0425) (ReplayFast.packedGroup 3 0x660382004d0025805041cda06dd0019800740032013980c58061200470a5f0740839ac0072001f022984b1c086a0a4b02288106c1492044f08f98050c121e0015051b828cc03be02cd00f98086406de014d001183cd40f2a02710113842b4102610df075f83bf40fae0031877081be425250023800a8050c14be0e810735800e4003e12c701668077c03e6021901b780534027a022101178114c086a0a4b02288106c0312044f08f98005c147a0f41079383aa41d4e0a3107a1828d40046082b0113804e40f360f9900a580134009601c300e0808c400660031000e81c0c1cda13c4809cc243c24fe08ad04578437c149e08710479804e4149a135704754089e086a))
def a22 : List (Nat × Nat) := [(11,0xff078030c182041), (12,0xa004601fa0c0056826010007c03081600ae055021010407e03801800b004402000c8048014008), (15,0x5c41fe0fd07c83841860b804001e00d00500268104060020), (16,0x140060020008203c01d80c005e020), (17,0x3fc1f20f0070830c1700b004001e00d004d0248104040008), (18,0x1fe0fd07c83b81d80e106e834417c0b805802bc15a0a903f01e005c02c), (19,0x3fc1fa0e106e830c17e0af), (24,0x1fe0da06182c015e0ad04f027012408e04501c40de04f), (26,0x16004001840b805802b814009e020), (28,0x1fe0fc07c83c01c20c304001a009a041), (39,0x14006002000fa04101d80c005e020), (84,0x2a80d402f81700b005702a811c088014), (90,0x7e83841a00cd065031011804c), (99,0xb8838018608002e01600a0020), (101,0x2e012c07802b00e206c034014007803001780b401e00c), (111,0x8003fc1f40ee07082f813e07e), (113,0x2e00f003881b00d005001800bc05600f), (139,0x2920f005601c40d806802800f006002f0168080018008), (147,0x3c01c00c304001a00b005002680c005a020), (148,0xfd068030c11804c), (150,0xa004001fa0f907603701860c005682000f804101c80dc060020), (155,0x17807f83f41f20ec07083741860b005482000fc07903881bc0d006002c013c08202c), (156,0xbc03e010807a03a01a00b004401c009002800c004), (157,0x3fc1fa0f907603841ba0c305c02c015207e03c01c40de060027810407202c), (158,0x7f83e41e00e106182e0160080034018009a04902080a0040008), (161,0xff07c8384186056), (166,0x2c008003081600ae055028013c09a020), (167,0xa4032018606802c015409a008), (169,0x1fe0f606182e016e0a804b00fc06c027), (172,0x1fe0f906182e016e0a804b00fc06c027), (181,0xd406603201680ae055029810807402200f007002400a), (182,0x6a03301900ae055029810807402200f007002400a), (183,0x4001fe0fd07703841ba0c305f02f415a07e), (184,0x1d80c305f02f01760b003881bc09e02c), (187,0xff07c83c01dc0e106803201860be04f82000fc0680300104070008), (201,0x7e83841ba0da05d027812408a), (203,0x3f41c20dd05d027812408a), (212,0x8003f41f20ec06e02f016a07c), (218,0x1fa0e106e830c17409e), (220,0x3701780ad050027412801c), (223,0x14807f83e41c20c305481a009a008), (226,0x2ec0c205f02b81340840220090034014006), (228,0x2e20ff07e83e41c20c304001a00a004d02480c0040008), (253,0x8003f41f20f606c02e016a078), (263,0x10007f83f41f20d805c02dc16a078), (265,0x17007e83c01da08003881a00a0030), (267,0x3fc1f20f7077030c17c0b005782a011c02e), (275,0x1fe0fd07c83b01c20dd06182c015007e03881bc09e02c), (307,0x19808604201840ba055)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x330243079a81e5404e211fd07cd8089c1f32081300a580b44029a036d01af800640385
def a23 : List (Nat × Nat) := [(12,0x10007f83f41f20ec07083241860c005802b410c08404001f80f8071037815c0aa050027813409004202080c00580220100048014008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2563 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2563 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2563 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2563 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2563 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2563 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2563 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2563 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2563 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2563 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2563 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2563 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2563 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2563 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2563 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2563 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2563 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2563 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2563 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2563 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2563 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2563 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2563 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2563 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2563 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2563 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2563 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2563 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2563 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2563 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2563 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2563 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2563 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2563 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2563 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2563 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2563 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2563 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2563 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2563 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2563 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2563 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2563 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2563 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2563 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2563 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2563 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2563 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2563 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2563 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2563 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2563 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2563 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2563 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2563 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2563 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2563 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2563 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2563 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2563 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2563 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2563 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2563 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2563 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2563 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2563 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2563 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2563 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2563 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2563 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2563 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2563 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2563 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2563 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2563 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2563 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2563 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2563 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2563 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2563 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2563 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2563 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2563 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2563 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2563 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2563 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2563 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2563 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2563 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2563 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2563 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2563 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2563 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2563 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2563 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2563 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2563 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2563 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2563 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2563 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2563 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2563 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2563 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2563 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2563 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2563 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2563 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2563 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2563 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2563 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2563 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2563 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2563 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2563 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2563 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2563 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2563 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2563 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2563 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2563 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2563 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2563 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2563 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2563 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2563 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2563 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2563 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2563 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2563 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2563 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2563 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2563 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2563 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2563 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2563 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2563 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2563 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2563 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2563 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2563 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2563 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 37, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2563 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9061) : outRef i%2≠0 → outRef i/2<2563 ∧ newAt (outRef i/2)=i := by
  by_cases he0_71 : i<4544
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
    · by_cases he35_53 : i<3392
      · by_cases he35_44 : i<2816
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
              · by_cases he42_43 : i<2752
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
        · by_cases he44_48 : i<3072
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
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
      · by_cases he53_62 : i<3968
        · by_cases he53_57 : i<3648
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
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
          · by_cases he57_59 : i<3776
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
            · by_cases he59_60 : i<3840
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
        · by_cases he62_66 : i<4224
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
  · by_cases he71_106 : i<6784
    · by_cases he71_88 : i<5632
      · by_cases he71_79 : i<5056
        · by_cases he71_75 : i<4800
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
        · by_cases he79_83 : i<5312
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
              · by_cases he86_87 : i<5568
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
      · by_cases he88_97 : i<6208
        · by_cases he88_92 : i<5888
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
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
        · by_cases he97_101 : i<6464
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
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
    · by_cases he106_124 : i<7936
      · by_cases he106_115 : i<7360
        · by_cases he106_110 : i<7040
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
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
        · by_cases he115_119 : i<7616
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
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
      · by_cases he124_133 : i<8512
        · by_cases he124_128 : i<8192
          · by_cases he124_126 : i<8064
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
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
        · by_cases he133_137 : i<8768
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
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9061 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9061 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9061 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9061 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9061 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9061 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9061 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9061 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9061 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9061 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9061 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9061 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9061 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9061 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9061 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9061 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9061 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9061 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9061 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9061 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9061 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9061 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9061 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9061 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9061 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9061 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9061 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9061 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9061 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<9061 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<9061 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<9061 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<9061 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<9061 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<9061 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<9061 → wantedMask (newAt (2240+i.val))=get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<9061 → wantedMask (newAt (2304+i.val))=get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<9061 → wantedMask (newAt (2368+i.val))=get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<9061 → wantedMask (newAt (2432+i.val))=get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<9061 → wantedMask (newAt (2496+i.val))=get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 3, newAt (2560+i.val)<9061 → wantedMask (newAt (2560+i.val))=get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2563) : newAt i<9061 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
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
          · by_cases he3_4 : i<256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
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
          · by_cases he18_19 : i<1216
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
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
          · by_cases he23_24 : i<1536
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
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
          · by_cases he28_29 : i<1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_39 : i<2496
          · have h := newPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
