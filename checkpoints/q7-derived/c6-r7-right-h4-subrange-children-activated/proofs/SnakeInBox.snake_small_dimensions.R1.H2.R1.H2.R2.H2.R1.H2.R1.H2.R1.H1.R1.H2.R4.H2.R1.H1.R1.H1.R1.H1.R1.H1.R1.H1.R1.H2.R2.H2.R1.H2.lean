import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xdc4d3a1fc1dd834c42dd0b7cd3434ccd3278bddbf09dc2920a05e2e76f82190839dd606f41be76f5d3e04bc1301eb813205101381f4c7c321f00c421a80be216485802f48511f9005a1f3c7ce015c0561f1c26607bdd0d75ec0f003cc0f504280b710140b10124355742c06f0270036 else (if page < 2 then 0x319ceb03ab86ea3138ea83f24fc237b46b92d90fc61af4b7537a4de82d8cde23e28de1377058425e4ea7167459c264c5163a8859b3724dc716089773719e3177043de0f7c3e90f943e13acc87a21ccd45351042f21c88783a85e5678c0dea37643320c943270cb07f61fd0dda1fcc7f1 else 0x96825946342584615dde070d2f44bcdec479ade3377112af057c1600584168058d2b0460917f47451ce45cd17247200ce03300cb47240ca470d1c27771d1500b402f019406345dde977a2de5978c9dc3760c70f1c48cd91c8071a1c54d191db10281db8fbe40aceb41bacc50313c6ee)) else (if page < 4 then 0x77855cc1a8c6c71b346c64e19384778157d127449456006014ab45ff4a8464e54c12a07c45f067bc1ec87a71e907979e37772152c0fac3ef0fb83ed113445b7925ddf74602e351d1eee7b19e6d78d5dc6503829c46cc29d0a782ac0a942cf47802cc4c111d578d1dc5088823008a425f else (if page < 5 then 0x4e5cbac5c24bcd4e753964e689f627d0a484b209f35b38a464b1c9f14b0c9f24b192c575288421ee9f1c778dd1c7cb1f087bc5eca7a75e9179c1e5f78e5e0377c9dca762474550f47491d687541d307751de157a55f077357115c3580d41054fd3fe4ff56001be940d502d53c54e93fc else 0x3bed5493ba8f073bacf0538ece3a391ce4339097a87d65f567d29f2d7c55f0c7bd5ece7a79e9279cde6278f5e0477d1dce7631d4c74d8cf050f8cf23420cfe33e0d1f5b14d207a117392fd8c9c32f5425326cc9732c141a3260cbb508cc9a5cdccb750854195ab941c7d40b194e90bad))) else (if page < 9 then (if page < 7 then 0x40e173f5815045583173a7dd5f6c7d35f0e7be1ed17a85e957901dd156e4fb23ebcfad3e98fab3f8cfe03f68fe75c3df547c85de93e08f8356d984d3e5d5b55bc57af7dadf4c7cbdf0d7bdded07a81e9478fddd07634f2855b8f3d3cecf2a3cdcf303d755865b5d58b3bb4ee83c20eec else (if page < 8 then 0x1a686941a2d9511a4c68c654d9e865419e70fcc3f411ada196855a1467c99f50f5d9f067b02af08d81704459677442d682443d78f44856705a15112449167344bd67d5e2911459d513159fd78c44d56835e4182a7dddf767db5f4e7cc5ef97b49ea27a59e417749016404d0114041610 else 0x68059fe6758d2b34b4d83306cc2c3070c22307ccd667319c93341ae66720cd26c49ae16b80b282ca4b342cc0be066d19b16b319b066cdb0f66c9ac76b18afd2becafa6c2d94a23bc91623c48f223f88f52989abd21188ab6b607bd20b882b6afc6e065184b413604b913244be1a6c68e)) else (if page < 11 then (if page < 10 then 0x69f50546cf1a78415db8769e9b384165b3a6e14fb93ed8ff93ff1a633fd5b273fe1b756981b236c99b223fe9ba46c95b733dd1a423dcda486bf1a416915af968fdb716911af8691da406e0da466be9a436bddb813a50f143c68f10688cf203c4da293c65aec3c44f1f369dad267f1ad1 else 0x720dc4072095735651a506929c1e693dc80707559c6939a10549551454555615581a347215c8171f94bb529d4a852a5a0e71fdc57713d9bf4f5d3d84f6543c67513684d3934f4d4594c495923c48f52eb6a3d090428909a426509542491424521bb04065a794161b396cedb86416d050) else (if page < 12 then 0x5b016be5ae56ba5b796e16c05b005b91b06709da94593d65a59596525945aa15a51aa35a35c615a296955a39c625a45aa072716936a89caf71815f357dd5f66a0561f715561d7245c51585d6226a1561b6a01c565879a827249c52729dc5472415bd57b5a696995c4257b1a687211c41 else 0x6e4982760898216075820607db9860e9b9c60f9cdd6e6983b7379b9f7371cfc5f717d85f657f56e317f05fd1b8b5fe9b9172617b96de97d06de5c8a6d217845e097805df977b5e6579d5e79c65736172e5cad7445d2174c6d057475d2db405d45b4671716fd5bf16f96cad7296cc5c4b)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x7e6df9c63418cd63558d96f298d66369bcb6375bce7301bcc6379bcf73058e06f45cf26f35bd07309bd27311cf36f4dcc573d1d0362c58b062bd8ae6efd8c26f01bc372e5bc46321bc672f1888621d8866215bb2625989d6ed989c72cdbb46ee5cb673f98456105853615d8566eb5cad else (if page < 15 then 0x73b173173996ff735d6c272fd66572dd5fa72b95c17265577722d52b5301c6a71313f370ed36a70a9c156ff1be16f250a76ef50206ebcfbc6e4cf466e01b6c6d5cd2f6cccc316c70b476c28a776bc491a6b5c84b6aec7c268d84e468443f8679834b7e01f857e1df8a7e2df8d7e61f9a else 0x4af126b44b912a448d122447511c4455111444110e443110a43e90d542ed03b3bd8ec23b00ebc31d89d12260885207080219d867419c866f19b866c183860817905e217805de17745da17505cb16c45ac168c59f14add086349d07741988f7411849740982973fd7e073ed7bc73c5786)) else (if page < 18 then (if page < 17 then 0x82960a47fd1ff33d15fe7826609834b9fe37f88d0f7f5608e8234a7582260887f26084820c7c17f01fbf1d8607981e1fb281d43f781ca0707ea023962cd889608d783598552352e53ec4d992534294e953700c2f2d149186ac87ac137d9df0c199a1079567159bd41f505138f4b092c1 else 0x83b008e7e80031634606a83ad84783aa0e983a20e783960e4815e0565bfa0dc813a0db83696c183620d7835a0d4834e0d283420cf833a03880de03655da02c831a02b83160c4518a028809e026510e01c82ee01b82ea0b94bc6013804a01146fe00e82c20af82b916d800a00182a501f) else (if page < 19 then 0x2b40ab0994254090c1a9063817c00f80a502e40b6017c052013c03d00497a5851a0535b9a04c812e1425aa2049812169784f613c84ee03a569e13984de13684d213384c613084ba12d84ae12a84a21268491ffa3e1e11b8456110842a1057f19fbd1b85fb91aae0f57eb60f07e91fa2 else 0x52213204c7d6ee222889d2024822208478b4c5547d4c255ab51ed5a851352854a0d37449993f549d0d1825949632d6cb5924c8c3e30f09482d2076f13ac4e91ac46af1b986e413982b156e0f9b1bf46d206d545d34a077e03607650648180095c24605c82c60adc17308fc2c30ad02b2))) else (if page < 23 then (if page < 21 then 0x6d95ba56c51b646d3daf66bd5b216c81af26cd9b356bcdb1d6a75a3b68e9a5a69d9a7468e1a7e67159c3687da1e69919f767d99a8696d9746ea1a8469f1a6a6989a5864f5b506a79a96659d96065619bd66d99ad65399d567399c6653d9a767359c467099b5657d9576555932642148a else (if page < 22 then 0x21d84d30fa1b080fd50885de977d01850043e744d5085812752dc4e25d904d0136401133ad63c1ccd00e0528708341606181ba058052098755fd24c349c1b63428b144d89bdb6f69bd96f61ca87299ca4718dc1b7069c3f70f9c167141c4e705dc3c4585bd76f59bd56f51b166e9db15 else 0x603d08206f108f03b01200431c283c38280083477c03f550a61855165ca01893add07a1d00ee630d872361d8e9c4cfc78a65096572cc98690a1597c65f598966298150fec906424474e1d0cb360c3d0a0590c4ba0a6019421f88f91e10cf60c3909b235443d064ccff24104dc1334731)) else (if page < 25 then (if page < 24 then 0xff10892c747b91aa80720011bde6f71bdd06c81ad5dc178104a4df55dad76507d0f2158e998e6a25a88405165816e12511fec1b749284af639199404f02ab20cd6b61d6012802741241d88cf920e8141046870a0c44e9d42710e626d073a37c8b8205b80df1cf86ff55b470007d80eb else 0x5c0c123008000a6954690508015d04a89620554db11c614ba425836b04748501ca8e08524c7251ca4110598cdf63a60f240d28cec06c01034b281ae3c18f2342116605d895241c998b257441311ebd93f3d7d086046c6e21d096cc5d8cb2c13fc1576004c385988c3233bc72c029ccf3) else (if page < 26 then 0x5d7c552641060d6436551416df529010954ec5d123645cf70a5a861c2d49a1c11a8a495475b1c9d3ea056c14c41dd75b5c59a5605707285c20724056800f00593d5373090518f869254852521d4934a4d249312d5998254781594b2d365514475f513d5020578154054071e18f570d else 0x85281130448111434c07f18f13ef14605171688f3103d1083485017a493d2541699a7141b10a43c58d26210483b0061bdf01d809e22bd08c2c0976865fd7695db03610d993f04fb53eb01f13e9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x444fe51efd9720018fc23804dce3f8cfec2710ff90a6173f48987d73280d82082cb8f06e076c10bccbd0d4d8c24e4800014cd15a10601c02e98e8f1db46ee0a81a165e0976f22f804320c81563610039000565843f02c556194ea29a051a4d191e36b6c3371df4ebf4f2c3613aa8fb3 else (if page < 2 then 0x1d79c207078dd55e0c97a108d191364ce846224eb02f6416036e09ac1d30cd41df895c1d992a90735764324555d04bcdd345b49dd379433c1e7d175131412954199d510c156032a434f405095a13404cf55041be685c1bf35283584e0173a47881ca6bd41c5590882d4e4c2bb51a5ac9 else 0x5360d4905cc2578b58c9959684f236dd14936d4dc6607565d092581963c817a1d944211fb921b05f492345b89801ef55c414d14c92eb191f45a8cd1596db1151bdbf14dd565206c4b8d594c1531de5801623943d59d150965c497d6f287a50570d223f5d6515cc073e67ec17c33ed654)) else (if page < 4 then 0x8b583938b5a2d68b5a2d68b5908261622d606e53478b5a2d68b5a2d68b59b068b5a2d66b8182c05b842e104477c4e04d286c0516259dc4311d362d68b5a2d652a62d68b5a2d61e082c743b22d68b59b6210b62d645c90794d10422379d1891f601ff632835425f117326b49594871017 else (if page < 5 then 0x8b5a2d68b5a2d68b5a2d64d20cb98b58acb8b587a236e547168544258b5817868522d6106e2d637922d68b5a2d6677418e8b5a2d667e56318b587aa8b58deb67ea2d68b5a2d68b5a2d68b5a2d68b58a9e4204420362dae3559cfd9630441e8b581508b5a2d67065264498dc178b5a2d6 else 0x2f622d603d62d68b5a2d68b5a2d68b5a2d68b58da38b5986a8b5a2d68b5a2d68b5a2d61fb22d6333a2d68b5955f8b58ccc62347ed72ad7088b5841a8b5a2d68b5a2d651a9ab32ed4e4c1a182b68b59a188b5a2d61fde2d68b586888b5a2d68b580078b583328b58dd48b5a2d6334e2d6))) else (if page < 9 then (if page < 7 then 0x8b5a2d61efa2d60c10bba8b5a2d68b5a2d642222d63d922d68b58fde8b5a2d68b5a2d68b5a2d6323588555a14ee0d562d63df41c68b584ba00962d68b5a2d68b5a2d66f5e2d68b5a2d68b5a2d630222d68b58fda615a2d68b5a2d68b5a2d68b5a2d68b5883133355663eeccc08b5a2d6 else (if page < 8 then 0x5862d6536e2d62f491478b5a2d68b58d9953b62d68b5a2d68b5a2d68b5869d8b5a2d68b5a2d68b594d11eae2d68b5a2d68b5956554462d68b5a2d68b5a2d68b5a2d60cd62d68b5827e8b595bd8b5a2d61cb62d68b5a2d68b5a2d6533d0f261662d68b5807765857b08b58b9c8b588a6 else 0x51c1a228b5989a8b5a2d68b5a2d68b5a2d68b5a2d68b589818b5a2d603c22d68b5842a256e2d68b5a2d68b5a2d654a89941e3d07731258c78b58f798b58f128b5a2d68b58f138b5935004b092a8b5a2d60aa22d663322d68b598c98b5a2d68b5a2d68b5a2d68b5a2d68b5a2d604d9780)) else (if page < 11 then (if page < 10 then 0x8b5a2d68b581cb8b5a2d68b5a2d655e62d6578a2d68b59ae88b5a2d654022d68b5a2d667a62d68b59ccc5df22d68b594ec5cf62d68b5a2d6619e2d62e9d1d68b5879b8b58d898b5a2d653c62d6046e2d6046817e8b5a2d613be2d68b5a2d68b5a2d6597a2d68b5a2d68b5a2d61e2a2d6 else 0x8b5a2d68b595078b5a2d68b59c118b58bd7703cfef8b5a2d68b5a2d68b5a2d68b5a2d68b59b145e2e2d68b5a2d68b5a2d68b58a75149179353a62d68b58424578564f8b5a2d651d22d63ea8cd28b5a2d68b5a2d618622d68b5a2d68b5a2d62f0c1ce8b5a2d68b5a2d68b5a2d68b5a2d6) else (if page < 12 then 0x8b5a2d61e7a2d68b5a2d68b5977a8b5a2d68b5a2d68b5a2d61e522d68b581778b581754d140e68b59b158b5a2d628a416b1de22d6364a2d61064ba88b5a2d68b5a2d68b5a2d68b5a2d654122d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6 else 0x8b5a2d6137e2d68b5a2d68b5908a8b5a2d64aaa2d62ea62d68b5988a8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d66fda2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b582608b596508b5a2d68b5a2d68b5a2d68b58b918b5a2d68b587cb8b58eb4)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x8b5a2d68b5a2d68b5853b8b5956322f22d68b5a2d68b5a2d68b5a2d68b586e78b5a2d63fee2d68b5a2d68b5a2d68b598578b5a2d68b5a2d68b5a2d68b58dc18b5a2d68b591718b5a2d6439e2d68b5a2d6438a2d68b589918b5a2d68b5a2d68b5a2d68b5a2d68b5a2d608ae2d68b5a2d6 else (if page < 15 then 0x8b5a2d68b5a2d68b5a2d68b599e38b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d66be22d61da22d68b5a2d68b5a2d68b5a2d68b5a2d61e262d68b5a2d68b5a2d68b589248b5a2d68b5a2d68b5955c else 0x8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d65cb9c8a34862d68b586c28b5a2d6688e2d68b5a2d68b599753e262d64dfcf838b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6)) else (if page < 18 then (if page < 17 then 0x8b5a2d6348d4eb8b595e957ae2d66f31bcb8b5817b8b594531e8143405744168b5a2d653562d64cd440a102442c8b5a2d61d7411403ce2d61e4e2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b58aca8b5a2d68b5a2d6 else 0x8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6) else (if page < 19 then 0x8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6 else 0x8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b58daa8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6))) else (if page < 23 then (if page < 21 then 0x8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6 else (if page < 22 then 0x8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6 else 0x8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6)) else (if page < 25 then (if page < 24 then 0x8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6 else 0x8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6) else (if page < 26 then 0x8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b589908b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6 else 0x8b594ca2a762d66bf62d68b5a2d68b5a2d68b5a2d68b5a2d6044cfff8b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d604562d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d68b5a2d6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0xd406602500af501e80d4067e80d406602599846f901b80d40673205901c807403401980880253205901c807403601980880256603701a80cf980dc06a033ec06e035019cbc2532f08ccb815c03e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b42532d08ccb015806c01e00c005a02a0064b015806c01e00c005a0240064ac2372a05501a807402c01580880152a05501a807402e01580880152908cca420f2803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007003001480980112805401a007003001480900115206901480971014809c04b4e06701b809f380dc04e007ce037017809f380a404e007a701b80a404f9c06e029013ee029013801f701780a404f9406a02d012ea02d01280169406a029012e501a80a404ba80a404a005b4052025002ea02d01480963c09e02f00f804001f00b003a3809c02e00f004001d00a0032361038c84463005801c008003201600a00223009802c008003201600a00223009802c00e003201600a00223009802c00e004001900b0022b80dc02e007ae03700c805eb806402e007d4032015002ea01d00c80561e10387023809c02e00f003c01400683021808c02600b003801000782021008802400a0030010005,0xf800f530f250ef80ee20eb50e510ded0dbe0d900d630d4d0d370cd30c6f0c0b0bf50bdf0b7b0b170b010a9d0a390a230a0d09a9094508e1087d081907b507860759072a06fc06ce06a006710643061605e905bb058e055f0531050404d704aa044603e203cc03b6035202ee028a022601f801ca019c016f0142012c00c800640000) else (if page < 2 then (0xfe04101f80befc08203f01bff02080fc06f0407e03700fc101f80dc05f0407e03b01be082f408203d8103e810407b7a07d01e80d7e80f406a01dfa03d01a80b6f40fa04101efd02080f403bf408203d016de810407a035fa04101e80d6080f406a02dfa03d01d80d7e810407a03b8203d01d80d7c81040720358203901a8066080e406a029b903c80e406f7203901b8067c80e406e019f203901b80a7901b80a4033e408203901bc101c80dc0337203901b80d7c80e406e035e406e03500cf203701a80a6080e406e0359b84a66e1199b01d807c03801b80c804c0169b02d807c03801b80c804c0169b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c0169b02d80ec03e01b80c804c016b703b80fc06fdc07e037013f701b80cc04f6e03f01b80cfb80fc06e033fc06e03300bfe037019809fb80e406e027b701f80e406f35096cd4253f40ea03d01ac101e80e406b3405a01d007803801a80c80293405a01d007003501900900293405a01d007803501900900293405a01d007803801a8090029d407a035012f501c80d404bd407a03901afa03901a8097a80d4066025,0xd0c0cde0caf0c810c530c250bf70bc80b990b6a0b3c0b0e0adf0ab10a830a540a2609f809ca099c096e0940091208e408b508860858082a07fd07cf07a107720744071706ea06bc06a60690062c05c805640500049c046d043f041103e203b40387035a032c02fd02e702d102a30275021101ad014900e500b70089005b002e0000) else (0x6d026811401b7409a045006ed02e813408b34096045006dd026812c08b4b08dd2819406a02d01380960420056b02781340976c09e04d025d2428349097d242534908cf903481640934803401600a004902301100114806401600a004902301100114806401a00a004902301100114806401a00b005002481180114806401a00b005002481100119206902c8127240d2049022e902c812408b92069024811f48164092047d20490238116c812408e045b2057024811eb813c08e007ce049023801eb812408e007ce057024811e7812408e007ce04f024811eb813c092047a2846e8a103a203100c80540240114084004a203100c80540260114084004ca04902280166812408a005ca04d024811682137a084d68212da084a682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c0180082800c0040010407c0380180082800c00400104078038018008304102041018e0810407a021c1040810407f8204101f80870408203f01ee082fc08203fbf03f80fc06ffc07e03700fdf80fc06e02ffe03f01b80bff810407e01f,0xd470d190ceb0cbd0c8f0c610c4b0be70bb90b8b0b750b5f0b490b330b050aa10a3d09d90975091108e208b308850856082807fa07cc079e07700742071406e606b8068a065c0646063005cc0568053a050c04de04c804b2049c04860470045a03f60392032e02ca0266020201d301a401750146011700e800b9008b005c002e0000))) else (if page < 4 then (0x15d08dc081f40c205dae03700c005d02d015009801cfa05d0268077e81840ba01dc205d0268077e81840ba04dfa05d02d8136b211b8103c81840b35806c01e00c005902b01500315806c01e00c005902a0120031b2079030816708164092019f206102c8126c815c092019f205902b8127081640ae019f206102c815f081640ae049ab853eae14dab8526ae141ab84deae135ab84b6ae129ab84670817c0b2057ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016ab03580ec05e02b814808c016ee057023805fb81640ae017a984aea611ba9840ea40d203901680a8053021004b9816c0ae053a785269e141a784be9e129a78467f81bc0be04fa701b80bc050027812808c00ea703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ede05f027803f7817c09e047be04f025803f7817c09e04bbe04f025811e9a129a68466980cc02e014009a04a0220032980cc03601700a004d0250032980cc03601700a004d02200336817409a00d,0xd210d0b0cdc0c780c4a0c1c0bee0bc00b920b7c0b4d0ae90a850a560a2809fa09cc099e09700942091408fe08e808d208bc08a60890087a0864084e082007bc075806f4069006620634061e060805f2058e0560054a0534051e050804f204c4046003fc0398033402d0026c023e021001e201b401860170015a00f60092002e0000) else (if page < 5 then (0x3e81b40ca04de206d02680b7b40fa071036fd03881b405bf40e206d026f1036819409bf40da06b026f481a4092029f206902480a7a40e2069014f481c40d2049e206902480a7a40f2071034f903881a4053e40e2069024e90328124053c40d2065024e90338124053e40d2067024f1034819c09367083d981cc07603701a00ce0460135901c807403601a00ca04401258c2a76308dd8c207610abd8429b610a4d842836109bd8426b61097d8425b61094d8423f6108ed8423361088d8010006102f01700b00500105801c008003081780b80580285801c006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107081840b2021e10308174043c206102e8167840c205f02ce102f8164043c206102f8176040c205f02ef0837c0c205fdf03f817c09fbe07f02f815f7c0be057027ff02f815c09fbe07f030817ff81840be01fdf030817c09ffc0c205f027ef81840be057fe06102f815f0817c0ae04f,0xbaa0b7c0b4e0b1f0af10ac30a950a670a380a0a09db09ac097e094f092108f308c508970869083b080d07f70793072f0719070306ed06d706c106ab0695067f06690653063d0627061105fb05e505cf056b050704a3043f03db03770348031902ea02bb028d025e022f020001d101a201730145011600e800b9008b005c002e0000) else (0x7f03b819c06ffc0ee06702bf7039815c06fee07903b80dfc81dc0ae037fe07903b80dfe81d40ca035f207503280d7e81e40ea035fa07503980d7c81d40e6035fa07903a81cee2167b88596e2161b8855ee214fb88536e2149b88506e2137b884d6e212fb884b6e2129b8847ee211db88466e2111b8841ee2105b802000e206e03601a00a0030b803c010007103701b00d0050b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030f103881a4063e207103681a7881bc0da031b784cfc41de071037db81dc07003781a80cc04e0177781bc09e02fef03f81bc05fde07f037813ff81bc09e02fde06702780bff81bc0ce02ffe06f033813f781ac09e02fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09fc40de067027ff03881bc0cfc40de06b027db42c76c07601f00e006d0350190059da07d0368137e81b409a02d,0xb430b150ae70ab90a8a0a5c0a2e0a0009d209a409760948091a090408ee08d808c208ac08960880086a0854083e0828081207fc07e607d007ba07a4078e0778071406b0064c05e80584052004f104c20494047e044f03eb03bc038d035e0330030202d402a602780249021a01ec01bd018f01610133010500d700c1005d002e0000)))) else (if page < 9 then (if page < 7 then (0xfe07b02f80fffc0fe07b037ff03d81bc0bffc0f607701fff03d81dc0bffc0f6077037df42f37d0b8df42c37d0a6df42937d0a0df426f7d09adf42537d08cdf01f808003e81e80e806c02e5f01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f807d03d01d00d805c01e5f01f808003e81d00d805c01e7e81f40da03dfa07503680f7e81ec0ba03dfa07b03a80f7e81ec0ea06dbd858ef6153bd846ef40fa03e01ec0e406a02d00eaf40fa03f01ec0e406a02d00ebec0fa07b02dfd81fc0fa07bfe07d03d80eff81f40f605bfe07d03d81aff81f40f6073bc85c6f2161bc855ef214dbc8526f2141bc84def2135bc84a6f2119bc8446f008003c81d80e806802c00e2f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f205901cfc81e40d2059f904081e40d3f207903a8167dc0ee05701bf7033815c06fee07f03b80dff81dc0ae037,0xc740c460c170be90bbb0b8d0b5f0b490b330b1d0b070af10adb0ac50aaf0a990a830a1f09bb095708f3088f082b07fc07ce07a007720744072e07180702069e063a060b05dc05ae058005520524050e04f804e204cc04b604a0048a0474045e0448043203ce036a030602a2023e01da01760147011800e900ba008b005d002e0000) else (if page < 8 then (0x1b20a104c8066e413209500ccc8254112019b904c82541134209904a80666412e08900cdc826412e089b904c825c12b3209704a82268413209704aeb02d8130097049021802dac0b604f025c12408600b5b826412e017d705b826412fae09f04c825edc13e09904bec8354132095d505a827412baa09904a80575416a09904aea8274132095ce057027811e08a043003b3015809c046822810800cc805402601120860420022020810308106020810388186040e2061020c04102079030c081e40c20418082040f20718103c81c40830207903881860208103e8186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa0718103f81f40f37f0bedfc2f37f0b8dfc2c37f0abdfc2937f0a0dfc26f7f09adfc2537f08cdf81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f81fc0f605f,0xc490c1a0beb0bbc0b8d0b5e0b2f0b000ad10aa20a730a1d09c709980969093a090b08dc08ad087e084f082007ca0774071e06ee06be068f065f0630060005d105a205720543051404e504b604870458042903fa03cb039c036d033e030f02e002b1029b0285026f02590243022d0217020101eb01d501bf015b00f70093002f0000) else (0xbd05c82d412b720b50598257c81740b605a02cc144092f205b02d01660a204900cbc81740b60598288124032bb05b82cc0677c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177782fc15e02fef05f82bc11fde0af053823efc15e0a7017f782fc15e0a7bf057829c11f7e0af05580bfbc17e0af055f782bc1560a7bf05782ac14f780b005682a814808c0167602c015a0aa0520230059d80bc05802b415408c0167602f01600ad0520230059da0ad04680b7b417a0ad046f682b414a08ded05e82b414b7a0ad0528237b415a0ab046f682f415a0abbd05682ac11bda0ad0558296f415a0ab052dd82bc15602bbb05682ac0575e0ad05580aeec15e0ad055f402e01600a90530290111700b005482981480880147402e01600a90530290051d00b005482981480880147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051720a904480a6e41520a7052f302d81500a7051021804d6e0af053809edc15e0a9053f202d01500a505102100496a0ad0528096b41520a5012da82b41520a5de05f028013e096047007b601700a004c8258128088b8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c028013209404400636417209900cec8264112019,0x10040fd50fa60f500efa0ea40e750e1f0dc90d730d1d0cc70c980c690c3a0c0b0bdc0bad0b7e0b4f0b200af10a9b0a4509ef0999096a093b090c08dd08ae087f0850082107f207c3079407650736070706b1065b060505af0559050304ad047e044f03f903ca039b0345031602e702b80262020c01b60160010a00b4005e002f0000))) else (if page < 11 then (if page < 10 then (0xff06082fc13f820bf05780fffc1820bf057e082fc15e09fc105f82dc07ffe0c105f82df0417e0b704fe082fc16e0afc105f82ec07f820bf05d82bf0417e0bb05bfe030017a0ba05a0270079f80bd05d02d015809c01e7e82f416a03dfd06082f407bfa0c105e82770417a0ad01efe830417a0adc105e82d407bfa0c105e82d70417a0b504ee082f416a0adfd05e82ec15b7a0bb05a82b70417a0bb01efe830417a0bbc105e82ec15b820bd05d82d7e417209901cfc82e4152099c105c8264073f20c105c8267e41820b9054e082e4152099f905c82d4133f20b905a82a6e416a0a904cfc83041720b5c105c82d4133820b905a82a7e41720b704cdc82dc152099f906082e416f820b905b8267041720b7054dc82dc16a099b905b82d4153820bf05c82dfd817c0b805b82c814c036f705b825c06fee0b705380dedc14e09701bfb82dc14e097f705f82dc06f7e0b704b80dfdc17e0b704bdf82dc14e037f705f82dc14f6e0b304b80dfdc1720b701bde02e016a0b20520250069ea0bd05a8296f416a0a504afa82e416a0a5,0xc5c0c2d0bfe0bcf0ba00b710b420b130ae40ab50a860a570a0109ab097c094d091e08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e02e802b9028a025b022c01fd01ce019f01700141011200e3008d005e002f0000) else (0xfd06e836c1abba0db06a8337841ba0db06afc03801b20d606402600b1b20d504c8167e41b20d504cec8354192099f906c8354193c20d906a8267e41c20d906af083641aa0c9d906b83540b3b20d706a8267d81bc0d806b834818c096f606f03601ae0d2063015b781b00d7069031812c056f606c035c1a40c604b015bdc1ae09702bef835c12e057f706f835c12ffa0f506e8357e41ea0d906af083741b20d5f406e03601aa0d20620153701b00d50690310128054f406c03541a40c404a0153d01b80d50690310128054f506e835412bea0dd06c8357fc1de0df067f883bc1a20cfee06f034019e0ca063023b781a00cf065031811c04eee068033c1940c6047013bb81bc0cf065031811c04eef06f833c09fde0df067823fb01b80d0066832818804cdc06803341940c40460133b01a00cd065031011804cec06e03341940c40460133a01b00d00648318188088e806c03401920c60620123601a00c90630310110048e8068032418c0c40440123a41b20c9024c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02e014004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820b1020c041820bf020c041820bf05eff02fc1740b6057027807dfe0bf057827ffc17e0b701fff82fc16e0afff05f82ec15ffe0bf05d82dffc1820bf01fe082fc13e03f,0x103410050fd60fa70f510f220ef30ec40e950e660e370e080dd90daa0d540cfe0ca80c520c230bf40bc50b960b670b380ae20a8c0a3609e009b109820953092408ce0878082207cc079d076e071806c2066c061605c0056a051404be048f043803e2038b033402dd0286022f01ff01cf019f0149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x7c03c01d20e607203200d1f00f007483981c80a80347803a41cc0e406402a00d1f00e907303901900a80347c83a4152069f907483240d3f20e906482a7c41d20c9054fc83c41d2069f907883a4153f20f10748326000e106f03701b00d00507083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c10107083641430107083740c3010708374143c20dd0688186020e106e8347841be0a1030c041c20df030f0837c1a20618083841be0d1e106f83640c3c20df06c8286020e106f8367841be0dd030f0837c1ba0a18083841be0dde106f83741a3c00df06d035819c09e02f7f03801be0da06b02780bdfc0e006f836819c09e02f7f837c19e09fff06f835c0bffe0df06d833f7c1b60d702fff837c1b60d7df06d835c19fc20df04f817ffc1c20df02fff83841be09fe106f833c0bfc20df067827ffc1c20df067f0837c1ae05fe106f835c13ffe0e106f835f841be0d7067ff83841be0dbe106f836c19fc20df06d835ff01c00dd06d033013805cfd06e83540bbfa0dd06a8277741aa0cd04efe83741aa0cde106e83540bbc20dd06a8277f41c20dd06af083741aa0cd,0xdef0d990d430ced0c970c680c390c0a0bdb0bac0b7d0b4e0af70aa10a4a09f3099c0945091508e508b508860856082707f707c807980769073a070a06db06ac067c064d05f705a1054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce01780149011a00eb00bc008d005e002f0000) else (0x2000f907b03d01d00d805c4001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41d20d905cfc83d41d2079f907a83a41730107c83d40f30107c83d41d3f20f706c82e7e41ee0e903cc041f20f7074fc83dc1ea0b9f907b83d41d30107c83dc1ebfc0f807b83c81cc0b603b7c03dc1e40e606b02d80edfc0f707903981ac0b603b7f83dc1ae077ff07b835c16ff20f705b81dfe41ee0d703bfc83dc1ae0b7ff07c83dc0effe0f907b82dffc1f20f706bfe03e01ea0f207202d00e9fa0f506a82d7e41ea0d503afc83d41aa0b5fd07c83d41ab0007883b81d80e806802c2000f107703b01d00d00384001e20ee07603a01600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00387883a41a2071f107683a40e3e20ef07481c7c41de0e9068f883bc1da0e9fe07803bc1d40e605701bbf81de0ea073033815c06eef06782bc0dffe0ef05781bffc1de0cf037ff83bc19e0aff107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833ff01e00ed075039019806cfc07803b41d40e405601b3f01da0ea072033015806cf1076833415bfa0f107681b7f41e20ed056fe83c41da0cd,0xf2a0ed30e7c0e250dce0d780d210cca0c9b0c6c0c3d0c0d0bdd0bae0b7f0b4f0b200af10ac10a6b0a1509bf099009610932090308d408a50876084707f107c207930764073506de0687063005d90582052b04fc04cd049e046f044003ea039403650336030702d802a9027a024b021c01ed01be0168011200bc008d005e002f0000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x2000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a03481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1980cb0652020fe07e03e01e00e00404041fc0fc07803801800808083c41820818083c41c20818083c41c20c18083e41820818083e41c20818083e41c20c18083e41e20818083e41e20c18083e41e20e18083f41c20c18083f41e20818083f41e20c18083f41e20e18083f41f20818083f41f20c18083f41f20f18083fc1c20c18083fc1e20c18083fc1e20e18083fc1f20c18083fc1f20e18083fc1f20f18083fc1fa0c18083fc1fa0e18083fc1fa0f18083fc1fa0f98003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff077837c17ffe0f706f81fffc1ee0df05fff83dc1de0bfff07b83bc1bffe0fb07782fffc1f60f703fff83ec1ee0bfff07d83dc1bf0007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807c8003f41e80ec06e02f00f9fa0ed06e82f7f41ea0bd03efe83d41da07dfd07a83b417b0107e83740fb0107e83b41bbfa0fb06e82f7f41f60f505ec041fa0fb06ec041fa0fb07aff03f01f60f207502e80f5f80fb07903a81b40ba03d7f83ec17607bff07d836c0f7fa0fb06d81effc1fa0fb05dff83f41f60db,0x114e0f560d5e0d070cb00c800c500c200bf00bc00b900b600b300b000ad00aa00a700a400a1009e009b009800950092008f008c0089008600830080007d00779072206cb06740645061605e705b80589055a052b04fc04cd0476041f03c803710342031302e402b502850255022601f701c70197014100eb00bc008d005e002f0000) else (if page < 15 then (0xf783bbde06ef683b3da06cf483a3d2068f08383c2060ef837bbe05eee8373ba05cec8363b2058eb835bae056ea8153a60d2e7833b9e04ee683339a04ce5832b920c8e3831b8a0c4e0830382040df82fb7e03ede82f37a03cdc82e372038db82db6a0b4d982cb66032d782bb5e02ed682b35a02cd582ab5602ad482a352028d3829b4e026d282934a024cc826332018cb825b2e016ca82532a0148003fc1fc0fd07e03ec1f40f807b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072838c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a60d2066032c194,0x1490147a1464144e14381422140c13f613e013ca13b4139e13881372135c13461330131a130412ee12d812c212ac12961280126a1254123e1228121211fc11e611d011ba11a4118e11781162114c11361120110a10f410de10c810b2109c10861070105a1044102e101810020fec0fd60fc00dc80bd009d807e005e803f001f80000) else (0x3c41c20c90388184093c20cd064818409a049fb07c83040f6079020fc83dc18207903b8107ec1e20c103d81c4083f20f106081e40e2041f907783040f206f020f883bc1820710378107fc1c20c103f8184083f60e106081ec0c2041f907083040f2061020fb83841820770308107c41c20c10388184083de0e106081bc0c2041e106b83040c2057020f083341820610268107841920c10308124083e20e105f81c40c203ff107082dc0e206101bfc830416e07902080dfc41820b7038810406fc20c105b8184082037e106082bc0c2041017f0830415206102080a7d41be0a703a817c04fe20c105381c4082027f107082940e2061012f0830414a0610208096020e104c82040c2019fd07082640fa06100cfc83841320790308067c41c20990388184033de0e104c81bc0c2019e907082640d206100cfc83241320790248067841920990308124033f20c104c81e4082019f506082640ea04100cf7830413206f0208067a41820990348104033c20c104c8184082019d706082640ae04100ce4830413204902080678417e09903080fc033f20b704c81e406e019e105b82640c203700ce482dc13204901b80670416e09902080dc033c20a904c8184052019804201008203fe0fefe83f3fa07cfd83ebf607afc83e3f2078fb83dbee076fa83d3ea074f883c3e2070,0xf460efd0eb40e6b0e220dd90d900d470cfe0cb50c6c0c230bda0b910b480aff0ab60a6d0a2409db09920949090008b7086e082507dc0793074a070006b7066e062505dc0593054a050104b8046f042603dd0394034b030202b90270022701de0195014c0135011e010800f200dc00c600b0009a0084006e00580042002c00160000))) else (if page < 18 then (if page < 17 then (0x76c3a3ed0743d10e34473d00e2c4731c02e0071c60ddc467c60de78a1bbc640b20196f0363118eec361118c600b00186c434d115ec434fd8069b1502a8055a70cef4c19ce74325112e74327ce064b120290049930c44443920c3c443100280041880bf70e17ddf82e710bdf42e785812c016b985a7690afebe106c1808c0067f030c0fdf80c303e7c030c0f1e00c303870030c0c1ac0c302b6a030c0a99c0c302766030c099900c3024618300081860b601b6182d0069860ae0176182b0059860a801461828f0c0478609800c61824f0c0278608bc3005fc83c41c20790388187dc1e20e103b81c40c3e20ed06781c40da04ff9070833c0f2061027f8838419a0710308137fc1c20c903f8184093fa0e106481f40c2049,0x8b708a0088908650841081d07f907e207cb07a70783075f073b0717070006e906c506ae06970673065c0645062105fd05d905b5059e05870563054c0528051104fa04e304bf049d047b04590437041503f303d103af038d036b03490327030502e302c1029f028a02750253023e0229021401ff01b6016d012400db009200490000) else (0x29f14ae06043001a9508160404200128008002027f13a44f73f89d73d03e80f53a89af3a09ab35898735098330895f30095b2b893226d958497136cd80ec03649a243c9824189a64c12164b120e6807401a24311ce4211c64111be39117e38117637116e2f112e2e11262d111e2510d44b312086625988c43112ccb00d802c43420f894e1a10861910744a70c883f0c083b2903480a508081625183c409128c1c2038946500680142050fd44970287ef0207e624b8103f580c3f392819404afd87c2247fd07be247fc87ba24791818c046f80796245f8079bef0f2fdc1e4c880c40227983b711ff943b511ff903b58f817c03e,0x796077e075a0742071e06fa06d506bd069906810669065106390621060905e405bf059b0583055e0546052e050a04f204da04c204aa0492047a0462044a0432040d03e803c3039f037a0362033d0325030d02e902c4029f027a02560231021901f401dc01c401a0017c01580134011000ec00d500be00a70083005f003b00240000)) else (if page < 19 then (0x9e00f003de00f003c68036680b401b3403a00d89004c90148026480640132401200592009003c700b801e700b801e2809400b1402a0059402a0058a009002c08084022009002800c0049c81e4072eac743e8472d135cd40ea03572e38c899f961c5c4cfcb0e333303980cdc60e06265e2c701132cc80e4032702377f00376eee36deec36b896e5a06d016b6d1b1f6b1b0f631acf611abf591a7f571a6f4f1a2f4d1a1f4519df4319cf3b198f39197f31193f2f192f2718e44771d02e80758e0c4b890c23840bfb7f0bd37a0bab750b7e223b7c5a910fc3c09e00f5a82c988761c04e0072c915febf15a44275a0aab550a7e20ba7c207,0x7b0078f076f075a07390718070306e206c106a0067f065e063e061d05fc05dc05bb056405400528050304df04ba0495047d04590434040f03eb03d303bb03a3037e035a0342032a031202fa02e202ca02b2029a0282026a0252023a0222020a01e501c101a90191017901610149012400ff00db00b60092007a0055003d00180000) else (0x1d40e6053f606b025ef035812fd81bc0d79c08e027de067013e50228097a819404bb40ca025b101c80d40660320108045ec0b604bf605b029db029812fd81740b7740b6053be05d02df1030814788144093840a2049c2051026d102681270814409f4409e049e2041018f101880a6080c4053c406202d82031016e202d014f101880be080c405f880bc053880bc05b84082021c202100cc101080670808403b0404201dc202100fc1010807e100f8067e017007ed816eec0773e01f9d00ec680b403a00f007002400ad1028d880c6840431002800c004000e00600231010e200984013880361006e80271007c200ff004f8036780bc01f3c03e00fbc03e00f,0x7f507d407b3079207710750072f070e06ed06cc067506540633061205f105d005af058e056d054c052b050a04e904c804a70486046504440423040303e203c103a103810360033f031e02fd02dc02bb029a027a025b02460231021c020701b0019b01860171011a010700f400e100ce00bb00aa0097008400730062004100200000)))) else (if page < 23 then (if page < 21 then (0x2fc1760b3fb05e82eef41760abbd05d82cfc41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9b105782b7841820a1e1050826704142099c105082778414209fc1050827e8413e099df05f827f7c13e08fbf04f823f7c13e097bf04f825f7417a09ddd04e8256f413a0959d04a82377414209dda05d02781380920456d82ef6c13f7609fdb04edd82767c13ba00b00500238118088d1058e88286c4143a2089b1044d082274411b6208da1046c682274411f6208fa1047c782263c11b9e0af047e7827c11f5e09f047e682b411b920a9044e4826411352099044e1821f0c10bec0e6053,0x7a20780075e073c071a06f806d606b406920670064e062c060a05e805c605a405820560053e051c04fa04d804b6049404720450042e040c03ea03c803a60384033b0326031102fc02e702d202bd0274025f024a02350220020b01f601e101cc01b701a2018d01780163014e0139011700f500d300b1008f006d004b003600210000) else (if page < 22 then (0x2a414e08401b009f601aa0c105a828013208800c7f02d810007f03b017809e03801b80bc052016fa05f02f01760b20556f835816c097049021802d0006082e016a0b00568280081fe0f107603a01a00b00387e83c41dc0e806802c00e12805401a007003501800a400b7e07f02000fe076037018409e03ebe03f010007d03a01b00c204d01e6c035c1820b705002641100189602b00d803c01a80c005a0290064400a004f02680c005e02d0100023701b00d5069031016a054d806b82dc1520a004c8063e41e20ee07083401600a90386c035416a0a90500264110018d805b82a414009904b0063901a80cc064021008802400a0030012e00f004001fc0e206802780c2000e106e03601a00990307f038010007f03b01b80c205e02e016007c020b083f810007f03b01b80bc03e9401a007003701a80c005e02d0148023c018007f03881b00a004101c00c005e020a083c010007103701b00a0030eae2739fe28193626d9403e41e20e901c00c00520260045e01f008003e81e40d005801a80a7341860790308167601a00c906303101320488003b81860b703880c6fc0fe06502000fe07d03b01b80bc04c025810803c01c009002ae00f006182000fa0790370140061d80ca064831018604c01676034019a0ca06202b4099e60c3eb061f3830f94187f60df06dfd83741b7be0dd06df883841a3e20d1064f08344193e20d1066f0834419ba20cd064f8834419fc20d1067e8833c193a20cf066e1810f4c187960c3c7061e2830fec1760abfb05f82eefc1760ab,0x11a211661103106c10230fcd0f690f130ebd0e590de80d770d140ca30c320bdc0b860b230ac00a6a09ee098a0933089c083807ba073006cc06b4069c0684061305a20566051004c603fa0389033302dd02c802b3029e0289026702450223020101df01bd019b017901570135011300f100cf00ba00a50090007b0066004400220000) else (0x4001f20f606c03541820b503c4001f20c105f02c01320408d82a80d403a01600ac04400a8003041760b80580280081c00ce06401840bc05c02c014009e04d024811806002000700238016c0a803081780b805802b814007c03801b80d406002901300640116104c016007002000c8058011f40de06e036c1a40cad605b027813209704902181080379482b80dc03e01800bc04c00e9482b00d803c01800b404800cb7c59304f02700c2021b405401d00d003c01c00d40600290120050011ac086042015bf014408604201f3fc1b00d7069031812c056fd07803b40db2e07f033815c07101f00bc04c009bc03e010007903401600ae04101bc001fe0fd06d03041700b0050027012408a0205801c008003f81840b80500278083e01e40e606c035c1a40c605b02580f205601bdc01e008003f81c40d005001800bfc01c008003881b00d006102f01700a00300104001fa0f407883701780ad03e5841f008003c81a00c205701c00df3010c08402654c0e406a0330190084022d006682b41520a00470223f41e20e106c0354140060ec07482f01600ad054829c11802c8003f41e80ec05e02ac13c09c04902280f92e05701fc0e203e01800bc04c00e8003fc1fa0da06082e016a0b0050027012408a8003fc1b40c105e02e01600a004e0248115fe0da06082fc1380920457d837c17e09c049022bf41f20f407883601920b803c4c825c10801800bf402e016a0b005682a4110028ff06082f01700b00500102f20e004001840b80580280082c00e004001fc0c205802b8140041d80bc05802b414808f0166082d015209c04c825811008400c0053f41c20c105c02c015a040fd07083601aa0d006082800c1c20c904c825812808800c7f033810007f03b01b80bc050027811807c00ef807002000f207603401840b805801c0026a414e08401b809ee016a0ad0548298110028b101e40ea06a03301900840350115041e008003881b00d00500185c02d014009c04c825811008400c0053f41e20c105e02e0140040f105c02a414c08803480a26412e08401b805fc010007103701a008203e01e00e00137907802000e206e0340140061f20f105c02a414c0880147c838416e0a904c8258031c20c905c026412c08800c7f038010007f03b01b80c205c02c013c07c020,0x1a1319af195818f4189d17d216ed1689164015d0156c150814bc142513f613ba1364133512c4125311bb114a10b310420fab0f470ed60ea70e500dfa0da40d340ca90c380ba00b150abf0a760a1309d70974091e08ba084907f30776072006bd066705d00546050a04b4044303df0362030c02b6027a01fd0199014300ed00970000))) else (if page < 25 then (if page < 24 then (0x1f20d705c028013208800c005ff41f20c105c02c015a0a00207e03c01c80cc05e02c015a0a404601b00596407201f40d806803281340920350126e030415a0a004e82500394c06601ec0d805c026812408403a011008403c01c009002800d6808403a0110078038012005001800911030e0a061c240c3fe07d03d81980c804201100780380120057203501980c805a02100e804401e00e0048015e20ee07403841820b00387f83c41dc0e807082c00e110030813c09a02f0168080011f80e004001f40e806c03081700b005002080d7fc1fa0f107703401600ad0387f83e41e20ee06802c01520708e017008203c00e805001940060020008203e01e00e2000e106a834019a0a004c8183681820bd05a827812408afd070830417c0b80568282000fd06082f81700b00568282fc0f1077837c15e08003f81d80bc03eff07883841b00d70500182800b1057828810c08404001f4070019e8064830c162048a9052828810c08401a80963405a02080f406a01e009002ba01920c30468122e012c0940468218108018e405a02b014a0860426d03041740a1049022a500a8038812407002901200229c0ce03701780ae050027812401d2804c82240d003801800a404de00e9073039015009904481a2c00ff06f833c10006102c01400417009704401e00ae03881a00a004f01f00bc05a02000441810c046017809802c008003fc026010007903401840b005701c00dc0320089702b80dc03e01800bc04c021bc83c010007103601a00a00309702b80dc04f01f00c005e026f805402000f207403401600700300148098011c009804001840b005702780e006e02000c8023c01c008003881b00c205802b813c06002f0104600c205802b80dc05201900a5e01f008003c81a00c205701c00dffc1e20c105f02e0140040b803c010007103701a00a0041a001e40c204101f00f00536007002000fa06102c01340417c07a837410007d0388134082035be03f010007d03a017009a041016d2019006802c015c0a004f02480222005002780bc0520200060022c007f03c81840b8058028013c04140060020008203c01c00a40416007002000c205e02e01628008003e810407c03801800b40412c05601d40d803501800b402a00c88018409a030016808001c008,0x19e9198619231899181b17c516f9167d1666164f163815af151914c3146d14091372130f12ac125511fe119a114410ee108a100c0fb60f380efc0ea60e420e060db00d670d1e0cba0c490be50b820b110a5f09fb09640900089c083807a1070a0673060f059e054804e4048d042903b8034702d602720201019d014600d500640000) else (0x19808604201f40e206df907803701b00c306002a00d005402800e006e0190046a032010806e03501980a404e0220090028009a80cc06402100dc06a03301100480140060026d030c1820bf0578273541860b404e026012a0198003c41d00d006181fc0e006f027e182b815007f034013c08203801b8023f81860a803e81d80d005e027810407003701a80800110006182ec1600a002000c405328080030c1760b005402800d004001c00dc060008d5061826412a034a0040017c0bb05c02c014008002080f80700300107e03e01b80d80618153c41c20c305f02e01600a00206a830c12a01900afc0260100079034015c0700370100064011dc0c305f02c011c03701700a404ff20e906182a410007f027810407c03c01c0082f80f907a83841ba0d506182a410004101ac001b80d706182f417406002a7c83dc1ea0dc06c035c1860a003e81d80c004101e00e006e020fe04001fc0ec07102f013c08203e01e00e00410107c83d41c20d806181600a804101c00d40320160044001c20de06e03600c1ea0f007083741aa0c303e81a00a004101ad0018008003f810407803801bff03c01980c3043021010007d03c81d80e80580278124071c20c305a028412a014b803c018608003f81a009e030fe07d03d81bc0c804f021008803c01c009002ba01700b605802a414808403b016007c03801b80a004001900b0022000fc07883401980c305c02d41520a603c81a4093fc0fa07b0330134092045021008803c01c009002b841b00d706181e40ee037f8078030c10007d03c81d80b004d0248104071fe0e106d030c1820b80580270081e20e106f0360182060f907703841a00c305802a40e1fe0f907083601ae0c302b50018008003f81c408203801b8083e41ee0d706181fb741aa06102ed0415003801800a404c0240047802a00fa07903881b00a004901a80c0052024d006082bc13e08c0446c030417009904b02200b2039ff07c830417c0b00548280081f009804001e40d005802b80e006e02000c802325164c4460ba00f5801c007f03881840b00570280083401920c606202200f2071034fc83c41d80e106802c0152070ec05d82c015a0a404600b2a0130068030815c06e0300148098033f20f007482a40e206e03601600a004902300c00110007c83d81d00d505c02540f17007801fc0fa071036014006002f8003fc1c20dc06c033c0c17007801fc0e2068028010406002fb803c010007103581a00a0030a001fc0e204101f00f00700208302180ae049013005801c007b803c00fe07103601a00a0030,0x1d191cd01c1f1b891af31aaa1a5419e3196618b5185117ac177016cb1682161f15e3155914e9145213c7136312981201114f1105107b10170f590f100eac0e160d3e0c990bf60ba00b090a990a5009ed0997092608ea08bb085707c00777071406b1061a05db056a050704a4044e03d1032d02c9025802010190012c00c800640000)) else (if page < 26 then (0x30c12805401a007002a0060027a835418607903afc036018609403a8152c011807003601aa0d2062030c10006102c01500a0038010006402c008b003801b00d5069031018608003081600a8050010006402bb00d5069031018606102e8150032015d806182200c2051f8074830c0d3f00d806182d01280548c035418609502c00e004001900b00233818606102f815ffc1e20c105f026412a04000cc001fa0ee074030c1680b005301c00510007f83f41b80da06c030c1700b002a0100033fe0fd06d835c1aa0ca80030417c0b505802b41520a0a0030c18008001c00dc05e020f806e036018607502a50018008003e810407002d0107f83c41820bc05c02c015e0a0e806c030c0916006f83741ae0c304001840b80500105841f20f506a830c18008002e00e006e020ee068033c1940c6057813a50100061830417a0bb05c02c01500a003400e006a0089402a00d003801a80c005a0290044001b40d706082e01600a004e026412e0920450102000f107603a01600890387883b418607d036ef83681860bf05e8272500d8061830416207101c00d4011fc0e006d030c1820bf04e02000ec07103081780b805801b80833c18607d03881b68007f03e81c408203801b80d404128061830416207102480e006a008d203f81f40f60540298108044012005001800953021008802400a0030013781a00ca063030c11c04ee906c030c1820b104001f40a003701af4030c1700b00530220051f20e906e83601860c105c8150033ba0d506182d013009500cec035c1860bf04f815b601860b10245801b80c304602000fa06102f01600a0020e106e030c11804cdc06803281880c30460132e00f004001f40e205002480c005a029b803c010007d03881a00a0030016ef836817e0ba04e0248115ec0dd06c035c1860ba04e02640ad28080030c1820bc05c02800f204902000e006e0350046182a00f2069024f403701b00c90618133e41b00c30308146c00fd06e835418608003081600419808604201840a3fe0f606c035c1a40c602f815a500c305702a00d003801b8022500c305401a00700370178022500a803400e006e02f0148023f01f20f506a830c18008003601700700300106e036018609c04c0150033c20dd06a830c0e206d,0x19aa1947190b18c217dc171d16a01664163515ec156e153214cf145113b91370130c12a8125f11fb1198116910eb1060100a0f580ee70e420deb0daf0d660cf50c2a0bee0b7d0b0c0a750a1e09c8094b08f50885082f07e607b7072c06f0069a061c05ab055504e5043303f703ae0372030102c5026201fe019a0136009f00490000) else (0x7c03a41cc0e4070835418608604201e40ec06002c015c0a804901c00dc0320160047c03701b00d006181d80d006002c015007001900b0023f41f00f106e03581900c305a82c014009803b01a00c005402480e00320160045e02000f8070837c1b80c806182d0130076034015c0a804901c006402c008be03f01860ac04001f40e805c02681065011807c03c41b00c304c01800a804501b806400df00f106e036018606002a0067fc1c20df061813be01e20c806182e015209904401f40d006002a00dc052019bc83e01b00c305402600d005802a00dc052019c3030015009003700cde01f007d03c81d80d005801c7802600fa07103601a00a004101c00c003201600a0022000df06d030c1820b80580280138040f906e030c0c005402461815006e019004fc83541860a90247c83a01aa0c906181235c18605401b8067f41b40c306082f413d0007f83f41e20e806082f015e0700204001fe0da06182f01700b00206182d815c0a701be182b80e203197030c15c07102780f804d2e05701c409e03e017809b77087c1b40c304a0150068015003001397830f0c12805401a005401a00698043016009e04901c00dc05e02000c802000fd00c305c02d41600a904400b00510007e830417c0b00568280081dc0be05e02c015e0ad055029005c02c8003f01dc0e806182c0158070ff06d02fc15e09c049022bc41dc0e806682c015a070ff07e83c41dc0e805802b40e17807c03701aa0d2062030c10007903b01600a803800c8057701aa0d2062030c0f207502a006402bdc0de067832818c04eff078835c18604eff07883781940c6061813a980f406e830c0fe07b03a81c80cc06402e01500a003400f006402a006f1077030c15e04e,0x13af12a311f210f310000f820edd0e7a0e3e0d800ce80c9f0c3b0b8a0b0c0ac30a870a4b0a0209c6097d08ff089b085f083007d90782070206ea069405fd058d052904ac044803f2039c0339027a01fd01b401780122003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1708 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8522 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank) i else 0x100025200200008000000000000005002400001019002000180000002400100
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8523 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8523 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8523 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8523 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8523 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8523 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8523 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8523 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8523 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8523 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8523 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8523 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8523 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8523 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8523 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8523 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8523 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8523 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8523 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8523 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8523 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8523 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8523 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8523 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8523 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8523 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 44, refAt (1664+i.val)<8523 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1708) : refAt i<8523 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
      · by_cases he6_7 : i<448
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<8523, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1708) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8523, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1708
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26304ee8129e027a04a380ae8116603a601be8211c281414060b6500f0820b413a6013d0108806fc038e01d700e98004c02ba098b01318065c06a30619031940ba610660aa300d18209c0de6007505318178c14ea082f06a5815ac1aae0a050501834cc16ca0837017b8350c03c20d39000780ba413a6013d010882614037e01d700e98057404c60633029c80aa6055201968174c20cc154601a3041381bcc00ea0a6302f1820bc1a96056f05028280c1a660b65041b80bdc019a0d4300f0834e4001e07590416816940b42083b008180ba40752029101a840ba610660aa300d18209c0de6007505318178c0b42083b02d281db40b460595053a820bc1a96056f06ab8281414060d3305b2820dc05ee00cd06a1807841a72000f040d81e040c660631029b8185c0c2a077d01a880e8416c60601030180ba4169603ad84bc8207a06a3083b041b820bc151a0a8701c180e2c073a0d0d000a40ba60e66074503cc820cc03460827037981e7414c60749053a820bc00ea0d4b02b781c6c0ad6075105518355c0eee0a050501834cc16ca0837017b81e24019a073d03c78350c03c2076503b88003c0e2a076303af82a2c0ea60a8d03ae82a240e9e0a8703a682aac10220d3103008180c0c0a074305888146c0eae072f03bc812c4094e073905df81cec1a56050f038f81c8c146e0a83053f82a0418ea03d303c981cdc0e56071302a5828cc19fa069d021181e140f2a072503864068e14ea08330417801d41a96056f02b582a8c1aae0a050501834cc16ca0837017b803341a8601e1069c8003c1372001300928006c02ce01c701908068c0dbe045902f180ba410460d510131818c406a206010301820841696081f007b8270c13ae0979006f8266c0242098501d6820b408fb05a1041d411660dbe0aa305028280c16ca0a19051081724194a09d701a6804f4037e020f041d8057404c60be50318810ae0c22060304108207c13860ae481a6c2a2c15120cb48174c20cc0dbe082f003a8352c0ade0d3905028280c1a660b6500078350c03c208370066826e4002601c7000d80e2c0ad60aa306ab80bdc1aa605e3013182bc40c62035103008180c10420b4b040f803dc138609d704bc8266c130a082d02d2816840c2e083b01d680e0a034708330417801d41a96056f069c8281414060d3305b28003c1a8601e1041b803341372001301908071c016e038b0092829d415460d57017b82a34150e083901db83504062e02630137833f405de054b04118068c14c606f30258818c406a20c3f04108181c01ee09c305c28207a03470a7504198337c19b60821040f80ba406a206d3041d803ec17b2034d01c380e2403460619068040d4610660aa305028280c16ca05e3031981854105a013d0108806fa05d30413053a82a8c14420a2702ee8109408560633023f8116408a9007586ab8281414060d3305b2820dc05ee00cd06a1807841066082f055782aac102a081102a98160c0b02057b02c2820e41872012501908350404c6026f041a8207415460a75003a8267414420a6302ec8298414b60827031882904076e0cc7030480c5c19be0cdb067d8208418ea0433020980abe09a20454803ac350c106e00cd0417820cc0b06083905028280c1a660b65017b807841872032106a08098c106a026f040e829d41546058502bd816040aa60d57055782aac1a8a0075041381bcc0c620cc703048062405570c7506774062609620af4803ac281414060d3305b28350c03c20837006680bdc105e083302a9815ec0b0a0583041c830e406420d410131820d404de081d06a2829d404b60189005b80e2c024a058105a58275c0b0e0d57069c8003c137203b7018b833ec05d202ef063a83104096204a3023e8337c1042007500c7c184417c90075866f82084106a0a03050282d2c10320813041d803ec02320bd900588264c01b6035101a68061400ea038701c4827ec055e018f030c80aaa1883083901db826e404c6083501378207414ea0aa300668280c187e06f303698337c19b6083b04108207c01f604130620833860836042c861fc20e4076e09b90131820d404de081d053a80334155e0aab0501818cc0c620c3f0663818241636041306708337c10420611020d820ec01f60c408670c33840216048f005743516106e082f064e80edc062e0c69867d80bbc18d10c9d853a820cc102a0811064e430e614060a050417820cc0b020b4b02c2815ec0b06058702a98355c1a660b65041b80bdc019a0d4300f0834e4001e08150408830e404c6026f041a8207414ea0d1b06a28351c193b08270379830d4097a0b79064e814621a8f081d0503820e4106e082f04dc80edc00320c610677833ec096e0317021280dcc08260d4e86a2c20cc1a360a750417816140af60553000a8004c18c209b906778209c096206f3061a8318c198a0516868dc267414c20012861cc350c14060a050417820cc0b020b4b04eb8160c10720553069982d94106e02f70066807841a720d41019180cac06660d4500ad80574028a013d06b08353414c20d3905028280c1a660b6506a180784106e00cd0417820cc0b060839017b835040656058105a58275c0aa60d4500ad80c8c02ba01450199804f41ac20d4d041680dcc0b0a057b02c38355c001e0c3905038358c14ea09b901db8006418c20cef067d812dc17220d47068d4358e1066081504088209c14e606f3061a812f416f20d5a86b0c20b4152a0583041c82a2c15120835064080ecc056e02bf04e2820840c420cd0861cc20b410660583041c820dc1a82033301918280c140a058105a58275c0b0a057b02a98207418720d5d041a8320407660d5f84e780ada1abb082704198205410220a770379830d418d60d5b82d1829021873081d0416820dc1a82032304e680edc008e0c390018820841ab306150680431ae103a0c6d0635435161aae0a050501834cc16ca0d4300f0820cc15120a87054f814b414160a0906a2820721aaf0a050501834cc16ca0837017b803341a8601e10419834e4001e082f055582ab41aad) (ReplayFast.packedGroup 2 0xa89030a8284c0a8104238535820dc04de0aa305028280c16ca01e102e38108c0b420615041d818ec0c660d0101478202413ba03a904e7812c6062602e9819980b02034708330417801d41a96056f02b582a8c1aae0a050501834cc16ca0837017b803341a8601e1069c8003c14ea01a304138298c0de605e3017482084084605a5030a82f9c1a02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9c100188011c00a60323029cc00541a1603148211c20dc04de083305518281414060b6500f08108c09a2082d04e9804f402ba016701958346c062606f502f1413461516) (ReplayFast.packedGroup 0 0x1a382b5815bc0346081d01378108c1042))))
def a0 : List (Nat × Nat) := [(58,0x3e01ba0c3030015006e019), (196,0x80030416a0b005682a4140040), (199,0x3fc1e20e807082c015e070), (209,0x1f00f107403841b80d906b03541a40c406181e40ec06002c015009203801b806402c008), (340,0x14e07783380bc050027811805e00e), (341,0xf806c03541860b404e02600a8019), (343,0x5d82d41600ad055029011802c), (372,0xbc82000e206e03601a00a0030), (422,0xde068030c11c04e), (424,0x8003c41d00d005802bc0e006f), (470,0x6182b009a00d), (533,0x11007f83f41e20ef076830c0a004f0268104040008), (556,0xa483580ec05e02c015c08c016), (574,0xe106f833c18607e), (593,0x6b03200ec06802f01600ae050024811802c008), (595,0x6b03200ec06802f01600ae050027812402c008), (600,0x7c02000f207603881b80d806802c0140070030), (616,0x1e20de068033c1860af), (668,0x2f011807c03701aa0d2062030c13007903b01a00b005401c006402c008), (1588,0xf806c035418609903e81e40ea054), (1589,0x9404001860bb05802a014006802000e006e008), (1614,0x1e20da06c030c1520a004e02640c0040), (1648,0x7402e016e0b005782a4148028), (1677,0x8c038414205801c006402c008), (1698,0xbc03e01e20da06c030c1520a004e02640fa07603001600a8038), (1699,0x4601f80f807403601860b004c81d80b805802a0134082038014006402c008), (1707,0x3e01d20c3030015006e019), (1708,0xf1067830c15e04e), (1709,0x70837c1b40cf05d027012408a), (1710,0x4a01e20da06c033c1860a805002700d006002000e006e008), (1711,0xb803c010007103601a00a0029), (1712,0x2e00f007083741aa0c303c81a00a004e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88304458075c107605a10416804f411260895044e822a4116208bd046182324119e003b04408044411ee0ac70479823bc11d608e704718236c11aa05f302f680574133a0834801dc22dc115a08a305448281414060d3305b2804f41126089904478218c10d60871043c821f41a72000f040c82a3c101e0aad040982a2c151a0a8704428221c111a0891043f8225c1112087b044f822940262012f0439821d41156089b0436821bc1172017100b78219c00de08af0430806c404a201b300db827b412be00550150800ec060a0baf012b8095203af028104bc82724137200fb01d38319c024a012901b48006417060b9080e4c205410220a41025f829cc13720a6302b68281414060b6500078042c09d60b39063b80fa41076082101808084c074e010501c180e2c002600190503806be18c2040e8082c0a9c05220c328004c20cc14c6082f003a815b407d606ed02f08171c0b0a057b06a1834e41a6601050004829cc097e0d3c8004c1bb414c60a03050281604169609d702c1820e40b0a057b02c382d9403c2000f040a82044103a0009000a834f4096a04ab02608208c09de051b00c5829040b4e0a53041d8168c140a0a0305b280c04103a000f041680844037e01c700eb807240026098b04cc8065c008e02a3015283172031700ef040e831ac18da04cb00308207c030f0979014082b9a002b081d02c1820e4133e0a770534820d410420c8100188011c059e0c0d015e820ec052a0d488004c1bb414c60a05050182d94155e0aad040a8204415160a8900a28050c027a082d02d0816940b46083b052080c0400120a1b053b829a40a7a0821015381892001309a9050182814169609d705b280784001e081905478203c10260d3d0635812d40982005300c580724104600150009807040016000904c8826bc12be024d000e8268c13ce01af00c380614025e01578139827b2020b074904198298c105e007502b680fac0dda05e103ce8280c140a05c702c082d2c0eae0583041c81e5c0b0e076902c2815ec0e7a0d3305b28350c03c2076503b8834e4001e071503b181d7c15160753054681d741512074f054381d34155e0aab040a8204403aa0d3d00ab812fc096a04ab0260832bc02a6013d0393820740e720c75039d81c6c0eee075101e8820b404de02690389815340b4205a502d181e340f0208350319818c40c82066103cc81db414820615029b8185c0506060903c281e2c099607330410834ac1466077d03bc81d0c0a36010503918110c0892044d059b829fc0e8a072b038f81cb40f26073703844075614e60a77040e809a41069015784198298c105e007502b680fac0dda05e106a18280c140a05c702c082d2c13ae0583041c816140af60587069982d9403c20d39000782abc155608150408834f4097e04ab0260832bc103a0269041a818c40506060902778146c0996044b0520816ac0b4e0a53041d828cc060203d100df8055c038e01d500c181756132200128277c281414060b65040a8204414aa0b39063b8290410760821027780c04042605bf80188073e037e01cf005740fae1a860a030502820bc106605c702c082d2c13ae0583041c816140af60587003a815b41a660b6500f0834e4001e0aad0558828bc143a0a250515828c4153e0aa302df82a540baa0835041683204027a080903d980fac04c60269013582074097e0427033a830dc060e049b032b40fae140a0a0305b2804f4106a01e10007820541022015d00b3805a405b609d301d1820ec16720c37061082df409560c6b01f58004c148209af02084274e106a02b7015f82664138a028f000982084107604fb05be41ece106a09d705028280c16ca01e104e880eec0f66015d04cec0b6c056d07b3841a80eec13a209b904eb8281414060b6500f08003c15560aad055882054102202630134809ac103a04bf033981094084e0675031f82efc060e049b04118195c1a560b93007082ce406d2036101b8804840a460013015d803dc087607b3023642026106a0a03050282d2c13ae0839041782aac151a0a870413826e413a203bb06428153418c2001900928059c19b6011700ae8207c01c200e9013482fec0e1b0823034ec104c103905c78419820bc00ea056d05028280c1a660b6506a1807841a72000f054682a1c0a9e05510571831840c7a064104118311c107205c702f18177c189e0a2b051882a7c15460a950416804f4042209a1041a81a7402ba0269013581c34104e09b904e880eec01c200190397c0494022d070d840e83184140a0a0305b28003c155a0ab1025f8109c181e0307024d806fc0cae01c7035b800640deb09b9028c41a7618c20a05050182d94001e016700e980054003201bf01fe80f5c1372030104138145c0a32083b02cb833120bc70a870417815b4151a0ae30411815440dda0c5104134171e10660a05050182d9405ee066b02ef8313c15460a95041a820b404c603b3009e808440a73031d00d1c0cbc037d007585028280c1a660b6506a18078410660d390007820bc106e00cd017b801d4034608350131827740bc605c7054a820b4027a015d0195814e4062a056f066e4171e140a0a03069982d94001e0d3906a1820dc019a02f7003a8068c03c2083501318178c0b8e082104ee820cc105e0a8b0544835540ade053900ae804f4105a0a13029f814f40b420621041d80ea4183e060581898266416110539841b820bc151a0a8700b380cac0a7105e38419820bc153e056b06aa4171e106a09dd041b8098c03c2083304178171c0ade0d55066e82a54062a082d02eec0cac171d05c7841a82774106e026300f0820cc105e0a8d05438171c0626031501e180ea419fa0827041d8152c14c605530630820b4002a05d9809e8172602ce015c82e3c20d4138a09dd01318078410660321019580ccc1a36001300ae826e4027a082704168154c107603a905a94154e152a06d702a0c16840bc5042384e28040c167d01a3803a8355c140a0a03069982d94106e02f700668350c03c20833069c8003c105e0a8d05438068c1a95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3eb0376817841a860a0305028171c0b020b4b04eb8229c0b06083902c2815ec0b0e0d3305b28078411760d39000782abc15560815040882a24148209a900e48148c099204cb053d829e41046081f04e4825e40502086901e981824107a08df041f82b14108208dd04218234c108e08cd04258231c10a208c1042b8217410c6086b0438821e410fa) (ReplayFast.packedGroup 1 0x2578291820b4107600f3009e80c0401f603a700df8316c18a60397041a831cc0705003b803a812fc10ee0a7304198298c001209b90427820bc0ada))))
def a1 : List (Nat × Nat) := [(4,0x6183040c005402000e006e019), (10,0xe106f83741aa0c306082c415006802800e006e008), (29,0x1860c105482780d006002a00e006e019), (58,0x1f00c3030015006e019), (130,0xf907083401860b005481fc0de02f), (171,0x16203e81c80da0660320134084022), (195,0x12c05601f409a03c01a80c005a029), (197,0x80030c1820bd05d82c01500a003e81a009a04001c00dc06a008), (209,0xbc83580ec05e02c015c08c016), (215,0x1b00d506182e014009904b0220032015), (228,0x7c83841be0da06b03541a00c306082fc15209e04e01f40b004101c00dc032008), (231,0x6b02d80ec05e02c015c08c03e01c00dc04c016), (234,0xc306082c40d2049), (235,0x10007e02f81760b805802b014007f03e81700b004d02080e006e035016806402c008), (299,0x4001fc0f906b034019c0c306082f81700b005482800fa05e02c015c09204101c00dc040016), (501,0x34418606002a00e006e019), (529,0x9702b80fe07101b80bc04c00e), (668,0x6b02000f207603a01a00bc05802b8118070016), (672,0x8003fc1c20dc068033c140060), (681,0x3fc1c20dc0678304140060), (735,0xd605b01d80bc05802b811807c03801b80bc052016), (739,0x37018606002a00e006e019), (740,0x8c83200d0058028012408c008), (746,0x8c02600b003800c805801a008), (748,0x11906401a00b0057028013c092008), (750,0x17906401a00b0057028013c092008), (753,0x4041f20e106e030c0b005401c006402c008), (770,0x7c03c010007903b01c40dc06802c0140070021), (846,0xc305a82b414a028), (890,0x80030417c0b80580280042019), (902,0xc30568294068028), (919,0x8c830010004101e00e0060020), (1230,0xa483c010007103601a00a0030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x583041c8161c00ea056d069982d9403c20d39000782a34150e0835064080eec190a054d063080064024a02c9001d8045c056e00fb0070817dc04c6083b041181b3c09720672803fc0024104e09b906a18280c140a082f04198171c0b020b4b04eb8160c10720587003a815b41a660b6500f0834e4001e0a8d054382074139a007f041a8320407760269064280adc0a9a02c90676401fe00120827040e82734001609b901f58350c14060a050417820cc0b8e058105a58275c0b06083902c2815ec0b0e007502b6834cc16ca01e1069c8003c151a0a870373803c400fe0c8101dd809a4190a054d063080064024a005300e380b2400760cdf002380b0401f6082100548186410760d01005ac16a40167013d00df401fe140a0a03069982d94001e0d3906a1807841066082f003a815b40b8e057b02c28160c107203eb00048002c104e081d04e681b9c01e209b902c082d2c13ae0a8d05438075c007601250093804b402da01d101c98004c00320c6102a6818fc104602610410800c4008e0ac30026809bc00fe00b5005980c1c095e06748130c281414060b65012e820ec0602021301d3806fc179e013d0680409760b420611041682f94027a05eb02f78057203af06e704e68280c140a0b4b04eb820e4155e0aab040a8204401f600fd007b820ec104205a102d381844105a0a4105f2818d4027a05eb02f780a0c02ba060900b48048e08660ac3001b811c201e3082704dc820cc102a081102f08286414b60d1b052080494007600fb007e803dc1076082103088017e08da0a85035f4002e07d608330417801d40ada0d430516803c4103a000b002f809a40bc206e7041a403c6133e00090413826e4105e083302e38160c10720587003a815b4140a0a03069982d941a8601e1069c8003c151a0a87053a8299c106a0821064080eec01ee011906428049419da054c802fc267c0012082704dc8350c14060a050417820cc0b8e058105a58275c0b06083902bd834cc16ca01e1069c8003c1a420aab05568207400160269012e80984106a094f04a4829c414d60955040f82084129a09790072803dc00620947008f8048c024a012704cd82e340032004d04c0825f4105a0c6104b18008c0b460d2304874002e133e000904138350c14060a050417820cc0b8e058105a58275c0b060839003a834cc16ca01e1069c8003c1036000b007b8208414d60835064080eec056e02d905e54002e133e082704dc820bc0b06083902b682a34150e000b0411818fc0a9a0c61000c80156024a003b808f803c40231000b840e8267c104e09b904178160c10720a8d054380384023e0125009380064008a0c61001181534103e0a7106264002607d60d43050182814105e083302e381604169609d7003a815b41a720a630376817840076000900ea8005200130009001d82074139a09b904198298c105e007502b680fac0dda05e102e38160c10720a050501834cc16ca0d4300f0834e4001e081905478203c10260a8d002a8017c105a05a102d2820ec060203a700eb8208c01c201210092807440726001900df80704070e000b00a2832e203af0a050501834cc16ca08330531820bc00ea056d01f581bb40bc2005f0416816841076030102e3815ec102a081102c28168c1482000f069c8350c0012003b040e8273400aa01d704dc80784151a0a87031f82f540a9a05230630813ac18ee0019041080af6016e02578018802ba00bf0a050501834cc16ca000f069c820cc1a86007502e380fac14c6082f02b681bb40bc20009001d82074139a005500eb826e40b0a057b02c08160c03c20a8d0543804f40422005f0411818fc0a9a0c61000c8071c037e02f7018382dfa00bf0a05050182d940422013d040e827341372083900f08003c01c2005f041d80c04074e01bf00e88048200bf0839007082074139a09b905318280c140a0b4b055782aac102a081102d382ce41482052302658207c12f2028100118182400b6005f00308004c199e0bbb03d882bcc106901d784dc81bb414060a05041781604169609d702c1820e40ada01e1025a81304195e0823000980384024a01a5009080eec074e0835041d818cc0b5205a100e5c184c0c22082d041080726027a011184c28065a00ab0009001d82074139a09b904198298c105e007502b680fac0dda05e10501828140b8e058105a58160c1072058502bd8161c1a660b6506a1807841a72000f040a82044151a0a870088803ec01fa010d041d816a40b4205a7041682904027a00550291812d409820caf04118004c18ea036102a68190417260355041a806de05060af2802ac2074140a0a0305b28132409960823040f825e405020023002d801840396004d0021c02a4037d003b84198298c001209b90427820bc00ea056d01f581bb40bc20d430501828140b8e058105a58275c114e0583041c816140af60587069982d9403c208bb069c8003c155e0aab05478204c102a0811054582a3415120a73025f821dc04ae0a4100e4800ec1352052302fb8132409960a7b053e829e41046081f05df8272412f2028100eb821a407a60609041d820f411be05a1041f82b14105a0841046e804f4108608d304498211c119a084b04638214411820857042e8218c10d60871043c821f41106088b044a82274115208b1045e8230c119208cf046b8238411ca08e904768010c11020111047b82b1c11e608f50477823c411d608e704718236411a208cb0462822fc116608b50455822bc114209e90500806c41136034700b880d020087087704238212c10a20857042e8218c10d60871043c821f415120a050501834cc16ca013d0449822dc115a08a3044c8223c03c20d39000782064151e080f040982a2c151a0a8704438221410fe088d0448821ec112e08890439821d4113e08a50098821b410de08ab044d8219410ce006f045c805c402de085f0430822bc10b2085b00d88214c10aa01b300db821340086095f002a82124084a0d1d01fa8211204af04bf053981bb414c60a05050182d940b560a5502d18169c04ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e10419820bc00ea056d02e3815ec0b0a0583041c80fac0012000b00e881b9c01e2007f0413826e40b0e0815040882a34150e0c8101dd832140a9a0c61000c8049400760117066d8337c01f600fd0070803a4103e0821041d8208c0826061102d38345c03af043305204074600fe00090413826e41a860a030502820bc106605c702c082d2c13ae) (ReplayFast.packedGroup 0 0x2618007834e41a86))))
def a2 : List (Nat × Nat) := [(4,0x30c18206002a00e006e019), (5,0x30c16206002a00e006e019), (29,0xa003000fa04101f00e0060020), (33,0x2ac0d602f01600ae04601f80dc04e016), (42,0x8c83000fa04101f00e0060020), (47,0x4001fe0ee06f02f81760b005782380fc02e), (63,0x30c15006002a00e006e019), (89,0x15606b01d80bc05802b813c092016), (90,0x5581fe0e106f83580ec05802b813c092016), (120,0x4001e20de06d03601a00c306002c013807d0300160070037018006402c008), (136,0xa703380dc05e028013c08c02f), (145,0x9403e41e20ee07482f81760b005782b407003701800b8052008), (219,0xff07883a01a00b003e81c00da04d), (228,0x14e06701b80bc057028013c09202f), (229,0x29c0ff07883bc19c0c302f015c0a0049), (232,0x78030c0c005401c00dc060019), (235,0x6d02bc15a0ab04f027012408a), (299,0x13605b01d807c03801b80bc052016), (302,0x5201fe0f907883841be0c305802bc0e005802b8140092008), (304,0xc303881800ae05401c00dc060019), (350,0x11905b01d807c03801b80bc052016)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd000b814dc002602350417818fc09de0a8b054682a24150e06e902f7818540f3b056d038d830ac0a9603dd03ce81bc604520ba3010181bc20f3b0a050501820541022081b01de80ec416c6083b026c81a9c09060771834181cce177a0b3c838dc2a2c15120227011680ec4040206f18102819861a0a083a830ac335c0a8b026f0339404e6133e09cd0005404d6103a000904dd834e4140a0a03069982d94001e01dd000b814dc002602350029820bc0c7e04ef054682a1c008e00450018800cc10420a6900058151418c201350571830ac0272083502d580804045a023102c180ef4107101398615826ec0026023501e583244044e083903f3832041a7d01358164808d402ce082f027782064151e080f040982a1c0ada057104148056c02ba09f304b3804f412be0139009a816ac106a03cb02e3c089c0b87017b015b416ae1ab2082c82a2c20bc09de0a8d05438152c0a9a0c2b02b68089c045a03cb01d880804106a083b0308834020a6f082f031f82a34150e05750275c0f640a9901d5853b820d414e6081d00ea809b4085b0bc904144002e105e063f0004813bc002e0a050501834cc16ca01dd04dd834e4001e0a8d0543814dc0a96054d0615815b40aea0013011a8002c044e083b0378813ac085a0a4b0696414de105e063f0004813bc140a0a03069982d9403ba09bb069c8003c102a0811054582a3415120a87040d80f7400fe01c7011a813ac1076030101018002c037e0c2b02a8815b40ae20c1b0114820a4106a06f700fe804f416c6082d026c81a9c16220a97028f82cdc1432053e8275c20bc0c7e04ef03688053c09d604828277c276c192605710414413ae105e0a8d0543815b40af60ae28241c0b24046a0a0505018206c085a04830116808a403fa0b63026c8135e0d0206a68241c281414060a8b05468206c0402020505b8805140d020b628216c0b24046a0c2b02bf82a94045a083901008051200170a050501834cc16ca000900ee826ec0406022d011880eac001500cf80ee826ec174602290066c0814028900c984e38276c106a03b906504031604d202b6805fc0eac1655006985028280c16ca0aad055880c1c092a06b5032b4005e140a0a03069982d94001201dd04dd834e4001e082f055682ac4151a0a87040d80334018a00cf0064802fc106e0827040e8208c1a6e0a73031f8276c0016001702a5801fc00360069011a80b24085a083b01808080c18360229041a81bdc074a05ed05b18303c09b20657024a8147a085b0827040e829cc0da2042d028c8147c144e04d9026a8120c084a0839040f817dc0bda08350221c272c0885042d841381b44103a0a73054582a240a0604f5027d834ac1042042d028b82864144e0a2f021382c1c163205f7041a8207c176204c9841680d3409570545029e410b6103a0a73026c8135409060839040f810b4137e05f702f6820d4088703b9064f4053e104e0815040882ce401e1001780628209c0192081d0539802fc104600cd041b8033c102a0811000b81b44029e0d2d00788135c1671014f800b820bc00120c2b069980334018a00cf005f8208c104e00c9040e829cc00160837069b8276c140a0a0305b28077413760a8b0544815fc154a083900a780804105a0d0900a28183c05c60835011ec0ee4044d014f8417815fc10720aa50066820dc018a0827000b81b4400120c2b06998033c017e082300648207414e6000b069b8276c0c7e0a05050182d9403ba09bb069c8003c151a0a870116808d4048e024b0171801fc0a9a057100a2804f4037e015d0183817dc0cf50145854582a24105a0d09030e8183c0c3608350410832fc0772009b84e280aea002f082f0004830ac1a6600cd00628033c017e0823041380324103a0a730005820dc1a6e09db031f8281414060b6500ee826ec1a72000f055682ac415160a8d054482a1c107603010101808b4046a0249012580b8c037e0145009e820b400fe054d02ba8005c1a3e023d02be815fc154a0839068480e94029e05ed03748185c0cf60ad3004d8195a029f0a03050282d2c106a0cbf01498060c029e02be811ec02fc105e0a050501834cc16ca000f069c80024137601dd041180334018a00cf041380324103a0a730005830ac106e0d3704ed820ec0406022d011a801fc0602024b00df805140c7e0a8d0543815340aea0017068f804f4105a024901e8808f4134a058d02c58292c19fe083905a58145c12ca06e900c1832fc1069023d869980314104e00cd0067802fc104600c9040e829cc00160a05050182d940012083b0101820bc106e0d3700078077406020c2b04dd8276c045a024b00df804f407a20d39011a801fc028a063f054682a1c0a9a0575000b8347c105a014300e0808f40492036f040a8204407ea06db037881ba4107208350660832fc0a4204db05ea8135406aa035904d38207c13fe0d0304e5827c400b503f584168209c102a0811007882de40a2e0d3d05208136414a2059101f5c2a44069903d1850c828bc14b2039782dd80d3201e30827040a820440a32051f026482ef200ff0c6101ec8005a001708370417818fc104e0a05050182d94155a0ab1040a82044151a0a8702b68298c0dda0ae3028c8002c0cf1007581838195a00130a050501834cc16ca082f055682ac4102a0811054682a1c1066007502b680024019a00c5006780324017e0827040e8208c14c606ed05bf829cc15c605190005c0c1c0af60585024a82ce40cad0009803a8281414060d3305b28350c03c208330007820bc0b8e0583041c80fac001208270005801fc01e209d104e1820d415be082101a3818440c2a0619041d820b4060203a70107804f404c3038300e8c0e5c037d00f1803f8002c0012082704dc80fac105e083302e38160c1072058502bd801d40ada0a050501834cc16ca0d4300f0834e4001e081500e8817b40dce00f102e18098415be0347001d804940026001902628281c18c2040f052780fa40f4e0361824e819d2068f00fb007b820ec05070611041040986140a0a0306998098416c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa87009a829cc001600cf02f681ba40f3a077083d9c183c107507718417818fc09de0a8d054382b8c0ce60c2b03f58120e078e02268067c04d414e6000b0004826ec1a720a050501834cc16ca000f00ee8005c0a6e00130164820bc0c7e04ef054682a1c106a09d101e58033c0ada06ed03f582b8c0ce60c8102fb80ada019f0009009a829cc001603cb04dd834e4140a0a03069982d94001e01dd000b814dc002602c9011a820bc0c7e04ef040a82044151a0a87040d8306c044e083b061581b44090600cf02a582d8c07ba04d903b881a9a0273068305de404d6105e081d009c804d40f6608350404c09a404da0d35041441ece103a0139009a807540016000904dd834e4140a0a03069982d94001e) (ReplayFast.packedGroup 0 0x2e16ca000f00ee8005c0a6e0013011a820bc0c7e04ef054582a341512))))
def a3 : List (Nat × Nat) := [(4,0xc3030015006e019), (5,0x1f20d606183041700b504302100c205401b8080032008), (11,0xc302a00e406e019), (52,0x1ee0ef06b030c17e037), (58,0x7f03dc1e40e606b02d80ae037), (63,0x2300d506182d412a058010006402c008), (77,0xb803c010007103701b00a002f), (95,0x16007001fc0f206102c015c0a0020), (98,0x17007802000e206c0280124060029), (100,0xb803c018607d030812405a029), (102,0x17007f830c0fa06102f815c0a004e), (120,0x8003681860be05c02d4160040), (156,0x7f83f41f60da060828412408a), (162,0xb803fc1bc0c303e81840a004e), (167,0x10007f83681860b805a82c0138040), (232,0xbf83580ec05e02c015c08c016), (234,0x618304162069), (286,0x16007001f40e206102e01600a0020), (304,0x7f035810007f03b01b80bc05802b811807c016), (321,0xff07883bc18602e), (419,0x1e20ef061810407e037), (432,0x10007c83a01b00b805b825c0f0037), (459,0x1fc0e006d03581a00c304f02380bc04e), (488,0xfe07003681ac0c306082840bc04e), (501,0x1bc0cf066830c11c04e), (506,0x10007003741b40c305c02d41600a004e017009c040), (534,0x74030c162048), (545,0xb803c00fa07103401840a002d), (577,0x16007001e40c205c02c0140082020), (597,0x7f837c1a00cf065031811c04e), (612,0x3fc1a00ca063030c11c04e), (619,0x8003fc1fa0f406e036c17807c), (629,0x7a03601aa0d206202d4132054), (631,0xf906a830c0c2051), (667,0xf906182d4132054), (674,0x10007c83d01d00d805c01a4092029), (725,0x78830c15e04e), (737,0x2e00f004001c40d005d028013408a030), (739,0x2e0160078038010007103401840b00500268114060020), (778,0x10007c83d01d00d806182e00d2029), (816,0x3c41bc0ca063030c0fc04e), (888,0x16007883801940c6061826010006102c015c0a003801b8080032008), (909,0x5801e20e006181840b805802b8140082020), (921,0x8003fc1fa0da06082e81700b5058027012408a), (985,0xf1077833c18607e), (1028,0x1f20d506181c40d2029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79f80d7820bc0aea000b04118005c140a0a03069982d94001201dd069c8205410220a8d05438206c079603b901d780f34104e0b63041d8297c0c7a054d02a88318407ae057f05cf82d6400a60cc28138c06bc105e05750004813bc002e0a050501834cc16ca01dd069c81e9414c207b9043a81f1c107203bd01d280ee4104e083b041a82e6c09f60821069581ebc04e20a0703cf82c1a0f5f0a6103e181ef40f47085b033a409c6103a0c8700b480b3c10d2082d02d080512035f082f02ba8002c001204ef000b8281414060d3305b28077413760d39000782ab415620815054682a1c10820271069b8281c035e0845031e8190410720863011a8092c05c6001906308153c18560cd3052f8103c0f4607af02f681ba40cea0307024e8195c016603e90527805120f5f0a7301258208c140a0a0305b282aac102a0835029d817dc04da0425021382efc09320d2b01f4828d4147a0a0f02c882d1c1522082d005980c04060e083b03d4c1b440ce9053b841a820e4140a0a0305b28217c0a760d2883d1c281c140a0a0305b28003c102a0a890543817cc0a5a07a3054c80fa4146a0a3d02c8414ee106a02e3012380dbc10720a05050182d9415160a89042f821a413a2082d0509832fc057e03550310803bc0a760b2f029080814088b0aa5052a816ea035f0271050382104105e057500048281414060d3305b282ab4156207a503cf806bc14ea05ed03e081b9c15460b07056f819d410b20d2a80d7c20bc0aea0875041c8002404e2079f053081e94140e084100058208c002e0a050501834cc16ca01dd069c8003c106a01af02fb81114104e08550539834ac084d04458417815d410ea083904dd82a34150e07af04e880384022e012501b48006418c2054d062c8153a035f083503cf815d40f720a6103d28281c1a6e082302778281414060b6500ee826ec001e0aab043b8209c0dda07a905398145c10420d2b04e2810bc177e044500d7820b404020869009e821ee052a07bf84c2806b6035a019680d7c20d414c20a05040a82a54197e0a33015b82844059203e900d7800620f5308270376815d40f720a6103d28281c09de0a05050182d9403ba09bb000782ab415620815054582a2414ce0b7d027d81ea409f2083b01f480c040406040f032b831840cf2001902a480e2c02ce0235065380e0c10d20a25050a81efc10f3053d0416421de03ba09bb03d7805b210eb082f054682a1c0c7a087382c18154202db083504e880384022e016d016c821a410ae02b68138c2104105e057500058208c001204ef000b8281414060d3305b28077413760d39000782a34150e081d0138821140c7a0641041c8218c046a024b05cf831840a9e0c2b06698297c10e201d50136820d40bde06e9066b819d4060e00b3041682a5c0c6206330663801a417c205188059c08040165026d8134809b419ad08718123808ec103a0a8905438219c190e082102d5821a410df0aa10436c282410d705eb0296421a6171e08288433c0b8c0476081d054582a1c106a09cf042f80114056e0023013b809ec15690865854c814c210c70a8b054482a1c044e022905ca830ac040202050415820b410c30a910299814fe142a053e842fc20a4106a0247017180574056e013d042bc32fc105905fb81148306c0402083f041d409c6103a08410417815d4002e000904dd8281414060d3305b28003c155a0ab103d2829840f72082902fd8208413820031042b809a404e208350373819d4060e0657042d81ebc01ee0cdf042ec04b4015d085b841a8209c03aa0be7003482e6a10af0829040e820bc001204ef000b8281414060d3305b28077413760d39054682a1c008e0053011d805a4059e0b9f00ae83184027a054d02a7818f4185605c5041c808c4028a0203041d417ee0012082f02ba81ee4105207a5040e8210409de0a050501834cc16ca01dd069c82ab4156205fb03e081b9c154605ab053580804027a085700ae817bc0cea0633042cc0c1c0c220656842bc281414060d3305b28002403ba09bb041782a34150e0167012382e7c19ea023082fdc0024105e057503dc820a414c207a5040e8210409de001704dd834e41a660aab0556820d4139e026902fd821540f5e0c7d06158176c0b060c810642819ca10ab0a05050182d94155a0ab10413829a40dda0519033a813ec00e907b9854482a1c0f720a090429c2a7c0a5108418417815d4001204ef000b8281414060d3305b28077413760d39000780bdc0f8607a70420820741a6e0a070422819041096031d0131820d4160e0d2b02d58080410a3013d0427c08a4109b024b00df4212e1376082f054682a1c06420331067c41ede0f6e084984e88211e01c201168422c26ec105e0a8d0543815340aa20c6106158210e079e00188420c281414060d3305b280bdc105e000902778005c03ba09bb054682a1c1082064103378335c04de031d019080cc419ee0b9e8420c281414060d3305b28002403ba09bb041782a34150e054d02a88318418560b9f01e7c08d4044d000b84178002409de001705028280c1a660b6500ee826ec1a72000f054682a1c0a6e00130092808d40016082701e7820d413a203cb008c8337c01f60821041d820fc04020ba30118815b418560ae2841fc2a2c1512082d05098186c1766053a81e7c002c104e000904dd834e4140a0a03069982d94001e01dd000b814dc002602350092820bc09de0a8d054380f3c15c60c2b038d8160c107203bd066f820f60462063f8410808040b5503cf80058209c001209bb069c8281414060d3305b28003c03ba0017029b8004c046a01c700b380494105e063f027782a34150e056d02b881c6c10520c2b02a580f74026a03c701de80f3c07620219041d81394027a01bf00ae81e76060e05ef033d413961406081b050282d8c104e0815040882a2c1512082d02d582a5c0c1e0821029e8342401ee09c30508816cc023e0a41027281dc60d0606a6809ac26ec001e01dd00098049419be0ba30067c16ac1041000b8004826ec1a720a050501834cc0015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x82f02ba8281414060a8d05438206c079603b901d780f34104e0b63041d8297c14e6063d06108145c0aa204ff031fc15fc1a6102718138806bc105e057500058208c001204ef000b8281414060d3305b2807741a72081d03cf820d40dd6063f0185817bc0ce60675031e820e403fa03bd01d28209c10760a5f053b82e6c0c9204fb0281801a41042063304e0800c4152e0ceb05ba418fe103a079f041a809c4035e082f02ba8002c1046000902778005c140a0a03069982d9403ba09bb069c82a34150e081b03d282d8c0c7a054d02a88318418560b9f0029808d4190e063f011641e96103a01dd00fe80ef4074a0827041d8297c173604f5027d8140c104209c100188321c16ea02cf0066c08040199) (ReplayFast.packedGroup 0 0x3d2c13ec00d20b2f031e834ac1a2a06370223810c20f3f))))
def a4 : List (Nat × Nat) := [(5,0x3e41860b805a815006e019), (89,0x15606b01d80c205802b813c092016), (102,0xb803fc18607d030817c0ae050), (103,0x78830c09c02e), (154,0x7883801860c004c02000c205701c00dc032008), (182,0x3c01900c306002000fa06802c015c0a004101c00d4040008), (214,0xa483380dc05e028013c08c00e), (215,0x7c830c170099040015006e019), (310,0xd806181c40d2029), (312,0x7c830c1700a804c815006e019), (487,0x8c838010006102e01600a0020), (546,0x3f81c00df06e835817e05e), (626,0x5002000ff07a03c41b80c306002d413807c02700e006e020), (669,0x16107e03c01c00dd06b03201860c105c02c014008003a01a00c205c02c014006a008), (671,0x3781a00cf065031811a04e), (765,0x5801c00c305782000e206102c015c0a0020), (799,0x3f41ba0d5061830417a09e), (952,0x8003fc1fa0f406e02f017607c), (974,0x2000f907a03c417007803b81a40ae037), (975,0xf906182e015209904081c40c2054), (977,0x4001fe0f907403841b00d606182e014007803801a4080037), (978,0x10007f83e41ee0f507883a01ac0d5061830417e0b805b02c01520a004401c0080037), (980,0x7f83e41ec0e806c0304170078), (987,0xa003e413208003e81e40e204101c00d4040019), (988,0x3841b00c906182640c2019), (991,0xa483380dc05e028013c08c02f), (1054,0x5801e20c304001840b805802b814005c020), (1055,0x2c00ff06182bc10006102c014009c020), (1057,0x7002000c205c02c014007002000c8058028008), (1058,0xf4070036018608003081600a805001c006402c008), (1059,0x14006002000fa04101c00d4060020), (1060,0x14006002000fa07102080e006a020), (1061,0x179070036018608003081600a805001c006402c008), (1062,0xb083580ec05e02c015c08c016), (1063,0x70035810007603081780b00570280118040016), (1064,0xe006b02000ec06102f01600ae0500278124040016), (1065,0x3841b00c90630310110048), (1067,0xc303e81c40da04e), (1070,0xa082d80ec03e01c00dc04c016), (1071,0xb083c01900c304001f40d005802b8140060008), (1072,0xde06e033c19a0ca063031009c04c), (1073,0x5801c00d506182000fa06102c015c0a0020), (1074,0x3b019a0ca064831011804c), (1075,0x161078030c15008003e81a00b005702800e006a008), (1076,0x148064030c0d005802b814009e008), (1077,0x7c83c41b00d00648318188088), (1078,0x7c83c41b00d00648318188099), (1079,0x3e41e20d80648318188099), (1080,0xb083e41b00c3054026410007d03401600ae05001c00dc06a008), (1081,0x7e83d01c20d806a8348188054), (1082,0x1fa0f90708360186054), (1084,0x3b81a00ca063030c11c04e), (1085,0xa483380e205e028013c08c02f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cb038d820d2034b082f027780774137601fd01df80ef4074a03b90413820ec106a0a77025a81304002601a5011a80b24019a022d02b682a8c0532066d066b818cc0397060f00e5404d60016082f0004813bc002e0a050501834cc16ca01dd04dd834e4001e0a8b05448206c026a0b630185815b40aea0ba30009820b4024a023501148080c040a083b0684820fc0c1e082103d1809c20617082f031e813bc10ea0844809ac20bc001204ef000b8281414060d3305b28077413760d390007804d40ada057505b98218a026b01350005820bc001204ef000b8281414060d3305b28077413760d390007812ec0026012501c58006c038e023501648218c0dce0aa3018580fdc0532066d066b81e740c660617033d81844103a082103d1c12fc19bd079d853b829ac0d4f0cdf0410419ee140a0a0305b28185c019a06110307808c41042082d061582e340c43097b06534185e140a0a0305b2820ec060202030059820b40b56061700818208207ef000b04178002409de001705028280c1a660b6500ee826ec151a0a87025a82b8c19be0c2b041e40c2e024a030b01fb412ee0016082f0004813bc002e0a050501834cc16ca01dd04dd82a34150e04c5026080ff40976081d0413815340a9e082304e68038418560117066980b64046202030066820ea026b000b000b800241a720a050501834cc16ca082f0310815d402690621841a8002c002e0a050501834cc16ca000900ee826ec1a72000f0009809c4024a030b825f812e4104e08490411406be13a20116809ac20d4105e04ef00ee826ec151a0a8702628130407fa04bb040e8209c0a9a054f0411809b418560c4d04338089a0017082f0004813bc002e0a050501834cc16ca01dd04dd834e4001e0a8b05448206c001601af00098014c02ce01c7011a80b24026a0621041a81a9c16c6063d014c815b40ae207a3041d80c2c105a05ab054b8183c0a7a0821050d82f7415e205ef064440c2e105206eb05028280c16ca0869005980c2c0f3903078183819ea0f4701dd04dd820bc151a0a87010180ec4045a082706158152c18ea0a5d0358c1384162106a7841a81bac09de0a05050182d9403fa03bd01d280ed4107606a7041080334045a056d041a8209c14ee0aa3053182e6c0d620c8902f682f7400d206748358c209c14c6083502f781e8a0d4f082702d5813ec04020b9b0531808b20c43082304178281414060a8d05438206c079603b901d780f34104e0b63041d818f4053205710414832ec0a3e05d302a5831d4147204e106964174e102a081102e8c15fc0aab058d059c414ae105a0a8b0544801a40d6e0d08828fc209c105e0a8d0543814640a3e0a5d052c831d41a62057f02a540a66105e0a8d054381534195a0550809ac002413760d3905028280c1a660b65000780774002e01af0009808d40016082f027782a2c151a0a8905438206c0a560299053a8155416c6063d036c832440aa2054b02b6831d417460229009a8297409c2082d0101808140a4606a7041d81ac41a110555829580a640bda0a750004826ec1a720a050501834cc16ca000f00ee8005c035e00130164808d4071601250417813bc10c6056d055181554105a05ab04108337c0ba20adf030b8183c1076030101018040e0206038282e8c298c0dce0a05050182d94155a0ab103ed820340fce0675063180c1c0cae06b700a241556105e056d029580a640bda0d370004826ec1a720a050501834cc16ca000f00ee8005c035e001300e3802cc05ee05d2814cc002413760d3905028280c1a660b65000780774002e01af000980b24046a000b0417813bc15160a8d054482a1c10360835014c815b40aaa0ba30113808a410c60c1b02fd820b41856020505b1820ec1042054b068481b140c3a09c5063a8291c05760b5f035140a66001209bb069c8281414060d3305b28003c03ba001700d78004c046a082f054682a1c103607af041a820bc0a560d370004826ec1a720a050501834cc16ca000f00ee8005c035e00130164808d40716012500058208c09de0a8b05448218c0f8207bd0131817dc0ba6082d065f81744104209c5015d830340532083b02f1c2ecc1a1105d18533817420ba7082f0295834dc001209bb069c8281414060d3305b28003c03ba001700d78004c046a01c7027780804016602310183830ac0bc6067482e8c2a2c1512082d041f8284c152a083b029e80d3406020203065e818840ba605d10413814640f8704fd01c141ef6106a02c900b3821a4105a07bd065f82084138a02b683e0c2a24150e0a0b02f982a7c0a5907bd841a80b24046a0a8b0544820b4107e0a13054a832fc1076053d0378c0a4c057d052b8004826ec1a720a050501834cc16ca000f00ee8005c035e0013011a820bc09de0a8b0544809c40a56056d0378414ae035e02710004826ec1a720a050501834cc16ca000f00ee8005c00260235041782a34150e081b029581ebe16c6063d0648815420a57081d011a8071c0716012502778281414060b65043181b9c154603f70295817bc19ae026f033a80c1c0166082d02d58208419be0a63053b818cc0c2e060f0034820ec18c6020303d3c03ec0705052b840e808d402ce005302778321c104205ab0100821a4046205eb0615807cc192903f785518207402ce0053054482a1c04da0c870410816ac10d207ff02f5814aa04e3081d0004826ec1a720a050501834cc16ca000f00ee8005c002602350029820bc09de08350138815b40ae205fb04148208404d20c868138c2074106a09cf0004826ec1a720a050501834cc16ca000f00ee8005c002602c9011a8014c105e04ef054682a1c04da0c87015b820840bf608750640820e41906054f013b82914194901af80048281414060d3305b2820bc155a0ab1040a82044151a0a87040d815d4035e027103cf820d414ea06eb02f681e9416c6063d02a6815440ce6067f01eb80fdc0afe02f703d380f1c0cae0b59041341e96106a05ed0375829d4140e057501de80e94076a082705be820ec0ce60675052f813d40f49) (ReplayFast.packedGroup 3 0xcf7003100268008c0056081f0333c13740b7b0603025dc18c407ef0a25022740efe001604b505028280c1a660b65069c80024002e082f0277804d4001e01fd02b8815d404d20835053b826ec03ba0013011a8071c105206670338815b4103601a505b181b740c7a0a8d0543816ac040200b3011680c041856083b02a58184409f60c75031981af4146a0a39054b816f204d309bb000780774002601670029820a4079603af0413820ec097e04b5040e8208c139e0269065d8304c190e0869001b82084105a030b827d80b2614260271830d811aa03fb082f05018206c140a01a505b1818f409de01dd04dd82a34150e087502a68154418c20a4901fe830ac00320c75011a812d4104e))
def a5 : List (Nat × Nat) := [(5,0x1f20c305c015006e019), (129,0x17e07f02000fe076037017806e02f), (154,0x1f20c3040015006e019), (210,0x7c830c17208103e81840ae05401c006402c008), (215,0xa0030010007102080f0070020), (229,0x14e07f83c41de0c302f015c0a0049), (254,0x7c83601860b904081840ae05401c006402c008), (308,0x1f20c806182e413008103881840ae05001c00dc032008), (312,0x7f833c17c0b0057829811c02e), (332,0x3d01b00c305a02600a8019), (356,0x3fc19e0be05802bc14c02e), (387,0x10007c83d01d00b803c01dc0ae037), (389,0x3fc19e0c105802bc14c02e), (479,0x3e41860c1057815006e019), (507,0x3b01a20bc05802b414802c), (605,0x2000f107603a01780b005682900e002c), (655,0x8003f41e80c305f02e01680b004c0150080019), (661,0x3fc1ee0d606182fc09c037), (682,0xff07e83741b40d506082fc12408a), (734,0x2000fd07883a01780b005682900e002c), (744,0x7f83f41ba0d506082fc12408a), (745,0x3fc1fa0dd06a830c1820bf), (753,0xb003fc1dc0cf065031810006102c014009c020), (779,0x17e0ab03f81e20ef06b030c10006102c012406e016), (784,0x5801b80c304001f40c205e02c014004000d), (819,0x2000fd07883a01820b005682900e002c), (829,0x12808003f41e20e806183041600a803800e006e03501800bc052008), (851,0xa0030c1800ae04000e006e020), (856,0x3f41e20c105c028013a040), (888,0x17007803bc10007f03881b00d0050), (974,0xa003c41860b104000e006e020), (978,0x7c83581aa0c305c02a413208103e81c00c2037), (979,0x17e07f02000fe0760370178082037), (992,0x1f20e106c03241860a9), (993,0x2fc0fe06082fc15e08003f81d80dc05e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52d0092c12f40bf900b5850180024102e00130599820bc1066056f041a8059c106e0a0505b280bdc06260333019580ca400360a6100058003c15ae086904e782824160604bd040e4004e001208170417820cc0ade083500b3820dc140a0a0305b280bdc06260333019780cac00360a610009820ec016a00b7841382744056e0c81063281b24181605df041682a7c10d100b585028280c16ca082f0419815bc106a0167000d8298415120a87000781b5c10d20a09054f814a4016a05e08029c16a4037d001380048205c105e083302b7820d402ce083705028280c16ca02f7018980ccc065e032b01948006c0026000a800dc2a24150e09a104ee8005e157a08288009c281414060b650417820cc0ade083500b38298415120a870007821a4041e0a09054f806fc027a05288007c20d402ce08370419820bc105a0d61054a82c8c18c9000b86178209a0013082f05028280c10360d3305b28003c1a72000904dd80774002e000b041b80bdc024a01c3005b8086402a603c101d580f24078e03b5041d8209c16c60a7701c58004c0af2001b00298071c046a0aa100e080ffc036609d50678808b413c6014880d9c2814140606310319818040c06061105a58207c17c6082080a4c281414060d3305b28002c106e02f700078002403ba012500e1826ec1a720017005b8054c078203c901e380eac1076081b01da82d8c0716001300e3806fc104e0a770417808640af2005301ff8052407fa01c1055080c8410320a8f04078204c151a031504ff806c40366095f0200817c4103a0c8904108184417be081f0012c0094080709c700224100615420a890543818cc0a4e061105058322a07ff0aa10416816ac0c1e08210319833c40be20c8881fec2a84140a0a0305b281494016603fb831980efe0c1e082c81c5c209c14ee0a05050182d9403ba082f054582a34150e057301ef8100c07fe0829028c8145c13b604ff02e9834c40a960681034d82dc40b6606bb0416818dc0166013d06788074e03a6015c80a9c20bc1a660d3900048005c001608370092802dc04320a05050182d94038602f700ee826ec001e0a8b054380e2c00260579062f8071c046a0aa10678806fc170e022900a9830ac13b20bc3065140e2e105e0d33069c80024002e000b041b80494016e021905028280c16ca01c3017b807741376000f054582a3415120a8702b980f7c080603ff0200820a413b60229012280e640662024b05ce80c5c0166026f067e820b40b56081d02a582a5c10420b0f066f834ac0f42048f05cd8185c1a12053d0552828440b75021985028280c16ca02f700ee826ec001e0a8b0544815ac0ade05cb04148004c071601c70059820b41a12060f041d80eac0c2d00b785028280c1a660b650004804940386000b041b80bdc002e01dd04dd834e4001e082f040d80864076a0b6301df802dc0026023501fd830ac0b120c8f011640fee001209bb069c8281414060d3305b28003c03ba0017005b8004c064201c700928002c106e02f700e180864078e0827053b8206c076a0b6301d5820ec079203c1041782a34150e0ae3066e8320c062a0a39052e8138419e20ce5028d8335c1a5e04a10059809bc1a56082d03078339a016f0a03040d828140012000b041b834cc16ca000f069c80774002e02f700928070c043203b505b180f1c104e03ab041d820bc151a0a87005b8155c0ba60ce902a6402de0016083700048281414060d3305b28003c1a7201dd000b80bdc024a01c3010c80f1c104e0a5f053b8206c076a0b6301d5820ec079209bb041782aac151a0a870571833740a9e0c6101fe80fec19d20019028b813d409f60503005b80c8409ba08210695802bc062a0bbf0018833c40862081c81dfc280c10360a05041b82d9403ba01c3010c80ed416c603c7041380eac107603c904dd820bc151a0a8705518160c14c60cdd02a7817a418c205a1000c820b4038e0321005980c5419e20cd6810cc26ec105e021901df830ac04620b8704ec811fe0b02082a80e1c0814038503dd80ee826ec0f72026904ed820a2077f0837041782a34150e0cdd02a780c5c18c202fb81908006204d30c2b02e28070c04610219841b820bc046a0331000c80c5c03fb0c61067d4070e15160a890101808040cc101258005820dc002e0a050501834cc16ca000900ee826ec1a72082f054482a1c106a03c100928069418be02630132820a4103a0a0b060c815ac15260ba3041640696106e083501e08277c15160a8902b9815bc1052026305ce80cac066203330434808a4017e05fb0416808141076082106848187402fb09c5015c404d6106e03c104ef815cc0ade082904318098c1699012580048002c106e083501e08281414060d3305b280bdc002e01dd04dd834e4001e082f054682a1c1036013500b382eb4173a0125019082d8c0032058306308153a02cf083706788058604c60cd6809ac20dc078209df04178211410960cfd018b40496106a09df041b80774105e07b903e2820a418ca026306a080cac0666086906b04002e002e0a050501834cc16ca000900ee826ec1a72000f041782a34150e081b02778002c026a01a505b1818f40dba01fd02b6815c40aea001300928006c02ce02350134820d4077e082701d881c6c10760c2b02a58070c104209c3007b8047c02c20823006f8038c169e081e80b0c20a41406081b050282d8c0c7a04b901ee811fc103a04e50351804f4171a060100b0805f4169501c3809a80024140a0a03069982d94137601dd0417813bc1a72000f000b8002c03fa05750009808d40ae20269041a815b4077e0827038d808640762083b00e38059c0036082903388206c034a0b63036e82064151e080f040982a340b560a6b0308802cc027a0637068780bec0386016103008207c13c60b4b04e482e0403620131025ac25fc196d03bf85028280c1a660b65069c80024002e082f02778002c026a000f00fe815c40aea0269041a826ec03ba00130029819c4103601a505b181b7414ee04bf025a82074104603bf0410827040cf5) (ReplayFast.packedGroup 2 0xa8905438003c0292086902ad82824153e0afd029482c8c0bc205e70411820e40dae058101778312200270009040b820bc1066056f041a8059c106e001b05308281414060b65017b80c4c06560333000982ccc016a083b00a4802da02a70869041640526102e082f0419815bc106a0167000d8298415560aad054482a1c001e0869050482a7c1606))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8170417820cc0ade083500b38006c104e000b04e8820ec056e059b0640831940d920c4e805ac205c105e083302b7820d402ce0837018980ccc0656001b0530828141406) (ReplayFast.packedGroup 0 0x526133e09cf04e88272c057e081d040f83204097a0b250632402de0012))))
def a6 : List (Nat × Nat) := [(4,0x61815006e019), (5,0x140061830010007f03880e006e020), (7,0x5c01f00f006c030c1820a003001500a004e), (9,0x7c03c01ac0c304001800b005401c00dc040008), (11,0x3601a00c6062030c132048), (13,0xd806182640e2051), (18,0x9402a00d003801680a4010005), (41,0x2ac0ff070837c1ac07602c015c08c016), (90,0x1f00f006b830c18208003b01800b005702a00e0030008), (91,0x1700a003e01e00d7061830010006002a00e006e020), (146,0xf807803a41cc0e406082e4132068), (154,0xf806c835418609903e81c40c205802b80e006e020), (164,0xb803e01e00e106c03541860c104c82000e206e03401500a0031), (169,0x148067032018606802c015c0a0008), (176,0x1d00d806181e40e2069), (179,0xf806c030c0e2069), (190,0xb803c010007103701a00a002f), (210,0xf807803641aa0c304c81840b005701c00dc040008), (217,0x22010007f83f41e20e8068030c160070030813c040008), (225,0xf106181840be057), (233,0xab83200d0058028012408c008), (254,0x7c03601aa0c303a8150032015), (308,0xb003c41c20dd06a830c10006102c015c0a0020), (381,0xbc816007002000c8058028008), (479,0xff07883bc18604e), (494,0xb003c41c20dd06c035418609904001840ae019), (509,0x10007f83c41d00d006182c00e004e), (511,0x12808003fc1f00f1064830c16007002700e006e008), (513,0x9402a00d003801680a4048008), (575,0xe106e835418604c), (602,0xa9813c084022009003c014004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b04cc820ec04ce02db016e80e6c06e2099504c8820e414c208190547828141406080f040982a2c0b0e0c8102c082d2c030a057104d88043c022609b5062680d6406aa0679019c80cec066e02f301818268c17d601750145805cc0706021500c681784153e015d0414415c61066057b02c28205c098206ed041d829840ade0aad055881494080a040702a4819cc0cf20cb30181812740cae0b7d05bc80f8c02120c7702874149610660a2b0514834f40bc1038b819080bbc063902678292820d202db083300048205c105e056f0009821d4107205370411820d400360a610133815c402da099701c581b3c014a082700708045c05b202b7009dc320404ee05df009bc2894194900a5841980e2c0d9e099704ba815c4001208170417815bc10ea0839029b8208c106a001b05308281414060815054682a1c0982052702028101c05b20371016e80b2c05aa03db01eb82c340cd600e10090803e401ea013702a88313c0c82059b02d380244014a03e8809bc20e401c2098f041782064151e0a0505018203c10260a8702c3832040b020bdb01ac80d54169602f300c28060c13d6096104d1800740276095f04b6804da0cd708330367819ac189e05df0338c165c14620d3c8335c1b3c0af60549061b832cc0ce5038b84cb8262412ea0571041980024102e082f02b7821d4107205370411820d41076066b04138002c01c200fb016c80e2c1615066b841d815c410660009040b820bc0ade0875041c814dc10460835000d829840dda04c102028101c0cc20d3b06278177c14620a95041680a3c15ae0215016c80b7c197a019705bc8145c027a0c5704184198607ae04c10376820ec106a056f000d82984155a0ab1040a820441902057b02a480adc0ce60679016c832cc0606049d032b832f41995057180048205c0a6e08330530820bc0ade083505558281414060815013682074140e04c502fb81014080e0b0d021482efc14da0427024c815c40c3b06cf0247819d40ce6055d0300c152407d205f185278313a0ae3083500048205c105e083302b7809b4103a0a0505018206c0a6e08230503813140bee0a610203810a4178e040501ed821d41072001b054682a1c1076049b04138002c13a200e1009580b640ae2008b02e0819040aa10429840e810a4084a04990533834aa0b830835054582a24190205c1015d8172e051e029302bcc342410590571841d82ab415620675033980c0c093a0549062a8195a0937083b040e817dc10660aad055881bb403aa067503398109c0936030302a48195c099f05590627405b610660009040b820bc0ade0013043a820e40a6e0823041a8006c14c204cf041d81b3c091e056d04138274401c2016d008b82a7c05b205df064080ada0adb083302b78123c0d9e0835000d82984102a081102608149c059e02db0250817840bbe059702d08169c0b0a0b3904168290410d207c1000a8333c0a4505278260820cc0d9e083502b78006c14c20a0505018149c14620a9b05a5809dc056e09d102b5c271416fa0529827d820820a4f0833041a817840bbe0597064081614097e02b68267c0024102e08350417820cc0ade001b02678209c001609d1016c81496071602b88267c20cc001208170417815bc00260875041c814dc10460835000d82984140a0a03040a820440dda04c10267828ac14620a9b054a81014080e0b4b041680f5c04ee028f015f80b6405b60cbd025082df416f2051704188293418ae04e582bd82902099f0833041a817840bbe0aa5064081614097e02b7016c832f41a7a0a73000a412fe133e09d1069e4099e10660009040b820bc0ade0013043a820e40a6e0823041a8006c14c20a8d054380c8405de0161018e80ccc04ce0997015b8320404ee05510415819ac08030a9b05eb4099e10660009040b820bc0ade03210009814dc10460875041c80bbc106a0161018e80ccc06560373000d8298404ce083b03678123c094205df020083204104e04b984e880ada09430a9f054a8054a091f0c3104184100610720833041a82054102205e102ef8165c0b4e058706408161416720a41015b80d54099e099f04e88146a04cf083300048205c105e056f01908004c0a6e0823043a820e405de083500b080c740652040100054058604ce01608200c0024102e00130260820cc0dda05370411820bc0ade0875041c80bbc06420835000d82984140a0a03040a82a34150e031d019480c8c06660cbd01e2834ec0a9e0c4f02ef832ec07b603d70515814641a7a0b130249829540b260b6e81e2c20d419020d6101e1c0a3c057d001380048205c10660a610417815bc106a083701d48004c076700c100638032c10460827040e8281c15f903a9841982984105e056f05028280c102a0811054682a1c103603c301d980ea4078a082705b1820ec1646058305188153c189e03d701fec165c0b4e0b3906988146a0027083300048205c105e056f041b80c84106a0167000d829840626032b01998004c132a0999015b80ae419020c6501c5820ec0d920c0b06278177c105a0a9f04348166c1061038b841a82a2c15120ad7014880d4e0526082d0410802de152a0cd08009c0024102e082f0419815bc106a0167041b80c840626001304cb802da06430a050501830ec043302f705b2402de001208170417820cc0ade083500b38006c102a0811054682a1c06520333015b80ae419020c6505718153c16be082301eb802dc104e000b008b820ec06a600e3036481a94189e01dd834081a0c038f05a70520402de105e0a8d0419815bc150e083506408153c07ae0c6505af8006c14c2081504088003c0dca0b2300a480a54052e0c4f050e828941462083b04108165c0b4e0ca5027d811b414820d31013b802d6150a06a48009c0024102e082f0419815bc106a0167041b8006c14c20815040882a3415120013061d80c4c06520333005b8003c016a0149041d82d840b3606d70627817841902058502bd828ac146202b7059c82bf413a2051901f8833ba0293082f02b7820d402ce001b056b80a3c0291) (ReplayFast.packedGroup 3 0x38b8203810a407b60b0d024d82efc178e082705368038401f6042705ec812641636018d8095804b4015e008b0181805060c8206768089c20ec02da0999041980024102e082f02b78004c10ea0839029b8208c106a001b013380b64022608270070803ec02390113841980024102e082f02b78004c0a6e0823043a820e4106a001b00b68266410760267019980e2c05b602cf016f8262c132a0a61040c82a3c101e0813040a82044151a0a8703768130402260d3b02a78313c0bbe0cbb01eb8289414560a9f054a81284194a040700ae8056c105a083101f1805040262028f010a8164c1482095f00cc834f41352001d00b7826c4136a09a28089c205c098208330376820d40ade))
def a7 : List (Nat × Nat) := [(9,0x3e01e00c303001600a8037), (82,0x7c83c01860c104001e00c005401c00dc040009), (90,0x8003f41d80dc05e02ec15607c), (91,0x3b81c20cf065031815e04e), (137,0x1fc0f006182000d006002c0150070037), (155,0xe106e034418604c), (157,0x2000e106c03541860a003e81c40da060), (160,0x7c83d81d00d806a82e00f0075), (164,0x5c01f00f0070830c18209904001fc0a804f), (176,0xd806181e40e2069), (182,0xf006182000c005802a00e006e020), (198,0x5041f20e806c03541700b605a01fc0f003e01e00e006e035013009002c014), (227,0x7f83841be0da05d027012408a), (238,0x7f83f41f60e106f827012408a), (268,0x1ac08604201e40ee037), (307,0x170078038418608003f81a00a0030), (400,0x1c20d806181e40ee037), (425,0xe1065031818607f03881bc09c02e), (453,0x7f03e41d00e406c03541860b805a02a41440a004c825411008604202000fe07d03c01a40c003801b80d4050018), (468,0x30c13208103c81c40c0054), (473,0xd806a830c14009903c80e406e018), (481,0x17007802000fe07103601a00a004f), (482,0x5c01e00e106e835418608003f81e40d0050), (510,0x10007f83f41c20df06183041600a004e0248114040), (512,0x4001c20d50668280132060), (532,0x74030c1700a404b822006e028), (583,0x1fe0f90708360186056), (589,0x3f81f20d806a830c1820b804b8254110078034818006e028), (592,0x148070834418606802c015c0a0008), (604,0xb803c010007103601a00a0041), (607,0x2000df06d030c1820b805002700e2031), (615,0x8003dc1c20dc06c035c12e060), (626,0x7083741aa0ba04f027012408a), (658,0x4001b40d806183041700a004e02240c0040), (659,0xb803fc1f20f006a830c18209904001f40d0060), (660,0xff061830417e02e), (693,0x2000ff07c830c1820b004c81c4080031), (694,0x7f83e41e00d5061830413208003e81a00c005801c00dc06a008), (696,0x3f81f20dd06a830c18208003e81e00c005002000dc06a018), (700,0x1dc0de065031818604e), (736,0x5c02020f007083741aa0c304001fc0a0030), (741,0x3781940c606181fc0e206f), (760,0x4001c20dc06c027c12e060), (768,0x10007a83841b00d606a82d812e09504902180c0016), (782,0x7f83e41d00e106c03541860b805b025c12a09204301e00c0016), (816,0x7f03e41e00e106e83541860c104c825c12a08003e81e00d003801b80d4060020), (821,0x1fe0f906c03541860c105c028013809504001f40f0060028010006e035), (824,0x4001fe0e106f83441860c105c0280138040)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1580048205c10660a610417815bc0a6e0875026380c3c10460839005e802ec103a08270503829cc0dda0c23020280f5c0cd607a102b88313a001f0009040b820d4105e083302b78006c14c2000f043a820e402e2083300048205c105e056f0007821d41072053704118004c14c208350555828141406081b000a80c3404da081d0503813140bee04050203810a407b60b0d05df82f1c14da0427024c82c6c014a083b024d8209c01c200fb00c682f62021f0303033b4029610660a05040a81872002b083300048205c105e056f0007821d41072053704118004c106a001b053082a3c101e0813040a82044151a0a87033d81b3c091e013b000a834ec0aa2054f06278177c0296064101ed80f5c0b36059702d48169c144a0a2b051882904194a09a900528209c13a200e1015b80b6406e202d5017080474022e03550048803e4014609b500f88028400de09a300de806d4036100a5840a820441482083303678208c102e0a6102b782aac140a0a03026082ce40a4e060102038148c05aa0b0d02658022c07d2081f05df812640046042f040e40056105e083500048205c1066056f05308003c10ea0839033d81b3c0276048f029b8208c0026001b040c82a3c140a0a03040782ab410260a8b02c3816041696001504138274401c202b7016c80dc405ba02e7008e8045c06aa0359007c803d4132209b5018480bcc05da018504fe827ac1346024f00ba807bc13da017300f480c14051a013f012a800f417e90015850182814105e083302c082d2c0af6058502c3820d40012081702b782984001e0875041c819ec0d9e013b029b8208c0026001b040c82a3c101e0813040a82044151a0a87026082ce40a4e0015030080dc405ba02d701678313406aa035902a680c2405e602ed01ed819cc0cf20cb303238192c0c920523005282644132a09b10087826d4030a06b904fe827ac0b4e05e1050e82a7c082208290586802bc0162006d04d182fd4049e003d04f640296106a0009040b820bc1066056f05308006c0026000f029b8208c10ea0839033d81b3c091e04c1000a8149c05b202df02c3804ec0c02037101ac8313406aa0309033c80df4156202ed04ae82b2412b6081502c2820440af60b390339832cc0a46064903258191c155602f304a482a34150e054d01ed8274405c202db016380b3c05ba0a0305028160416960bf105f782fb4014a0121007b803e4104206b9051d8169c141e05e1020882a7c152a0b0d0414820b40296015f0098823e411f608ff048182414120e0909060e8248c124e092b0497824cc126e093b014480cfc096a099b00bcc05e4033504b584c38064603220184819fc20b410320a8f04078204c151a01bd00cb827a4096a01b08144c2abc155a0289014b80a3412ae06bf04a782564067e0953049f8252c128a0940835cc208c102e0a0505018205410220a41066780e06140e0b6f059340df610660cbd01be80e040d72098b02f082a7c152a082904168052c032d067b841980024102e082f02b78003c10ea0839029b8208c106a001b041d819ec104e09d1007d803840dae0266833dc20bc001208170546820cc0ade0a87033d8153c07ae000f02a8819041a76083b043a820e40a6e08230009820d400360a6104078204c0dda04c106278177c027606010512828ac14620a9506528101c105a028f010a80afc05b2037101cd80d5406ba01f100fc80cec0dba07a1007d832f4070609b10180807ae134601ef00f541e86149e0a030586813040dda0a610502820541a7a0b7d02c98124c07d106dd841d80c8403be03830418803ec0b260d3c833dc20ec10660009040b820bc0ade000f043a820e40a6e0823041a8006c1902067b04138274401f600e1015b81b5e05b20bd8833dc280c140a082f0419816041696083506408161c10760009040b815bc001e0875041c814dc10460013000d8298410320a8f04078204c151606ed0260818040cf6057104e8803ec189a02b7033c80b6406e2039b016e80c0c0242035501ac82644136209b5017980ce40676033700c28268c17d6017500f780a2c02e601eb0351c083c0705067b841a832040b0e0839018480f140ce3037101aa4180601c200ef00758145c0adb0a6f040f4003e00260009040b820cc14c2082f02b7820d4140a0a03041b80c840752000f041d80e2c18ca06c906278177c0b360a9f05b28077c1051038b8417815bc106a0167041b8006c1902058302c2815ec10720149018c80ccc056e099f04e782744103a0827025e830da029308370634820ba02270837041a812cc097a0823040e80bbc139e0ba9018c4003e00120817041a820dc075208330417815bc06420167000d8298401860cdd018c80ca40666026704cc8002c0292000e8061c20bc0ade083500b3820dc0036058301e2820e406660c69018c4004e00120817041982984105e056f05028280c102a08110009814dc10460113005e802ec0186081d04138281c14e606ed02028101c16fa0b79028b80f5c161a049305268290407d2057b062b4044e10660009040b820bc0ade0013043a820e4106a001b05308044c02e303a3037780eec107608270260805b40b0a057b000a80754186d016d8413820cc14c2082f02b782a34150e054f06278177c07ae0670800ac209c1066058502bd830dc14620a73065481784103a0973000a4044e001208170009814dc104608330417815bc10ea0a61041a828141406081500b68044c0d9e0171013680584103a0a070262817dc080a0407033a819cc161a064703248180202e308350419815bc14c208390367804ec091e099904ca8264400360a0505018203c102608150408815b4104e09b104da80384056e02d901b880b7405b6011d0250803ec01ea05e102ef82f5c0b2e05a102d38161c0b0a0b4b041682904030a035501ac805c402de02ed034480d161346034501a0404ee027608328089c20cc001208170417815bc00260875041c814dc10460a61041a82aac140a0a03040d820ec0226026d00b082074140e04c502fb80e2c0809) (ReplayFast.packedGroup 2 0x99f050d829cc196602b701a6820740a5a02db000bc25cc10d10015841a8277c137a09d1015b80b6405c601210118803dc0402083f04104004e15120a87000b4003e106a0009040b820bc1066056f05308006c0026000f0052820dc0a6e08750263800541046083901d181bbc077600bd041d8209c103a016d0539816140af60c368052c0ecc102d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4c10300815bc091e08350615832040b0a05c502bd8175c0026013f01368058404d6018d840e805c60ce60a0702a481012027f01d9041a8277c15120a87000a830dc1452) (ReplayFast.packedGroup 0 0x27f))))
def a8 : List (Nat × Nat) := [(7,0xf006181800a8037), (9,0xd8068030c132048), (10,0x1fe0f006182000d806803081700b005702080f0070037), (11,0x2900c806181a00b0057028013c092029), (82,0x6c03541860a003c80e406e018), (97,0x3e01e00e106e830c13208003f81d80a8038), (135,0xf907a03a01b00b803f81e00ee037), (137,0xf8078030c1820b904c82000fa07603601a00a0038), (157,0x10006c03541860a003e81c40da060), (159,0x2000ff07c83c01c20dd06a830c1820a004c82000fa06101c00dc06a018), (164,0x3e01b00c304c81f40ea054), (182,0x10007f83701860b804c81800a8040), (184,0x8003e41d00dd06c03541700a905002640f0018), (188,0x29c0ce037014009e04d023011401c00d), (198,0x10007c83a01ba0d806a830c1700a004c81e0050018), (200,0x2980cc036017c0b8050027813401e00c), (245,0xd803c01800b405902b015007401e00e006002400a), (415,0xab05381ac0ce06181ec0ec07203701780ae054028011802c004), (418,0x3e80fc07b03901a80b403a00f007002400a), (448,0x1ac0c105b02d015209e04e026412408604200dc030014), (453,0x3fc1f00f0070837418609904001d80a8038), (694,0x61830416202c), (768,0x80030c1820b805001f407a035), (824,0xb883f010007d03a01b00b803c), (849,0x17e07f02000fe076037015c09e03e), (875,0x5c418008002080f8078038), (976,0x3e41c20df061830416009c04c825c080037)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9750504805720cc30a03054582a240c9606ab020882c3401660578830ec2a341512083101f182d820baf06c5031e82814155a081b00ec8076c1a6e0679040e819240b970037020f4149e14060a0502c482d2c0d8a081702ba820d413be0a5f02608030c0ba6049b029380adc04fa081f02b8c13740ad70a6f02914149e0b1a057f03628277c102a0811017180b3c09fe099504de8330c16b104ff861582a34151204ff064840056105e000f061580024102e05370411815d40142083504ef82a3415120839000a8209c137a09d100708045c048a0227027fc08ac038a08310323812d619aa0562800ac20e4105e000f061580024102e05750050820d413be0a0505018205410220a8b05438297c098206d1000a8030c093602b9015b832fc04f20277013d820b4103e082b014780a5c14de058b02be828341672053105be8148c14560a9904de8132c080e0829052082c34149e03e3035e82d940c9600cd00ec802cc0496022a824dc205c0aea026d00b082074140e05f7020280e2e0a9206728061c1b4413a20288800ac1b440012081702608297c1072082f0007830ac0aea00a1041a8277c102a0811054582a1c05c60015013c809dc04f6081f0415829bc0b16057d050682ce40a620b7d0291828ac153209bd02658101c1052022705208076407c60830800ac0b8c06e20009040b8297c0a6e0823041c813040da2060104178003c185605750050820d413be0a05050182a34150e0355032080bbc0a9a0673033c80f5c19660647032482d94018601d90117808040a56026b000a82df20187081705028280c102a08290009828241532040702c882c34147a03e88050c20d4001e09df00048205c105e0815040882a34150e056f0530807a4014200a5041b814dc10ea04c70411820e4017a00bb003b82074104e0a07053981bb40c020405020382df40a2e0b7901ed80f5c0f42049305268139c1482057b02a8807bc0bd2064105128329403e6035501b280dc4011a04150214810bc04d60d2b024d813ec107500a180048205c105e056f00f482984106a000f04ef82a34150e00a1041b8059c064201e3018980ca40646033301c5820ec01860267063282b8c132e099904e78274413960823000582074103e06e5025e813741931038b80048205c105e056f00f48003c0142083700f180c84106a0167018980ccc06520a6104ef82ab415620815040882a34150e038b06328154415c6054f03648208c07ae021b01848209c137a09d1008c8002c022e0cdf015b80ae401fa00f9006f8038c10420b5f040f81a940c3e0a65034081a0c148205a7050781af408d60411024c80f8c0cb10309836482984106a0815040880c24056e0b5f01be809f4103e04dd035281a040d060b39052082f4c134e05a701f880e8e0bd20a1d020840df615160a87041582a6c0a69030985308273c139609c5040e8207c104204bd027d82f4a04370a61041a81a7c03de02b704cf8273c13a2081d0413804fe097a05168050c0024102e082f02b7820d4001e09df054582a3415120a87029b821d4104608390050820ec027e055102a7807bc0c8203090413826f413a20cbd06428091405b20221010d80aec194e028f014982894142a08788184c205c07ae03db041a820e41046013f00f7820ec0ade01e905308277c140a0a03040d81bb40982060101be8088c074608310184809b402c201d50135820740cea0a07059381564084a05e905e38289401160ca501b282baa07470817026081bb407ae03db041d815bc03d2083504ef8280c155a0ab1018080e8c0936026d00b08075404d6081d05be819d4140e0b27024a815740cad049b841a8205c140602b7015f8267c139e02c7040e81e8407670a07059340e8e107603010376820d413be0aad055881f540fd609d103f180adc0cae026b060740df614c20823041c8180403d2083504ef828141406081b00ec808841062035501b280dc40116030901368075404d6030f840e8281c061b0bc7021240c26106a02b7015f80b1c0b2604be809fc20ec1072083504ef832040b8a02c7009f8209c137a09d10565832f2027f0835041d81714058e057b02c0816140bb60c810615820e4102e056f00f48298413be0815040882a34151204c10300804fc044a030901b880a3406aa0831032080bbc0ac203e303398290419660b788184c20d4057e02bb00ea8271416fa0305863b82082058f0a8b05448172a051b020305018281416960839040c82a3c101e081301b880b7405c602c501aa80d64046202f3019d8262c136609b705fa82fac0022003d06014089613be09bd04e8832f4048a02d901b4808c4043f02bb00f8c0dec06b1013f840b829840bb604c10300815ec0b8a0585041a832041076056f00f48205410220a8d05448089403b2021f00f1820c40ac6056101f180c0c1482013f05bc828a4133e01d5033081012027f083b041a8277c15160a8904e8803ec197a0c53016c820b4057607e5068440286001208170417815bc10ea0839029b8208c03d2083500078277c155e0aab054582a34150e048f00ec804fc0aa2054f032080f6c07ae01ef00508209c137a09d100708045c190a024500f840286106a083900f78205c03d2048f00ec81b3c10460a6104ef828141406081502608180401420223014480adc04da016100ea809ac103a0b7d033a8281c164e04f5027f8191c16dd028984cf815aa04470835041c807bc13be0aaf055582a2c150e0371017180d54044601f1810d807cc194e082b0512828340c1605348050c205c03d20a61041a8277c15560a050501820540fc607d504e880284056e02bb01368075404d607e5040e8281c164e0425021382c3407d20bbf069582934141e07d30236810ec0a4501ef813c809dc103e082b050683292014309bd00ec8208c05b202e3016a80b8402420091007b8028c014208210059820fa027f081702b7807a4091e01d9041a8277c1856013f0413826f413a200e1008b8091405b200cd0118407a61052019b854f8004a027f0817053081b3c027d) (ReplayFast.packedGroup 3 0x5613be08150408800540c7a06c502bf816340a4e082704de8274409fe024501238092c05c6011900058045c19be00fd007c8038401be00e304108207c14ca06ab02eb8286414ae0a410341810cc0d52046d05af81ae60c3e02ba8355c20840d8a0835050282ab4102a0811040d812bc098a081d013680adc05720b5f030f81aa40d060a4105078172c08d505d78410816340afe06c5031e8205c0aea083504ef82814155a081504088206c093602b7015c82d7c0c3e06a9034182904141e046b030e8175c0d3e0829069b82824103a0407001b80f84083d069f840b818740cf606bd0323819820cf70817030e816dc149e082d0203804f40cd7))
def a9 : List (Nat × Nat) := [(10,0xff07c83c01c00dd06c035418609904001c40c205401c00dc06a018), (80,0x1e00e106182000a8037), (97,0x3fc1f20c306082640e2031), (159,0x8003041780b00548280132040), (205,0x1c20d8064830c132048), (244,0xe106c030c132048), (247,0x1c20dc06181f40e206d), (248,0x2f80fc04001fc0fa06f036017c0b803c), (269,0x17008003f41ea0f0070837018609904001f40d0050), (271,0x2f817007e03c010007f03e81c40d805f02e0140078030), (273,0x5c41f80f0070837018608003a01840b003c), (274,0x3f01e008003f81f40e206c03081700b004101e00e006e035), (324,0x10007f83e41860c104c81c4080031), (326,0xb883f01980c304001fc0d806102e01600ae05002480f006e035), (355,0xde06181fc0e206f), (386,0x1b40c306082fc13802e), (388,0xb803fc1fa0f007083701b00c3060827013209504001f00d0050), (390,0x3a01700b0054828811008604200d4050025), (391,0x3a01860b8058028813208604200d4050025), (446,0xec070837018604c), (453,0x10007c83a01ba0d806a82e012a078), (465,0x2000e106f03701b00be050027c12c01e), (473,0xc105a02a413809904b0210030014), (589,0x2000f906e83541860b805001c40d2018), (602,0x2c00f606e83601ae0d2063030c10006102e01580a0020), (639,0x16007f83f41f20e006e83601aa0c304001840a0020), (659,0x1fe0fd07c83c01c00dd06a830c18208003080e006a018), (693,0x4001820be05e02e015a0a0), (696,0x4001fa0c105f02e015a0a0), (741,0x7302d81500a7051021806e029), (782,0x1fe0d8061827c132056), (816,0x5581fe0fb07c83dc1dc0d606182f814009f04c82380c205802b812406e01e), (821,0xa4026411206802c0140092046), (829,0x14807f837c1b00c305c028013e06802c0140092018), (847,0x55829010007f83ec1f20ee06c030c17c0b8050027c11c07e03401840b005002480dc03c018), (860,0x2e00ff07803bc15e08003881b00a0030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaab05018206c007a00ef007580254103e035f0097834dc002605d700a382074144a0029020c82fea025f0015041d820e406e2082f0007830ac00120817029b8208c007a009501af80cdc06720a5f0260820d405b206e500778148401da00eb006e80b1405c602dd036e815d4014209df040c82a3c140a0a0304078204c0f46043104c882654131609b304d18016406ee058b01eb82d2c0306040b05fa804bc161a000305f540dde1332098b0007820d413be00a1000a820ec105e0c2b017181e8c10620009040b815d4151a0a8905438198400ca020d01bb8158c0cba054c8330c0a44058e08210552831da00cb0831041d8042405a6039b040c8203c07060303064d813b415020821002bc015c00c9037784d9820c410760109016b80b7409820c2b02ba82064155e0a8f05028280c101e0aad040982a2c151a0a8901bd80ddc040e020d0416815840ac60d0905868127407de06630312802bc0dde0c770019815f40d0d043184188207c105e0c2b041d815d4106a09df055782aac155a0a8b054682a24150e022b066a80dec040e05630416819741a12054d03128116c08ce03d7063b80d340afa0a25001fc183408a1003d816780b8c05ae039b01b881b740012081702608297c1072082f0007830ac002a083b029b8208c0aea00a1041a8277c10320a8f04078204c151a0a89054380d5406b2064101798153407ae014703d1800f410620109021882664136609b705f580a2c04b202ff03d780e0c17fe0ae90106802bc0ac60035001f8198c196104318007820d413be00a1000a820ec105e0c2b017180024102e083901b880d640a6e082301aa80bcc028e07a3041880b640dca0749016580b5c05ba039b036e815d4155e0aad054582a341512022b066a80dec06ee020702b08158c105a049d0331834240eee0625027681982028f02cf0171815d413be081905478203c10260829069b8335c0026081d02fa82a4c139e082d0103808ac132a09b304db8011c006a0bea801ec205c14be04c1041a8208c10760839016c81b940a420aab01b880d5405e60949055780d64066e0957055880bb412ba0ac904ad8256412a2094d04a38250c127a0939049a824c4125a0929049280cec067202c5016880b3c05c609df05f882fbc17da0819054782814101e0813021882644132a098b04cc826cc136e0beb04d180964003a07a3041881ebc080e0bff01f18000c11fa095f04808240c120a0907048482da412260915048b824641236091d04908247c0996081f0016c00b400b5000380a3800f4000507af850382074006a0bb683d1c07640e0302030117410c6059e02e3016b820ec1046083504ef82abc14060aad054582a341512022701158076406f6037701038083406fe083102b0820b40ac603e5058680fbc1a1206630058802bc0c4a0081050980d3415220591051f8139c0dde09cf04b9800dc00620473021d809b4086200448377c280c103a0b1b021341b96137a0cbc836ec0024102e04c1052f800541076083500078277c105e049b036e80adc057e099f04e882714058e0519028b82084154a0a4b063b41b76105e0009041a8205c09820a5f024d81dd40a6e0823041c81804001e0c2b000a820ec0aea09df055682ac405b2037101cd80b7405ae02e3016580d5406b206410177819cc0cf20cb30181810540e92051905bc81254021206570330820a400260a93041681aae051e0aec8330c005410760109041780024102e0575054682a1c0c82054d01eb820e406760537041180bcc0ef2000f0615820d410320a8f05028280c101e0813040a820441512066104d9826dc17d6028b01c18080c041a0561065582c34148200af02be800f40d0f0bf505a54198600120817029b8205410360ab1023d81cdc002a083b008481d140e7607890417815d4151a0a8703208153407b6071101eb820e4067a0793041180bbc0f1a0787017981d040e7a07970007830ac0ed20799039c81d9c0142077303cd820d413be0783038c81d7c1516075303ae82a240e9e074d040c82a3c140a0a0304078204c1022022701158335403b2037b01038082c0ede076102b0832ac0efa0759041682c341482050f06848284c0e2a00b10057815f408d20461022d80d340102075705a581cc40e46072b054981c740ea20701038181cb40e4a0979001a8007c17d5041584de8073601f60c04800ac0024102e05370411820bc0aea083500078277c15560a0505018205410220a8b000a8131c018200bd005d801dc103a0827069b8281c14e60a5f03688030c080a0519020380f6c07ae04f50526813ec16720b0d01f4834ac19c6064702178109c1072067905df8105404d60601032081524011a06c9016a80ada002b0009040b814dc1046082f02ba80284106a000f04ef82abc15560a05050182a2c151a0a87040d800540aa2054f031e8190407b603d7041c81b24039a082704de8274401c20c85008b807cc025602d904158022c056e05d70297809b404d6060b040e8281c098a0a6d018640736106a083903648208c102e057504ef82aac140a0a03040a8297c098206d10061818040d0e02b7015d809b402c201d5040e834dc140e0b2702fb82c340cea042502138191c0c920bbf020a834ac16ca03e90045813ec0c3e01d904d38283c149e01cd033080b1c0d7d068783688205c09820a5f041a820e40d920575055782aac140a0a03040a8204415160a8d054380dc406ba035500f9820ac0a5e060b0537828340a660a2b020382c340d560519027a82934167203e90343816bc16e106ab8557820d4107206c9055580dc406aa01f3054582a1c1056052f0305829bc05b200c303688130414be09bd009081aac01fa05228364c2a2c150e0277013d81af60a5e082a8355c0b8c06e2083902ba820d413be0aaf055582a2c150e035500f9820ac0bae052f03058132c0a6a01d90431414d6102a0811054682a241062061d0323829040b5e05628297c14bc144a053482ebc20a415320012800ac0024102e05370411820bc0aea00a1041a80054001d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2be80e0c2064151e08130546806fc0382014301bbc2d2403610147841a82aac140a0a03060080aec181a026d013580a3c05260821040e820b414260a070212811b408760bbe801ec0024102e05370411820bc0aea08350167800f414e60ca9065d804be12e6081c801ec0dc41072082f0007830ac002a083b00048205c0a6e082302ba80284106a) (ReplayFast.packedGroup 1 0x41981ac8190405de02f3017680ce4066e014704e782074140e04070586807040ab6055d0163819dc04d6))))
def a10 : List (Nat × Nat) := [(1,0x106043019c09203700b0038010007), (10,0x3fc1f20f006182000a8037), (22,0x12c05601b007803501800b4018005), (30,0xb883f01f20f006e830c1820800360150070037), (31,0x7e03c01d40e406602f01600ad05502300d802c), (43,0x25c12a05702a80dc06a01f00e806002f016008801c00a), (50,0xb884a81fc0dd06c030c1820bf04e026410006e03501780ac03a01b80c005800e), (151,0x6182a0092009), (163,0x17007803601860be05e82e01680b004c82000fe07d0360140092030), (224,0x2ac0d606181d80e406a03201780b405802b8150092016), (230,0xa001fc0e204101e00e006e020), (443,0x3480e406a03301900b40540298108044012), (522,0xa001fc0e206102080f0070037), (524,0x5f02e015607e03e41e00d806a830c17c0bd05c02d01600a004c821010007f03e81d80ea07103601780b805802b81500a004901e00dc06a018), (536,0x2c010107f03f01f20f007003741860c105f82f016009904001ec0d806102b0150058020), (663,0x1d80dc066832818804c), (666,0x7f83e41b00c305d0270132056), (747,0xd8066830c132048), (816,0x6e830c1820bf04e01fc0e206f), (853,0x17e07f02000fe076038818409e03e), (862,0x1d80dc065031018604c), (868,0xdc06181f40e206d), (878,0x8003f01f20f006e830c1820800360150070037), (882,0x14003f81f40e206102080e006e035), (887,0x74030c1700b004400dc050027), (896,0x16007002000fe06102e01600ae050), (977,0x16007002000fe06102e015c0a0049)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd040e834dc14be0a07020280f5c14e60001020c8280c080e0b0d02a480f6c00ee00c10615820d413be081504088148401de014704c9826341396081f02658016406de0243011b808e40496035501ac8007c05e602ed019c80cdc00ca03e501f182904154a02c7015f809ac04b20677036e80254020e00208032c281414060b6500ec8080c060201c0802cc0024102e05370411800f401760827052f802f4103a0a73026381484106a000f04ef820bc0aea0015041d820e400020d3700a38272c103e04cb04e281cc40e5a00ef03a082df40e8e0a07020280f5c0832077905018101c161a071502a481e1c07b60711003b81cd40e920725006081e340e7e0797061581da40f32073903b3802840ee6079b03c181c640ebe0a8b03a982a340eba0a8903a782a1c0e9a0a05040a82044103607a3011581d8410620c9b01038083407ca03e301818198c0eb2076f016381cec1482078903bb810940dde077d0553815f408760bc7039081e4c0eae072b038e81c120003082f00048205c0a6e0823001e802ec104e0a5f02ba8131c017a081d0503810140a92078701ed81c4414060407058680f5c14e60d37006081e3400ee08390007830ac002a083b039c80284106a09df038c81d7c10320aaf055582a3c101e0aad040982a2c1512037101cd80b5c05c602d1017280b0c058a07a3041880f9407c6058b04c8826541316099904d9826dc00020521008481984010e06dd00418021401ba00eb01af80ce4066e0beb04d18097c00b20bf90032820ac040e020d02be820b41a120c77031241b761072081905478203c1026035501ac8087605e60bea8043c2664132a081d041d820d413be02ff005680e0c0dde09f7010e83042000300bb0413820e410320a8f05028280c101e0813040a8204401de035501ac80bcc010e0339019d82fac13460003000e8257c000201310415815f4148204cb0343c016c103d058b839d820d413be083b03d1820c40ec20779038a8209c14be081d05398281c0e6a0749039281cfc1072079703b481e640ece077303cd81e0c15160753054681d741512074f054381d34155e0a05050182ab41036022b066a8081c0ede02c702b181d64105a077d0181834240f120625050980d3415220a9303ab816440ea20aa703c98025402120461022d811a40e8a07230213810bc0e56073101358198c178e0775030081c740e820702804ac0c0c104e0a5f040e829cc140e083905be814840cc600ef037780d6406fe00ac801ec20e4105e000f06158005410760009040b814dc104600a1041a8277c007a082704de82744197a0245016c808ac040e020d041680b1c197e02ba801ec20e4105e000f06158005410760009040b814dc104605750050820d413be0815040882a2c150e0a5f0260800f4197e0279013b809ec105a081f041580a3c040e0a6f02c5815f40bae0a0d0298828ac080e0095034381e8c0456083104cc826f407ca03e306228290404da026b026582074084e052102288115c1a550687850182c34103e0a6f052f8205410220245012581b9409f203e3052081836099605210289c2a0408a104f985028280c16ca019980ec80566060200b2804ac20ac0bae083b04168081c151e080f040982a2c151a0a8901cd80b7c05c607a30115820c4131609b304db80f8c033205b9055c80c0c0ac5003d800a820ec001208170417815d4106a000f04ef800f4044a081d069b829cc14060009040b81304105e0575052f820d4001e09df000a820ec007a0225040e8281c080e0b0d02028152407ae06dd041c830ac0a6e0823005082814102a041900ac8038401de00eb004a8148402120661024982934057e03e900b0809ac0dde0677018181574015e03670121810c406bd0419852f820d413be099904de80aec0cc20147029040896106a09cf01368300202b30741001e81b740ef20009040b8130414be073d03cb820bc001e0c2b03b48005410760799029b8208c0e72057503b3802840ee6079b041a8277c0f06071903af82a2c0ea60a8d03ae82a240e9e0a8703a682abc15560a05050182ac4102a081b00ac8144c0a220109033081d240e8a077d015f80aec04da016101358272c138a0725040e81e340eee072d040f81cc410420a0702128109c18ee04f90276813c4080a0407037782f1c08ae0aa702be82a9408f6073b01ed81524161a0721038e81cac0f260757030681dbc0e6e071103c3819dc0e2a03e9022880c0c0aba0a2503c481d840a5a07510384405660e82003d036e81de40012081702608297c0e7a083903cb820bc001e0c2b03b48005410760799029b8208c0e72057503b3802840ee6079b041a8277c0f06071903af82a2c0ea60a8d03ae82a240e9e0a8703a68281414060ab1040a8206c0e8e022503b0820c40832079101ac80da406de06e50113808ac19aa074902908078c040e076f0163815840ac6014703c681d640efa02bf058680f940cba066301818273c139609c500ac81c540e76078702a681ddc0f120725040e81cb4103e073103a880f6c07de0425026581c440dde043b05e3811ec0e42072b038e81cdc0e0d041984178003c1856003d0112820c40ec2074703a081b740ef20009040b8130414be073d041c81da4002a083b03cc814dc10460575005081dcc0f36083504ef81e0c140a0a030558820541022081b019e81e4c0832074902908051c139e09cb04e281c94103a072d040f81cc4140e0ae102658101c17fe073b023d8326c07c60715039b8198c060605590520810940dde078903b780b1c0afa043b05e381c840efa0757039581c740d0e040501aa80f6c0f5f0365004541a1e0eee083903cb8205c0a6e0823039c820bc0aea0767038c81d7c15160753054681d741512074f054381d340c8202ef03c3815340f1a03db038881c140e12075b03a882a4c0a59041984ef82744197a02bb012280dee06f6022a8112c0024102e04c1052f820e4002a083b029b8208c105e05750050820d4001e09df0501807640406030103d18089406de024b02908106406a9) (ReplayFast.packedGroup 2 0x18586810140a9203d70539834dc00ee00c1041c80054107600a1041a8003c13be0a05040a800040832005900848198409260a4d015d80afc07d209cb024d809ac0a2206ef033b80c0c0aba00ad01c88090c08620388802cc0024102e000f0417815d40a6e0015041d820e41046003d005d8209c098e))
def a11 : List (Nat × Nat) := [(0,0x7e03e41e00dd06c03541860c105c02d01520a004c825c11008404001b00a803901b80d4050018), (30,0xfc07c83c01ba0c30400150070037), (172,0x2ac0d603f81840b0057027812406e016), (204,0x15606b01fc0c2057027812406e016), (270,0x3f81f40f6075033010806a02200f007002400a), (274,0xb803c01b00c303f81b00a0029), (445,0x2c00e004001fc0f606f03081700a0020), (636,0x15606b030c0fe061027812406e016), (649,0x7602fc1780bb05802b411802c), (774,0x1d80c105d82e01600ad050023008002c), (835,0x96030c15806c01e00c004800c), (878,0xbe03f018608003f81b00cc05c01e00d403c01c), (983,0xbe82d00e803c01c00d4048014)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5210334803bc0852035505e3802b606ca008c802cc1c54106a09df041d820e40d920225040e829cc0e4a073f008381de40e22078503cb81dac0f320823039c81d9c0ee6079b03c182a2c0ea60a8d03ae82a240e9e0a8703a68281414060ab1040a8206c00b201090249829340e8a073b01f4803ac0efa02bf015d802b402c2026b04e88272c138a01f303c681ddc08520427037781d240e5a081f0398820840eaa082b064a82f1c08ae045f0390813b40a5e0b4703a881c740e56047b022382a440e6e0743028b81d6c105a065d010381e2c0eda070a8083c1e4c067a07908075c0a44058e028f0410820b40b5a0c768056c293410760109040e820d4107206c904118277c10320aaf0547828141406080f040982ac415160a8d040d80afc0576026b012f80964133209c5021482084178e0c7702768013c01da0021004ec2fac0d1a035f05b880dbc00f7020d011540086131a09990105800840472022a802cc207414e60835041c81b2413be0a8b0543801ec057e02bb002c809ac13a209cb00f9810a40a42081f04158020e088e052e803dc207414e60aab05028280c102a0811014880b1c051e029304108293c105a0a130236811ac093203e902d68290414f60433029182efc0cd20428802cc207414e608390411820d4140a0a03040d80afc0576026b04e8810a40a420bc700778013e0f5e03548013c20d4107206c904118205c06e202cf00278009c133e0a730537829a403aa081d040f82084017a097305674009e102e0823041a820e40d9203710027820ec05b2003d03a480b9405aa02d3017180b7c05ae039b02608297c0ef2071103c281e5c0ed60799039c81d9c0ee6079b04ef81c64155e0aab050182a2c150e00270060802f400ee078d040e81cd4140e0407058681c5400b201f303aa820ac0a5e060b0506814cc15220a9903ad820b40ea2028f010381df40eda0071008481d1407060385004e80c040606034f019e81c840ec2078b03a0802340f2600eb0693401c6103a0a0702608297c16fa052103348111c0851005985018205c09820a5f005e82074140e04070586801dc009e0839040c82aac151e080f040982a341512035501af81e8c010600ef0076818041062052103348197415d20109021381bbc0ac60d2b00568083418ee02ff01ba808ac045e05ad04c5826cc105a019705f580544029a02528027c130414be083905028280c19ae05d7033482d2c0c020aea8013c20d41046083b041c80b64007a0749017080b3405aa039b040b8130414be06c903bc81c440f0a079703b581e640e72076703b981e6c0e320aaf05558280c15160a8d054482a1c004e010903a2801ec03e601f703aa820ac0a5e060b0506814cc14560a91054c8101c0eb6082d03a882c3409260a4d01478081c09f2071503be80e0c0eda0385017a80c040606034f019e81e340ec2078b02b181d040122008b03c9816e400e200a7051f81cdc0e42050f00758273c04da09730027826cc00b100eb824981cec0e7e083503c182a2c0ea60a8d03ae82a240e9e0a8703a6828141406081b039282074178e071f0214810bc04d60457023181dd40e5600dd839881c0a00f7083b008480b9405c602d701cd80dc409820a5f041c8208c13be0819055582a3c1406080f040982a341512035501af81e8c01ba00ed030080ce410620669032e8157c0ac60b0d01f78124c041a022b0117826541316099904d98268c003a00eb01368013c015e00b101c1827d40066007b05f58257c026602528027c0b54059e0823040c82a3c101e0813017f82fac0052008f00538013a01d70493008480b9405be02d7040c82aac151e0a0505018203c1026081b040e81bbc08520427005782f1c1a5602ff01ba831dc17d605ad012f8094c105a008580a68065a004f08350411820e405b2003d017080b3405aa0371040b8130414be06c905f882fbc17da0aaf05558280c15620a8b054382df40a42066900778024406aa035d0045801b400de01f300fb80cdc12ba082b04858255c1592052f04ad8182c088e044b04ac8132c0a660951048f828ac15220407041682c3408520207027c8009c005203e3047c8252411f6094d047f8251c120609430482824f4120e09390484824d4121a09310496824a4124a0921048e8246c12320917048a8244c12220b6904878041c00b30983001040006002a083b00048205c0a6e08230417815d40142083500078277c155e0a05050182ab415160a8d054482a1c18560001031e816240a9a0b4b0042809f4103e00590413802ec137a09d1007d80464025a0245016c83244045601c501038083410620561041680b1c0ac6064d058680fb407e203ef068480ae40606062501368126c015e0a65033181bba00b30a03050281624169608350042809f4103e058d041d8277c102e0a5f026081b6c09ba0a6f024d8148c0a2e0059033082e62010b0c2b041d820d413be00850413802ec137a09d1007d80464048a02d9011580aec012b020d0163402160b1a057f041d8205c0aea083504ef8297c098206db024d8021c059e00590539829a41952081d0410802f412e60c86802cc20d4102e04c1052f81b6c0936057f02ba80164017a00bb040e814640a2e0a07069882934080d0059816980b3c05b206db02c6815fc1856083b02ba820d4010a00590414834dc00260109063b82074152608210643800c416b90087841a80afc056e04bf0163402160db604c1052f820ec106a09df055782ab415160a89016c80b8c0f460831002c8198418ee0cab0312834c40a2e09bd01158335400cb020702bc4016609820a5f05be8148c01e60414801ec02ec0dc9000184178003c18560015041d80024102e05370411815d40142083504ef82814140608150408820e4007a04c7005e802ec103a0827069b8281c14e60a5f02028101c07ae0b0d0000832fc04f20277013d820b4103e082b02be828340c1a0a4101f182d9409f2024b03d14000614060009040b800f4098e082f02ba814dc104600bb04138297c017a081d050380004080d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x72b0385819740f15009d850182c34103a0a070260820d4107206c9041d8208c13be0819055782a3c140a080f040982ac4102a0a8b05468206c01de010902498293407d200eb015f80aec04d6025f012c82664138a0021021482084178e0c770276802b401da009c8056c02b406a900ef840e829cc140e04c1052f820e410460a0505018206c16fa) (ReplayFast.packedGroup 0 0xed84e5827140eda0777021481bbc0e5a073105e38111c087a0721038e81d0c0a2e))))
def a12 : List (Nat × Nat) := [(0,0x3e41e00dd06182000a8037), (16,0x38013c08003f81840b805001f00c403e016), (19,0x1d40b883f81f80f907a83c01c00dc06c030c1820b404e025410007403080dc030014), (30,0xa001fc0fa071030810406e035), (39,0x7e02d010007d03a01b00b803c01c00d4048014), (44,0x75033017007f03f01f20f507803801b80d806183041700b4050027012e08804001d00c204901c00dc02c014), (50,0x7703781940c606181fc0c205f), (56,0xf907a83b41860c105f02c015a09904b810006e028), (61,0x160070037c10007f03081700a0020), (65,0x6e03341940c405e82b414a04c), (66,0x29c0ce03701780b2050027812408a00e), (67,0x2e010007803681860c105c028013808003f81b00d0050), (74,0x18607f03881bc0c205f), (78,0xb803f81f80f907a83c01c00dc061830416809c04c825c100074030817009204001b80c8050014), (86,0x7e02d010007d03a01b00b803c01a80c8048014), (110,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d506a034c1a40cc065832802e), (117,0x6b830c1820bf04e01fc0e206f), (118,0x2000ff07f03f41f80fa07c03dc1ec0f007703b01d40e907383981ca0e407183881c00df06e036c1b40d906a03301960ca03e41ea0ed074030c1820b805802b41520a2050025c11008604201c40bc04001b80d4062028), (131,0x7ec0fe07d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82d0106820841426053d0549820a403c6022901178265402f7017b00ad40e26106a09df05028280c056e02bf04cc8094c051e02c70416808340b5a022900ed82d9206eb0a5f041b80304106a016704ef82aac155a034f025e820740bfa09cf066b80adc057201e304b982d7c19760045064382e94005600230410800dc103e061f027d811ac09ba0b2881a7c20d405ca02b704cf8274413960b2f017fc1374103d02e58365820d4102a081105af81b2404ca027d040f813740d4a0681053782cea04cb0a8b054381af203ef0a5f01eb820dc102a0811054582a3415120b9d018880c64106201e3017a80be41952083b02af81b2c0c3a0ce301f8802ae1a620b3a804ec009c0002083700508003c106a0009040b820bc140a0a030615802ac03ce056702b982d94105202f7013180274104e09bd0063807da013b0aad05558205c0ae60835041b820a404c605ff05028280c0ace0b6501ef8079c0afe058d01298162416960c2b04ef8297c013a02b7015c809f4103e04dd0537809941076066103d180cc4173a0b5b00688148204cb0a5f041a820dc0ae608290131828141406056705b280bdc03ce0c2b02e981b2c0416051b0261826f403ef0b1d00d240276106e0333017182e740f4600d1004e820ea01570009040b820d4004e082f02bf8163404a60a03050281624169605570007830ac0002083700508277c151a0a8700b38153407b208230060807dc056e02b905af809dc04fa081f01328209c137a00ab041d8002c058e007b8122801ea0157081f00b3815fc0b1a0253041b82054102200ab00f18076c10520ca900098187405af0a25054982904105a04d3014a8114405a704330410402ae104e09bd041b8208c0182058d02bf82ac4102a0811040d83244048a0331008c8337c022e0b9d0189803f4104200e3030e8028c01560a41023c81a0c05870433057c40996106a01670615820dc13be0817055582ab409ba0a6f0132812f40bfa0cd700f180b0c107602f5016380c4c041a02cd8198808ba05870a5f02c6815fc0aae0837040a820440ba606cb028d81aa4137a068306488290406620b9d030e4099614de04dd040b8297c0b1a057f040a8204415160a890105820ec051e02930163819840522082d04108284c0a7a046d0515810cc080e0a4f05204094e133e09cf04e88272c138a081d04138207c104204bd052f8137418ee052080fbc20dc102e03d904118030402ce058d02bf830ac13be0ab1040a82044151a0a89040d80b64066602e305ce820c403ee082704de8274402320cdf000583354022e00fd0410820ec0ac600df0071818740caa0653040f82904063204330341801f404730479057c407de02ce0837040b80f64104600c1019982e7410620aad055882a34151201f7025480fc416a901f7840b8297c02ce0837006080ccc173a083102bf82ab415620a8d0544807dc10520ca900098282415260ae90203820b407c60d310105820ec05ea0207032d816e40ac5020b82e9808160d96052280fbc0b3c05c60333041b803040b1a057f040a8204403c60c91018982654137a02f5065d820ec038b06cb05ac4009e000208370050820d4001e09df00048205c105e0a05050182a34150e08390013831940d9201e702b3815cc07be0b6504148152c05ee0263067e80c6c0662033304318064e133202b68013c20e40002083700508003c106a0009040b820bc15560a05050182ab415160a8706158009c04ee027b065f809e41056082d040f82afc141a05310517828ac14620a9904148098c0bfe0133009a8159c16ca0b9d00608032c01a201518411805361662081c809ac20dc00120817041780524014a03108099c277c0656033101998089c045e099504cc8044e02ba00ef80c980ae2004f082f0007830ac10720001041b820d40012081705028280c004e082704de8031c01de01e702b3804d416c900ef8000820dc104e00c7041a82744001e09bd00508277c00120817054682a2402ce0149015b80b64066602e3000582e740632022b041d820c405f20c8c8013c20e400020837041a8003c13be0009040b820bc15560aad00138130c096604bd04118207405de09cf013280adc022605fd019980bdc0622083102b48078c19ad002780048205c14be082f0007830ac10720001041b80284106a09df05028280c004e01e702b3815cc16ca08290131803bc107606fb010181e8c066202e305ad80adc057e099f0163811140a3100ef855682aac102e0573041a820dc1052026302ff828141406056705b280f7c03ce0a5f04ef80274056e099904cf827441396013505978207c018200ed826a8208a013b0817052f820dc15160a89019980b8c173a022f0065808140402081d04168281c14e604270684810340932061b06954009e00120817052f820bc001e0c2b041c80004106e00a1041a8277c02ce014900528009c107602f5018c80dcc0662033301af80adc057e099901bd4009e106a0167040b8297c1856083904ef8009c06e6033301aa80adc133e09d10038c272c165e0059826f8207a004f08370052830ac102e0a8d054482e740632031104188195403c60abf02b1820a4154a0a0902c88005607ae04048000c20d4001e09df00048205c105e0a05050182a34150e081b02ba814dc10460015041d800040aa2054f031e8190407b6083903648009c104e00bb04de8274401f60119007082b34025602d904108022c044a0c01040e817dc140e04c5053380c32004f0015041d820bc151a0a8700048205c0aea000102a8818f410720107041a81b240ef2054f01ed81c440c82078503cb80f5c0ed60799029b8208c0e720767005081dcc0f36000f04ef81e0c0e32075f054581d4c0eba0a8903a781d34155e0aab05028280c102a081b052f813040e7e0027011281c94103a0d370503829cc080e0b0d038a80164018200bb003b81e340e920735004e807cc0eaa082b02978182c00e20a0d00848124c149a053303a281cec07d20a91054c803ac0eb6082d03a881df4057e02bb0103809ac01d9) (ReplayFast.packedGroup 2 0x81f0671832a419ae00130047829040bfa0a2505e380dd6086604548158c20dc018203d7041a8059c14be01f701ce80c8c06560331019980dd4107602f501c482d7c04ca027d040f8137414de03ed04e78274405620253040e81056097a083b054582a340a2e052103478042416e2020d01c140fb6106a09df054582a2405720c45014980b1c0522))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d104de820dc104600c100b382aac140a0a0305568205410220a8b040d80b64066602d5008c8337c0016011705ce80c4406320821041d8037c01c60831030e8078c0146) (ReplayFast.packedGroup 0 0x16bc20a4195202d700094028e052a08208047c20d4104e))))
def a13 : List (Nat × Nat) := [(0,0x1f20f006182000a8037), (10,0x6c03541700a004e8264110018), (19,0x1f80f006182000a8037), (44,0xc306082f407a02c), (56,0x1fe0c306082e01600a0038810007a031), (61,0x141070037c10007f03081700a0020), (71,0xb883f41f00f006c03541860c005a027013208003a018406e014), (78,0x1e00dd06182000a8037), (81,0xc305701c40de04f), (85,0x10007f83f41b40c306082e01600a004f027012408a), (118,0xc306082f415a034), (119,0x2e00f004001c40d005f028013c08e030), (137,0x2e01480780320100071034017c0b00500278124060008), (153,0xbc83c01c00c804001c40d006102e016009e049), (154,0x5e01f00d8061828010007d03401600a8037), (166,0x74030c1700b505802b4110028), (168,0x74030c1700b00568220068028), (189,0x2900c803681a00ba0580280134092008), (201,0xb803c010007103601a00a0021), (226,0x3fc1fa0da06082e01600a004e0248114040), (251,0x5e01fa0f806c03541860c104c82541000740340184070037), (258,0x7f83f41820be05e02e01600a0), (261,0x1fe0fd06e83541860c105e02e01600a0), (284,0x3e81e40be05e02ec16c0b40550288124032), (297,0x3f41b40c304e02640e2031), (306,0x76037018604c), (344,0xfd07c03d41e00e006e03601aa0c3060826412a08003a018406e035), (353,0x3e817c0bc05d82c815e0ad), (358,0xbc838010006102f01700b0050), (361,0xc305d82b415602e), (363,0x3f41d80da06c030c15a09e04e026412408a03881bc09002c), (370,0x1fe0fd07803701860c105c028013806d), (383,0xfd061830417a02c), (423,0x17007f83f41e00dc06183041700a004e02000d0050), (442,0x5e02ec1600af056829011802c), (452,0x2e016007e83c01c00c304e026410007f03c81b00d0061), (502,0x2e01600a403c01c00c304001fc0f206d034018409a030), (522,0x5f81fc0fd07a83701b60c306082f01600a905002641000760370184080037)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81504088169c1672021d85208132c0a45010584118000c106606e7040b829840aea0aa302ef816140b0e083905eb8178403d20aad055880414104e00bb007080874107600fb008e8049c06d2039301aa80d640c8202ef017680bcc066e02a10339819f4095e031f81818195c0b3e059901c1831cc105902a1840c82a3c101e081302f68207412e60ac30577800cc05230035056c40876107208270070802ec102e083300f48280c140a0b4b04eb81b9c14c20aa302ef81784154a0aad040a8204410360bcd0247816a40b4205a7041682904027a01ab0410829ac0a0e0611002e8087415be0471025780a42035709a90416820e4104e00e1005d82064151e00f704c2804740356036900cb8067406aa0359015180a84053609eb017680bcc05af06890162c0d04053f034904f640876107208270070802ec102e01e903738298415460a6b02838184400ba0adf00f38207401ee0973008e804a6024e0c868082c208c0006083303738205c14c2057505518177c0b0a058702f082a9410720bd700f482064151e080f0409829dc09820d3d0300802ec011e083b007d804a4104202b1008280a7c103a097306438049c06c6012101aa80d64136209b5010e40ac61042083303738205c14c2057505518177c0b0a04c102f082a9414ee0d3d041d803ec03d20215040e825cc00620c870093801ac17560120810ac20cc0dce08170530815d4154605df02c2813040bc20aa5053b834f4155e0a05050182ab4102a0a0702f682b7c080e0405031182c34149e054902cc80fa40fb206728094c1b9c102e04c10530829dc1a7a082300f4802ec011e083b007d820e40c020a03050282d2c13ae0aa3055782aac18ee052300ca8139c004e0609009480184182e0c6704ca8333a032b0a77040b8298418ee0523041d816ac042a0d3d007d802ec03d20aa305028280c102a08110265829040b3a0a4f02d18294c16ca04070180804f412ea0a0706378262c163e02a5031a811040546046c8047c20e40dce0601053b82a8c155e0aab040a820440b4e0b3905208148c09960027030480184182e081d04b98333a000708170001815d4106601e905018281414c206e7055182f5c169609d702ef816140bc20aa5041c804ec011e082704e8802ec01c202c100ca80ab4106606e7040b82984154605df02f082a9403d20a050556820541022081b05e6816840b4e082d052080a5410420a6b02838017408e201e7025781314052305cb040e4017614d60a03050282d2c155e0aab0219810e4103e060904bc818ec00ba05ed00308207412e60ccc80f3c2084102e0a0505018205408da0471050b8101c161a049901f44023e0dce0a61053b813041a7a04bf03eb80b04011e0195841d8048e051e029100674023e0dce0a77069e81fc415460aaf055582814155a081504088206c0b4205a7059c820b414820523014a8132c14f608210304811c40c7607cd02f68107a000708330373829840aea0aa302ef816140b0e05e10552820e417ae01e9055782aac102a0811016c80b3c0006008f0413802ec01c20bd9007d803f401ee0347041d820840b4e0a6b0520818cc15be0635040e8331c139a0973009181822011f057500f481b9c14c20aa3053b813041a7a008f007cc270c139209cd04108207c103a0c770503817b4182e0523007ac111c0849008f8373829dc1a7a00bb041c8180405a202cf01cd80b6414060a0505a582a8c10320a8f04078204c004e008f0663809fc182e0631031a82074068e097300908321c158609b104da82084006a05ab030881864107600a1810a8027617d603848047c1b9c14ee0d3d005d820e40c0202cf01b882064151e080f0409820541022035501ac8190405de02ed0179819cc0bda081d04b982bbc190e0ac30410800cc006a0c7704af8148c049a04cb04f682904066e05a7041d4009e14060a0505a5820e415460aaf05558207c05020979002d8182400460c17040e4000e058a02dd01b880b640aea083300f48280c140a0a61037382a8c17ae0b4b04eb8177c0b0a0587041c8178410320a8f04078204c02760027041382744017600e1008b82f6406aa035904c882654131609b104da803ec01ea02ed01798061410760bf504f5827f4091e0011000182fa2004f02cf01b882a94102a0811053b813041a7a04bf03fa82e4c0176067302f6818ac103a097306438011c104207cd063b811c408d60523053d8003e141e0a408000c0024102e082f05028280c102a0811054682a1c10360835000780004078203cb01dc80ebc079a0837041382d8c10760575029b8297c0982063d00618208c0f3e0551040e816240afe058d02e98126c017a0b4b00e28147414de0a6906548138c103e082104b9809f40046097905b582b3a0003083500078277c0012081704178281414060a8d05438028400020837001380274011e01e702b3815cc07be0b6504148152c05ee0263067e8190c06360823019480cac066203330060803e4056e0b5f013280fb4107601950413826f40bf606a680cac20d413be083702b9820a404c600f9015b82d7c04ca027d040f80f7c14be019500d2c269417ed0195841a8277c106e057304148098c01f202b705af81b240d960265013e8207c09ba06a50340829bc14be0a0505018159c16ca01e7040a82044069e0b39025e8146c103a09bd04b98069201f30a0505018159c16ca083700f38265c133201a48047c0274004e0001041b80284106a000f04ef80024102e082f054682a1c02ce05510571833740a9e082301ed80f5c018202b10413826f413a2008f015b80ae416be0265007c820ec05ea000b00c0c0ca4063100f9841a809f4103e0b5f041382744137a083700608059c13be0aab055680b5c0652031f01988046419be0117007e803e4104200e3030f8299403020cd70009817f4143a0a2505a1811aa030309bd040c82a3c101e081300f1808a4107e022704f08065403020bc504cd8007412da096f04af40b5e103e0167041b8205410220a8b05ce80c441062061d00f18338c05ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaa305eb82d2c0aea05df02c3820e403d201050663809cc04fe0281040f829c40c6a0631060b82074017a097301588209c01c20347008e8049c06d202a1064380d0605da082101ad81844066a083a8158c29c4102e05750419807a414060a05053081b9c15460bd705a58275c0bbe058502f082a94098206010199820ec032a0821015380ac20667) (ReplayFast.packedGroup 1 0x70b0b0702128119405630449051940476133e06e7040b8298409820d3d04e1827241042081f019980652020b082300018280c140a08170419829840dce))))
def a14 : List (Nat × Nat) := [(0,0x78030c0a8037), (1,0x7e03e41e20d506182000e206803000dc06a018), (7,0x3681740af04e024811e08a), (19,0x12c07e03e41e20e1066030c1600ac03800f006a030), (46,0x2000fc07c83c41dc0d0066030c1760af05581b00d004901e00e006a030), (71,0x7f83f01f20f1070837c1b40cc06183041700a004e01c00d806802480e006a030), (78,0xbf03f810007f03e81b80cc06402f010807c02200f007002400a), (80,0x17e07f037c10007f03e81b80cc064027810807c02200f007002400a), (122,0xed07402f41700b005682a4110028), (124,0x8003e41e20e106d03401860c105c02c014009c04c81c0082031), (130,0x7e03e41e20d506182d010006803000dc060018), (142,0x1f20f1070837c1b40d8061830413808003e81c00d005001b80d4062018), (145,0xf106181fc0e206f), (148,0xa082a00d003801b80bc052008), (192,0xa083e010007903b01d00d0038), (202,0x10007f03c41c20df06d03601860c105c02bc15a09c04001f40e006802800dc06a018), (210,0x1b80c1056828013a094), (213,0x7f83f019c0c306002ec10006c02f01700a004601b80d406002f), (243,0xee06c03581860be05c02c01540a004f00dc05c018), (266,0xfe07c83c41aa0c306082b8152070037018006e018), (270,0x8003681820be05c02c015a0a004f027012408a), (328,0x3901a80c804201b80a404e022009002800c004), (335,0x5ec0e406a0330190084022), (336,0x2500f907883a418607203501a00c804901c00dc06a030), (344,0x7683401600ad052828011c088), (354,0x3e80fc07b03901a80cc06402d0108074022), (363,0x7f82ec0fc07b03901a80cc06402d0108074022), (399,0x2fc10007f03dc1e40f107403981c20df068030c16c08003f81c007c037), (409,0x8003fc1c20df06d030c1820b805802b414009c), (416,0xbe03f01e20ef06182000fa07302e00f006a02e), (450,0x1f20f107783b41d00d005c02c015e0ad0548280110028)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5750373820e4098204390530818041856035501b4815ec0b8a0585053b807a4154604ef055782ab4102a08110160820ec04420c6305bc831dc14820821052682944054e040b01a68188c0a92080703394088601760340808ec0024102e082f02ba821d4107201e9000081b9c15460003029b8208c051a011d066380a94104e00bb0070812fc06fa01f30110412fe107208270070802ec198e06e705518281414060c2b02c082d2c04430273013f80a04103e0a7103188305c0c6a081d01a38273404420bd88152c0004001208170417815d410ea0839008e8331c051a01e9037382984154600030277814dc10460a8d0543829dc09820631060b818d40c0205eb040e802f412e604bf02f48153c06fa03d700f9809cc04fe02a504e680884068102a5810b829dc140a0a030631834f40d76059302ca820ec16ca082d008480764060202a5043480e56072a0382825fc2a8c10720cc7053b8305c103a06e7031a818c40982057500f482984140a0a030615816140b8a058102bd82d2c04e6027f025f803e4138203050631412fe103a0973005e820e40dce0601053b82a8c102a0811011080d0418c60b79061b831dc1482083b0410829440a020c89001880a9c069a0381803582e9a068309bd01a3804820443081d04b9802f41072012701b483224068202a0808ec0a34001208170417815d410ea083900f4800040dce0a6105518000c09de0537041182a34150e011d0413826f4017600e101c0817a40aa2054f010b80f6c070a04c5033682074087a09cd04b982f64190a012701228088403e600450653820ac00460a0d040f40e16104e0817053082a8c08f2099f04e182724139a0821040f82074140e05ed01c2411e60c8206e705518205c0aea0a6102f48085c10460839041380384017609bd027782aac140a0a03008b83214025602450110807cc01160ca704158287c141a0407040f82efc004604290224c17b4103903818411820e4104e00e1005d826f4102e057500f4813bc10320a8f04078204c18560381026282074139a0973008b8049c048a0369057780114008e035501ac827c40066003501768257c049a09ed019b8112207030c2b0411820e4104e00e1005d8205c0aea01e9037382984140a0a03040d80e04133e09cd0231c2074140e05ed0202810e4084a03db05e38013a07030c2b041c8209c01c200bb04de81b9c09de01170225809140891011d814680024102e082f02ba821d410720001037382984154600030277814dc10460a05050182054151a0a87053b813040c02046302f4815440a9e064101ed80f5c097e07d5023c80474139a0a3d02c980e04103904bf840b81304107201e9053082814140607a1069e8101c0b26059504ba8287c14120b6504168329403b2086900f980dae06d60354823cc1b9c1546081702ba829841046046302f4820e409820601025f820ec0b2e0478825fc208c017609bd041c8205c0aea01e903738298415560a0505018112c01f601f30090820ac194a0127009580da4141a0a1f00488022c06ba081f05df8101c00de0023001780cdc05420428823cc02ec0faa06e705518205c14c205e90260807a4140a0a03040a82a2c150e059b02d38023c0fc20533050f82dbc080d0463840b8130414ee06e70530815d4102a081102c2815ec08c600f9063182de418ee0a41041082934138204070232c281c103900f98260829dc0dce0a610551803e208c7057b02e281614185608170530820e40dce04c10300829dc0aea01e90551813bc102a08110160820ec08960c6305bc8042418ee0a4104108293414a2040701a6825d4140e02a304c282074017a045f801882db4190d044b841c826f4017600fb00908049c06d2035501ac80bb405e60439019b80a8205830a77041c81b9c102a0811024782ce4186e01d900e1826f40fde00bb01188091406de012101ac80d1c0fda06be8146c0024102e082f02ba821d4107201e9000081b9c14c20aa30001813bc0a6e0823054682a1c063e028d0413826f4017600e104e88045c02560245016c80b04089605e902a88153c042e0641064280f6c0116022100f981f2c194e082b01be8287c14460a0d03168207c0046081d022bc13140849044b827781714058e0449841d8123c088f01d9013440c7e190201ee8146c0024102e0a61029b8208c105e0575043a820e4000206e702608180414ee000303f382de418c601e90551813bc140a0a03040a82044151a0a87018f817a40a9e0a5501eb81e841482040702cb8164c0b2a0a1f0503820ec16ca082d06528207403b2028f0402807cc139e028d016040c7e102e0a61053b813040fce0c6303ee81b9c16f2080d0551813bc0aea08150408816140b8a057b0520830dc18ee0a4d0528820ec1042040b01a680b1c040e09c502a480b040cf2039b00d5c202c0705000380048205c0a6e08230417815d400020a050501820cc15460a61043a81b9c03d205e102ef82f5c10720aa502c381614169609d70001817bc020a0827005d80384079a043d05ec80da407260445032080bbc0872067d025781314103a09cd018f806ac0d660cc7031c40c7e15460aad055880c7c10750445841c80d5417220cc7040f8110614e20630821ec03ec01ee0347041d8208414d60be4821cc1904086302ef0339406ae0dce0aa3040a82044091e05a902d08169c105a0a41009e806ac1042041f8535810660c22063281e6c205c0aea049b013680856098a081c8082c17bc106606e7040b829840aea0aa302ef816140bc20aa5041c82f5c03d20aaf055582ab4102a0811053b8130409360be703188331c0c120333041d80414104202a7010a8188c103a059902d1809bc148206750265801a40a450105840b81304154a0575040a8204418ee052302658112c14820a4f06128102c140e0549030a820720007081702ba820cc03d20a030502829840dce0aa305eb82d2c13ae05df02c281784154a083904118000c020a099f008e8209c138609c904e682084103e081d0503817b4098a0385860b80e1415bd) (ReplayFast.packedGroup 2 0x183810b829dc0dce09bd03f381fac0176043d05f3819d4024207e503f481acc07260383041d40556102e05750373820e40bde04c1021c829840c020a7700f4813bc140a0a03040a82044151a0a890615816140b8a058102bd80f3406aa0b4b05f380db406de028d04c98266401f20183063182de402aa0a41013482934054b0561041840a36102e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x28d03f381f540fd6018305f3819d401f207e903598164c0cad028d840b8130414ee05ef00f481b9c14c20c6303d0834f4080e059305038207404de026d033a801a417cd) (ReplayFast.packedGroup 0 0x2ab0823055682ac4151a0a87053b813040c02015502f48153c07ae))))
def a15 : List (Nat × Nat) := [(1,0x1f20c304001800a8037), (124,0x3e41e20e106d030c18209c04c81c0082031), (130,0x1f80f907883541860c1034818006e018), (142,0x3e41c20c304001a00a8037), (170,0x2000fc07c83c41d00e106c03541a00c306082d014009904001f40d8069030815006e018), (213,0xbf03f81ee0f107082000fe07103701840bc03e), (266,0xf906182e4132028), (272,0x5001e20ef06182000c204101e00dc06a030), (338,0x3781b00d2063030c12c056), (399,0x1c20d506181f40e206d), (437,0xa483f010007d03a01b00b803c), (448,0x9482b80dc04f01f00c005e026), (450,0x1f80f907a83c41c20dc06a830c1800b805a02000e006c03080dc030014), (458,0xa483f810007f03b01b80bc03e), (486,0x10007c83741aa0c305001c40d2018), (524,0x8003fc1e20e806802c015e070), (527,0x4001fe0f1074034015e070), (536,0x10007c83d01d00d805c01f40ea035), (540,0x10007c83a01b00d505c01f40ea035), (542,0x7883a01c20c3038010407e037), (544,0x4001e20ec074034015a070), (546,0x2f810007e03c41d00d006182000e807002e013408203c), (547,0xb003c41c20dd06a830c10006102b8140092020), (548,0xf907883a4186028), (549,0x8003f01f20f106c03541860b804001fc0d8068030817009204101e00dc06a030), (555,0x7c83a01600a90520264110028), (559,0x5702a00dc06801f00e006e03001780a401c008), (561,0x8003f01f20f106c03541860b805a02c01440a004c821810808003e81b00b803c01c00d4050018), (562,0x618264112028), (572,0x1f80f907a83c41c20dc06a830c1800b805a02000d806101b80c0030014)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x727040e802f412e6010d03b0820c40a6a0c9b03278193419560799041d8197c0cca0789039d811ec14820107008481e1c0a9a078d039b815f4154a0745028780f6c0eae0b4b02b0816ac0e220b0d010381c5415f60731004080a04198e02770396811e4008a038d004b80e1c0697034b0045411e60f02077b03b782a2c0ea60a8d03ae82a240e9e0a8703a6800ac0e3e0215031a8134408c2045b03ad81c8c0e56070e810ac1dec144a0a97031481d6c0efe02148040c20e4021a0535041d820c419560c9b0326804240a1e05ab01038280c15120a8d040a8204414820aa502b082c340c9e05eb0414817b4103a0973005e82064151e080f040980204136609b7023c82b0c008a0035001481b7417d6039f01c3411e61076036301c6802e40dba03830110c27d4015d0215854581d4c151a075d054481d3c150e074d0011800ac0e5a071f022981bfc086a07288086c17ac105205ed040e825cc017a01d900e1821c4045d008182f5820a40bda081d04b9802f410720a03040a82044151a0a890086820c40a6a0c9b0327819341956083b052080424154a050f02b0816ac161a0207011580dbc0486023b01aa802c4010200448086c207412e600bd010a403f60012081702608297c000206e9008e8000c0a6e08230417815d415560a05050182a2c151a0a87005d804340aa2054f031e8190407b603d7041c81804051a022102f7803f2051b0817052f8208c098206e9041c81804137a0a7705028280c103609c304e4827341042081f040e8281c0bda042505e38022c0482028d0160c07cc0567082b030380992051b081d02f6816ac107206e9053b813bc0682022b025f8081c0c22083a8110c205c14be0823026081ba40c7a0839030081904021a00bb0277815d415560a05050182a2c150e028d007ec03f403e6082b013282a74198e060702998207c177e097b050f8101c05660428807ec205c0aea0cd7052f8208c098206e9041c81804021a09bd053b813bc01fa024501b4808ac044e035500e18078c198e06c9025f820c40cea063103238150c107602070416403f6102e0575066b8297c104604c10374820e40c0200bb04de829dc09de01210110803ec01fa04bf041d8148c0682004f05f08008c03b2081f0265814d2051b0a5f0411813040dd20601005d82a2c150e05eb02f68197c1052081d0146807cc10560265054e8331c0c0e0533040f825ec05670023002dc016c01330099004540a36103a0973052f813040dd20601005d826f4151a0a890146820c40ac602b30093809141912022b0410808240b5502b3805d826f409820a5f0374829dc02420221007d803f4107602b3029140436102e04c1052f81ba414ee082302ba82aac140a0a030160818f40afe058d023c804340bde06150339820740fb20a07058781094056b0d2b015a82efa08f309c304e482084103e02b5863b82f42021b063d005d826f4102e04c1052f81ba414ee0575055682ac408f20cd70339819fc03c607f503ec81fe41922024501988090c056a031d02718037c021a007d01058207c0162065703018332417fd047982c6815fc0c7a0c2b005d826f4102e04c1052f81ba414ee04ef02ba82054102205eb02f6811e41052081d04b98134c056a04e3006f8082c0a46081f041d831dc0c060c710354820b415060b37054b8290409bf0a5101a64134e0bd6082902f68207412e60c2b02778049c048a0c89027f808ac1042083b0103816aa056b057f005d826f4102e04c1052f81ba414ee04ef02ba80884024202b5007d803f403b2083b0291832440d2a0d310123819ec0d7d02c186158208c017609bd040b8130414be06e9053b813bc0aea0839030080b04198e04df0269817bc079a0cd7025f818c404420a2b012281014044e054900f1819ca09bf0817052f8208c098206e90300830ac137a0a770277815d4140a0a03040d8270c139a0821040e816ac1a6e0a0702f681094080a0439025f82f1c07b6054903088022c0ce6083b01208078c171504d3840b8297c098206e90300830ac137a0a770277815d408f20cd7025f80884048a022b01138070c03c608310339819d419aa054903238101410760a2b050b8131e040e034c825fc331c140a0a03031d818dc153a0c7e823cc297c098206e90300802ec137a0a8d0544817ac0bda0829040e80a3412e60831015a8049c048a0c890231c08ac19aa082102b1816ac0c8e044b8103820ea056b00bb04de8048401f602b481c9c331c15160a87013c809dc0c5e0385840f82acc105502c1840b8297c104604c10374820e40c020c2b005d829dc0aea034104e680b040bde03cd030a810e40a920355020280da414560221031940d06102e0a5f0411813040dd208390300829dc0aea0a0505018206c08c502c1852f813040dd208390300830ac09de057501608335c0872044b05f080d5403b20369015a40b0614be04c10374820e40c020c2b04de813bc0aea0a8d0544817ac0bda08290225820ec051a083103238158c056a0245066a40ad6107608310323802ec137a04c1052f81ba414ee02210090803f40a460a4b0159c14d4054b0a7d036140a36103a0973005d826f4042b01d904388089a03070aaf0558829f402ab0aa703fb81a2a023b000300048205c0a6e08230417815d400020aa3043a81b9c03d20839008e817bc02aa02b30663818c40c72099f053b829ac14ea0a71041382084103a081f005d803840442003104b98008c18510155808e80024102e082f02ba821d400060537000082a34150e015504138060c0aa2054f01ed80a34056a09cd010a80e12051b06410411820e4104e00e1005d826f4102e047906428045c098a01f30095820741056037d00458181c0046081e80c1c0024102e05370411820bc0aea0875041c80554104e00e1005d8000c137a0001008e817bc03d206e70530813bc151a0a890543830ac0b8a03cd021e82f64048a036901aa819040872054d01f88111c054901558000804740bde0009040b820bc0aea0875041c81b9c14c20aa30001814dc02a9) (ReplayFast.packedGroup 2 0x2070057802c4045603870019801b4071b09b304db82fd2012f01d900e1808ba0103077500048205c0a6e000103748130414be0a77007e82de40a2e0a4b0411820e40c0204e703a081e5c105e0003061581da416fa0749039f804740ee604ef039c815d40ece079b038c81d7c140a0a0305588205410220a8d054482a1c103605eb02f681d441052))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa8f05028280c101e0813040a82044151a0a8901a080d5406ce036d01b780e7c012e0831029a8326c0c9e064d0655820ec1482010902be82a940a1e0b4b02b0816ac161a) (ReplayFast.packedGroup 0 0x2c6102e0575041181ba4107204c1021c8335c14be06010615813bc1032))))
def a16 : List (Nat × Nat) := [(45,0x5a02b00e806c01e00e006a030016809002800c), (64,0x3f01f20e906e830c182080034015006e030), (75,0x2c00f1070030c10006102e015c0a0049), (76,0x9682d00e803c01c00d4048014), (88,0x3f01f20f107403801ba0d5061830417e0ba05a027010006c03080e006e018), (126,0x3e41860c10400150082037), (134,0x7c83c41d20e006c030c13208003e81a00c205c02b814006e035), (142,0x1f20e106182000a8037), (170,0x1f80fb07903c41d40dd06082e80e2041), (193,0xfc07d83c41ba0c306082f40e2041), (266,0x10007f83f81fa0fc07d83e81f00f407803bc1dc0ec07583a81cc0e4070037c1bc0dc06d83681b20d706a03301960ca03c41d80e9068830c1600af05680d4052025), (272,0x13605b01d80de06701f00e006e016), (326,0xfc07c83c41c00dc06a830c1820b404001d00c204101c00c4030014), (338,0x8003fc1ec0ee05f02f417607e), (345,0xf106e030c15a04c), (346,0x10007e83901b40c306082e016c0b4058029c14a0a004e0218108037), (352,0x3c41b80c305681f40c205d), (416,0xfc07c83c41aa0c306082d010006c02e00e0050018), (421,0x2680b403e81ec0da03c01c00d4048014), (450,0x3b01a00ca062030c09802c), (454,0x53019807b03601840b804d02481080740220108048014006), (457,0x1e20e906181f40e206d), (549,0xfe06181840be04f), (561,0x16007c83c41c00dd06c035c1a40c606182000c205c02b014005c020), (607,0x8003c41dc0e806182c00fa06d), (611,0x3781a00c304701fc0c205f), (617,0xa083f41f20f107483801ba0d806a830c10006803080e006e020), (623,0x1bc0d006182fc13e04e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d051282bcc088a083b032e80906041a05628096c113c182a04e88086c208c104e08390070802ec15560a0505018206c103a0a07053a81314084a0bbf05e380acc011601f3009580d9406aa0bd9007d80d1c107606cd025f400a60c8208230413820e401c200bb04de817ac0bda05ef041482074139a0973008b82d9c024e012b00148008c0122081f003780acc054201f301398321201030009040b814dc1046001f0413820e401c200bb0001826f4023a082f0277815d400020a03054682a2418560077066b80204103a09cd008b804b4048a00970115820c419aa056302b0819340c9e06470586820ec01f6010c8040c0024102e082f02ba800040a6e08230001813bc023a001f041c830ac00ee0cd7041380384017609bd050182a3415120a07053a81314010206cd041d803ec17b2012d01228025c045608310103808340b56056302b0820840c9a064f0586834ac042b00af0018832c201030009040b820bc0aea0001029b8208c000604ef008e8007c10720c2b003b8335c104e00e1005d826f4087202150516828a414ea0a71020282074103e0023004040856105e0009040b815d40a6e082300008000c09de011d000f820e418560077021c8335c104e00e1005d826f414060a8d0544803f4139a011700968091406d2009701158089c06aa083100f1812fc19aa067501a3815840c9a064f032382c341076010d80578081c006200ce807ec0024102e082f02ba8335c00060c2b029b8208c003e0827005d826f4023a04ef00008281414060815054682a1c1036081d050381094160e0bc7004081534080a040906698295c161a049901158089c07d20d2b00f1816ac040e0c2d033a402061856057501ed815240116067301208078c044d0077841380384017609bd054682a240bd605ed02f7804341052081d04188273412e60117009380914190e0462800fc047400060009040b814dc1046082f02ba80004140a0a03054682a1c10360a7703748297c098200fd05be8145c16f2001f02a88153c0c7a064101ed80f5c10720601027380acc03e6008102f780cf406aa021501b2802f400ee030f004640cf60bde0cd7041c8205c155e0a05050182ac4102a0811054582a34198e06c9025f818c414560407058682934092603e90520815a41962026f033a81ad40ab2083b0121c2dc4046f033d034640206105e0a8d054380024102e0575000f815440c7a08390001800040a6e06e902608297c14ee00fd05bc8145c0a9e03d704118180409ce02b300f980f6c0c820b7d008e813bc0e32075f05028280c10360081011b80304017a0077033a82074092a0a07021282f1c160e00ad069581184097d0237841c80acc03e60817052f8208c098206e90300829dc09de0575055782ab4042a0cc70364812fc04fe0281031880db4144a0a2b054b820ec080e082d0084811e4149a020703118118408b604530658800ac0116038f01208029c070602f5033a40856102e0575066b8297c104604c10374820e40c0204ef054682a2406aa004f01a080dbc073e0029004b820c40a6a0cab041d8029c0cea056300f1802c6041a022e8053c20ec0212081905478203c1026049501818143c0b560207011580e0c070e09b304db8310a0103083903748130414be0a7705bc8145c10460601027380acc03e6065f033781e34104605ed040e802f40f16072702f581d440eea06e902608297c14ee0b79028b820e40c0204e703a081c440f0a079703b582df40e92073f03b981ce40ece079b050182ac4102a0a8d05448206c021a07610418814d40ac6055f065581e641076020d069e82c34092603ef0083804240eda05ad038a81cec08f60745028781d6c0e6e008104cc8271c138209cf011581cb40e62036f012080d5401160cc70053402061076010903a281db41072010703cc817ac105205ed040e825cc104600bd039381d440eea0741038881e140f2e076b03b981ce40f360081066381b2404ca0281039682d9c005600a703988117408d204530512818d2014f078103bd8029c0c6a0a9d03ab80852014f0a8b03a982a340eba0a8903a782a1c0e9a0629023c8118408b60467051981df40e46072b050681d5c0df90081841d817ac105205ed040e825cc104600bd041c82064151e080f040980d54009e036301b280dbc073e0029056180244045600350053826cc136e004185f580e1a003f0001053b81ba40012081702608297c01fa051705be80474105e00030277815d4102a081106158292c003e057f00e2834c41a7a0c77041d8293414a2050104108101c1456001301a680a8c060200218655820c2003f0001053b81ba40012081702608297c01fa0517052582de416fa011d0001814dc1046082f02ba802c40722082f000480004102e05370001804740dd20a77007e82df409820a5f05bc8145c149600b100408266413260823041c81804185604ef02ba82064151e0a0304078204c102a0811054682a24150e05ed00868207410620535005e827041936064f0326832ac10760821032f82904021205ab02a682a94040e03db02b0808ac161a03990121808dc048200af001080e1c003e0041001a82fac031b02f30045402c61072081702608297c0dd20a770411815d40bde03cd00c6802c2079b03cd02f78205c0aea0cc7025f818c41456040502038152409260615040e8109c0ad3046106954020600020a77037480024102e04c1052f803f40a2e0a4b05bc82df4023a0003029b8208c105e0575004080e460722018d8060802f4031905438503810120723081702ba8208c0dd208390260810e419ae0a5f0300830ac14ee04ef040c82a3c140a0a0304078204c102a0811054682a2401620cc7025f80db410760109023c80c0410620c9b0327819341956050f0520816ac0afa0aa5010382d2c0ac20383013f809dc161a039f01c880e640c6200af01ad808ac145606ef001a81446136604f984db82faa0603083b00e181e8c06020ad0823cc1864054e082081b6c335c0a6a06b500ec8025c0cea033101b3c0bdc0639) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x821008b804640b5600df0071803ec103e083b0301813fc0d5202470341814d403b208688014c0024102e053704118007c104e00bb0001826f4023a082f0277815d400020a8d054482a1c107200e10040815440a9e064101ed80f5c00520cd7008682734022e012b012280da40116002300158207c14e202b300f98025c0456035504188331c0d92) (ReplayFast.packedGroup 1 0xef063d0413802ec137a04ef02ba817ac0bda05ef0269801dc1052081d066f8273412e6))))
def a17 : List (Nat × Nat) := [(15,0x1f20c306082000a8037), (16,0xd806182fc13e056), (20,0x1f80f906182000a8037), (32,0xbf03f810007f03e81d80cc06402f010807c02200f007002400a), (59,0x10007e83e41e20e907003741aa0c30600270132080030817006e035), (83,0x17e0b003f81ee0f1070030c17e0ba04f02000fa06403081700a0037), (88,0x160070037c10007f03081700b0050), (126,0x10007c83a01ba0c305c02c010007402a00f006e028), (150,0x3f01d80c005a02c015a0a404e023007802c), (198,0x13405a01f40ca03c01c00d4048014), (266,0x26c0e806182e016c0b005302200ec03e01c00dc05e016), (283,0x7f03f01f60f207502e80fe07d), (288,0xf606c035c1a40c603f81840be056), (289,0x7f03f01e40ea06f03701b60d206502e80fe07d), (384,0xfe078838018608003701840b8057028012407c037), (435,0x17804001e40e806802c015c070037), (572,0xf1077830c0fe06f), (636,0x3f81f40f60660320184084022010807802400a), (648,0x1fc0fa07b03301900c2042011008402400a), (673,0x3601700a90500264128018), (692,0x1de0c305f82d814e037)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bd011380cc4102e0a5f041b802940afe0cf1004082d6c06260407041880bd407c6083b009ac34c40415002980048205c14be0001053b8000c106e082f05028280c102a0811054582a241072002902bb8159c0ae6056f01ef82d941052083300e180bdc185609db011780e640662024b00538350416b600c10065803441046081d050381034161a00b30079820b417360521054b8185c0a7a0d09052982a9417a900f385028205409260a4d01f44029e106e0a05050182d9405ee0817052f829dc19e2026f040e8281c097a04270206812641a560b0d0059816aa0053083900048205c14be0003041b80004105e0a8d054480294029202730014830ac13b601e300798029c0daa083b017a80c5c0662022f004b80c3c041a010d841880f940ac100a78014820e4021a00f300ca826f4001208170000809cc0006083700f1820bc18560149052f829dc140a0a03040a82044014e0afd01ec812cc140e040b028b81464103a0a4d026d8135404de0bd5040f804d40afa037305a580c9e050203548053c00a41072010d007980654137a0009040b8000404e60003041b8078c13b6082f06158052414be00a5054682a2410460cef01ed80f5c014e04a9025e80fc4103a026f056080cc4045e0097018780a8616c208308053c208c102e0273041b8078c13b60839052f829dc16f20519030080a8404de0ac101b980e74064a033101aa8022c012e04bf04f7820c419360cab035a8029a05430817052f8208c10720601053b828141406081b040e8281c164e042702128124c0ad20bc7025f8013a032b0009040b8000404e60003041b8078c13b6082f06158052414be00a5053b82a34151201950113809bc0662081d018b8281c097a02f7017a80be4080a0831041d8158c07ae06d505528047201e70009040b8000404e60003041b800a403c6010d041c80524105e0a5f0052829dc102a081101908176c0b0a05c502bd80c5c064600f3015080f640966040b00788145c149a0bd48150c0024102e00010139820bc14be08370052829dc102a0811067780f6c04fe081d04b9809bc191202a0813fc205c140e027e8079c205c04e6083700f18297c014a0321018b80cc406e60a03050281604169605c502ed82a8c13b60c2b041c829dc151a0a8904de81f9c0faa02690118818cc088a083102b180c3c0d6a00e10079815841046052301f982bf20053010d00048205c00020273041c8000c0292082f052f820dc014a0a7705028280c102a0811054482a1c10660c35055180c840b0e058502c0815ec0de60b4b04eb8047412e6026f018c80c8c06560029064e834f418d60d5d025982904105a0cef02ce80fe416ca052d00ef821a200530003041b820cc06420009040b820e40292082f052f802940632032301b9800040de60c35053b8205410220029041182e4415fa03d902598207c140e040b026a83224149e052304108087609da0a40808ec205c14be0aab05028280c102a0811040e8281c097a0add065881094080e0499069582efc149e0c77010e40436001208170000809cc1072000300a4820bc14be08370052829dc140a0a03054682a2410360cf1004082bf410460cef01ed8043418560cf300f1804d406460325019380cc4023a019501178025c132a09bd041882ba4061e06d502da82d840ac60b0d01f880be417360601027d8140c011608210695802bc1912003105e3810ba061f0831041b82ab415620a8d0544820ec041a02f5032d8158a023b081701eb80f6c14be0081057e833c404e608370052829dc102a081102ed817140af6011d013f8207412e60c870150c31ac10420a41063b8269c141e0c6301f88104204ff0817052f829dc140608150408812f4164e0c6305bc829341481010d841780024102e0003052f8020415fa0cef01eb833c400020273041c80524106e00a5053b8281414060aad040a8204410360833061a804341546032102c0815ec0de60c9d018c834f4103a03230254825cc190e0c6b04108290418ee0a0f06128146c12f603d3021f8172c08e50273841482a8400250195800182cb40269011d8040833cc137a0c2b041c8208c01c20cf1053b820dc15560aad055882a3415120aa300f480c840bb605c503f381f540fbe031902fc80dcc064a0331025e81f4406aa008b02238331c0f92083102b1818d4085e065b0308834aa021b082f00048205c00060a5f004082bf419de03d70411833c4140a0a0304198161c0b02057b001482d2a01030cf1055582ab414120a0702fc400a610720009040b8000c0292082f052f820dc014a0833019080c6406e60b91040f807a413ae0325019180e74000206f30551830d414ee081905478203c102600e101aa8331c02760273013f818d4068e00290259812f419de081d01ed8273412e60047004882bbc18f50077801a831e2005306f3040b8297c14ee0aaf055680ccc10760195023c8188c003f05a501c14000e00020009040b820bc151a0a8702ba814dc10460003008e8007c104e09bd005d800a40c7a06d902a88153400ee0cd700868091404760247012581e740102012b006f8038c103e0603035480a84098a081d04e6825cc02320347031d818dc144a0bbb0015c00ac089d02a18413826f419be082102d581e74102e0575066b830ac0db2063d033f819cc03c602f90150820ec01f60207000582b4c0c3206368150c205c0aea0cd7031e81b640ce601e3033f816340afe04ef040a820440c220683035781ab40c7606370520828bc143a049b04d381a7a0257079d041382f64022e00fb01a3827441392083b06878207a0103082f00048205c00020003008e8007c104e09bd001482a34150e0575031e815440a9a05370411801dc021a0245005d80384171200808086c15d419ae0c2b036c818f409de0a8d0544813fc192200970115820ec03c608310106819cc01fb03f102b04020600120817029b8208c003e08270070820bc00020003008e800a4151a0a8702ba818f40aa20077036c8207414ea04c5021c803f200ef058d061581b6400ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9cd04b9809bc008e0045018980c44011300a9004482e5a032b05830419820dc03c60a03050281624169609d902c7826f4044e0331040b8297c014a058d02bf80654056a026f05ad80c4c106202f5017c820ec193604cd010540ad6102e0a5f0555828141406081d050382c9c084e0425024c80ad2032b058304198280c140a058905a5827640b1e) (ReplayFast.packedGroup 1 0x6560aca0631031d82d94055a03008054c208c0b060833041b8078c102e0a5f00528280c140a058905a5827640b1e09bd0113809140662023b00ca812f4103a))))
def a18 : List (Nat × Nat) := [(1,0xf906182000a8037), (15,0x2fc0fe070837c19e08003f81d80dc03e), (20,0x3f01ba0c306082000a8037), (21,0xec05e02c015a08c01a80b0052025), (59,0x6a032010806e03501980a404e022009002800c004), (64,0xf8074830c132089), (68,0x5000f207703a818408203701a80a404e025), (83,0x15607c03c41ac0c306082500d206102c012406e018), (84,0x8003f41f00dd06c03541860c105a02c010004902080dc030014), (121,0x1ac0c305f825c06e016), (126,0xde06c035c1a40c605c826412a056), (134,0x6f03601a40c606182dc132056), (142,0x100074037c1b40d806a830c1820b004e00dc050018), (149,0x5001fa0f1074030c18008001e00e006e020), (154,0x3fc1fa0dd06d03541860c105c02c014009e), (202,0x8003f81ec0f107603a01c00de06c03481a00c606182c012c08604202000c205c028012407c037), (270,0x6d030417e0af04f027012408a), (313,0xf106c030c132048), (319,0x8003c41c20da06183041680a904e0100030014), (336,0x3fc1b00d2063030c12c056), (346,0x2000fd07403681860c105c02d016009c01b80a0030014), (391,0xfe07c03601860b6030817c0ac037), (403,0x17c07e02000fa07402e013407802d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e5065882efc1a56021783088343a01f708170139820dc03c609bd00638281414060aa3053080c840dbe05e9018b8085c0652039d019580cbc19be079d0410803ec1076059b030882d9404960cf100b382bc20497059b041b8031c137a0cdf0410816ac064208170530809cc03c609db050182ab41562013d0108819ac080e024b02448196201f70cdf041081e7401f6000b05e782f6401d206348125c26f419be082102d581b7c13b6081504088165c0b4e0611052081a0c0a0e06c30401803ec10d2024984cb8046204230b0d02ad802ca006708330530800ca03bf0003041b8031c0052000100048205c105e0a05050182a34150e057702b3815cc0ade03df05b2820a41066054b00e180bdc137a09db067e808a401570331018b4011600120817052f8000414ee0003041b8031c0052082f054682a1c15c602730632833740a9e0823037080f5c006609bd04ed8078c03be01f7019180cc4045201c30108802ac192e00448108c20c4151a0a89025480fc416c2030e8022c205c14be003300e181b8404e60a77041b8031c0156081d04e6825cc008a0c89001182084103e05ab026e8081c19b2083a8055c20c4102e0a5f040a8204415160a0705708101c061e03e30671802aa03ef083700f18205c07ae031700fb80bdc05ea02f90678809bc1062083b00b2816bc023901df840b809cc106e01e303708208c14be0a77006382aac140a0a03055180c840fce05e9018b80e740646032b00ef833c404de0631040e8180c140e04bd05df8109203bf0817013981f7c0fce0837019082a8c03c606e1053b8031c15560aad00ef812f4103a05f904e6825cc008a063100118039a03bf021703708205c14be0a77040a8204403be083102cd816640b3a0593041d820b41a620a41007d8148c070604ed01518208203bf0817013981f7c0faa09db052f81f8c00fa040704ba8281c025708690072c3224019d007d85028280c102a0b0d057b400ce168a08328014c000c106e078f03cd8000400120817038c820bc0ebe0a8b03a982a340eba0a8903a782a1c0e9a0a0505018206c0052074b04138031c0e7a003302bb8159c0ae6056f01ef8151c0eca076305b281d4410520773041981c4c0f0e01c3017b830ac137a09db03b6808bc0f120769012280cc404960cdf03ce82d6c062e07310410833c404de026302d5803940eee0725040e81e040166077f050382ccc0e2e01bf03ca82d8c0b12012b057881d5c145e0a25054b810340eb604b7025681ce41046073b006f8038c00fa072d040f81d0c0e6a0603068781dec0c6e0451022781e6410760691021a8108401f60793039481c8c0e8a06fc80dfc2074140e082701778336c1046081f006cc104c015304b70212400ce0006083700148209c018e000100048205c105e081905478281414060a8d0543809cc0066058302ab8163c0b12058d041981534169609bd04ed8078c07b20c910411809140732033101248337c104205ab0072802a40d8e0699034b81a44107600fb017a8081c00160bd9008c80c5c06260ad301c38036401be0993017880bac04b609f904f680a1c0692028501a18058e02de01848054c20dc104e00c7066f820840f3a00a906788059c025606370074c037c01cf0603040f403960b56083304de80d1c0c320611041d8036e05ea0b008054c20dc018e031305ad80bd405f20831041d8326c0c22009f8341800d60a0e06c28019c0024102e000101398000c106e002904138031c105e083900a4800cc185609bd04ed8078c006a0227012280cc419be0cdb03ce80c5c06220821040f80bdc05ea02f906788059c04de083b00b2820740c220aa50503834440b220a4301eb82b7419dd00358139820dc03c609db0413826f418560839006382ab415620815040882a341512032102ed816140b8a057b018b80ca406e60331066f8336c0f3a026904108207c1062016502d58158407ca03e3032d82e2c1482061102198141c0d7e046d053e81a24142a035f06638114200670009040b8000c107201490000809cc106e002904138031c105e08190547828141406080f05568204c15620a8d0543820cc15460a6101908161c0b0a058102bd82d2c13ae00a900708036c01ce00e500748208c07b2054d001981294090204b7040e8273412e6026f018c80ca4073a0323019580cbc008e0c89001a800dc104205ab004f817840da6083b032d803ec023209b100b28077c027a020f00b1830f4070d0165854682a240277056304184027e104205ab041980c84102e0a610139828141406009f05b28084403be013d0434806fc14120b3305904027e1042081f0538820cc102a081105e68167c0b3a083b0520803ec08660bcf022a8285408dd0033840f829c410460a03050282d2c107208170139820dc104e00c7040c82a3c101e08130558820541022081b02028102c12ea0a1f050382074139a026f018c80ca406e60323019680114008e0c89020b800cc10420487022a8113c0916043306638290408ee035f04d38027c17ea01188054c20dc106603210551820e4104e00c7005480c5c0652037305ec82e4406aa00fb01a38207c198e083b018f81b4c14e206348068c331c10660aa3009d818d201530837041980c84104e00c700ef805941062031905e680ca41896083a8014c000c106e000100048205c105e0a0505018297c0052058302c78162410660b4b04ec802a40aee056702b980f7c16ca0829004b80cc4049600a705ad82e74018200d10156c208c032b04d90588402a6105e002902c1820cc14060a0502c482d2c13b200010370816340afe058f02ab80024102e0a5f053b8000c106e0815040882a34150e00a501398153403c603db01ec802a4032a04a9025e80fc4103a0973013780ab4064603310635808bc012e0a41030e80c3a055b0837054682a2406260b9d017c8157c10610195840b809cc106606e1052f829dc106e0a05050182ab415620815040882a3415120b11069e81464038a06a10698820ec149a04f3028080bd4080e065b0515802040329) (ReplayFast.packedGroup 2 0xa8905438031c03be0ae301398319419ba054f00228208c07ae003304de8276c03c600fb012580ca406620cdf011482084038605ab041880824040e0561041d80f8c0d8e0ce303088290404c70683012dc141c0d7d024b8139820dc15560a05050182a3415120317018880bdc05ea02f906788059c04de0831041d820740abe0a07053a80fc40852))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7fd01be403ee13b6081704138297c14060d3d02ca820b4027a021103358101a018f0827040a8204407f9004580148000c106e000100048205c105e0815040882a2c151a) (ReplayFast.packedGroup 0 0x1df85208146c184a04dd034d825ec07a6))))
def a19 : List (Nat × Nat) := [(20,0xdd06182000a8037), (25,0x3f41e20d806a830c132060), (26,0x8003fc1f40f607702ec15e07e), (34,0xc30400150082037), (62,0x37c1ac0c305b026412e037), (79,0x8003fc1fa0f607702ec15e07e), (84,0x7402d41600a90520264110028), (85,0xb083e010007903b01d00b0038), (99,0x2000ff07e83841be0c30580280138040), (104,0x4001e20ee06c03541860b005001f40da060), (108,0x7402d41600ad0548264110028), (109,0xfe07002000fe07903701840b805802780f806e020), (114,0x128078830c15006802700e006e008), (115,0xfd07883b418602c), (116,0x3f41e20ed061810407a035), (125,0x558290100070837c1b00c305c02c013807603401840b0057024810006e018), (149,0x14809403c41900c305401a00b005702800e006e008), (157,0x3d81bc0d80690318186056), (177,0x14c06601b00b805b028013c09a00c), (178,0xf606f0360186056), (202,0x3f41e20c105c02d4140040), (223,0x140074030c1800b004c82000fa07903a80e0050020), (239,0x4001fa0f507083701b40d0064830c1820be05d02c015e0a004e02481140880420184092040), (251,0x17808003f41f00d806a830c1820b004a82000e806102480e006e018), (267,0x7f83f41e20e805802bc15a070), (292,0xa0030010004101f00e0040009), (301,0x8003fc1f40ee06f02ec15e07e), (305,0x8003fc1fa0ee06f02ec15e07e), (342,0x7e83c41860c105c0280080034)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb81398207412e601d9054482a1c19120169016780514027a0869033582a8410d5005181da80ee40dd608170503817b40f4a040702ae819d2008b0827053b8145c1496057b061b834f4107603a5061a4004600120817029b8208c000600010375809cc105e0a05050182a34150e00bb0008818f410ea058f02c4815fc0b1a003302a682d2c09de09bd01e580f1c0762083b0022812bc098a03f1003682074139a008b00ec81c6c048a00510535829c41042081f007b8037c0982011e8028c26f403b2071b01198207412e609cd0028817bc017200cb80d980efc15e100b980e180764102a0811050e82a84152e082d009e82ddc130a08210308802be1a26046a8047c14341481008b854682a2405410051840e825cc137a00bb00ec81c6c047602470644808441042081f02d58184410d2004d855082f7a008b09bd05028280c166a0673033c817b40bde0647040e82d9412e601d9038d808ec048e012a8014c21a4019d001180048205c0a6e0823005d8000c000206eb0139820bc140a0a03041c80384077603bd01d3820cc10760a6102c082d2c00a2001104cf829ac14ea0a71041082074103e003104b9825e400460b6b002640046105e000100048205c04e600030375814dc104600bb041c80eec077a03a7041d820cc14c20a030502816041696005102c2815ec154605e100148123c0b42082d009e82054102205a705208275c0b520bcd02c380edc008a04c5040e82734002205ef021e818cc0c2606110410801ae130a00310033c065c006f01a900314004600120817026282074139a04af04178000404e600030375814dc104600bb041c80eec077a03a7041d820cc14c20a03050282d2c00a2048f0551817840b42082d009e8275c0b5200e1054682a1c006e001100938069c07f2054d0336810f400ce06328022c205c04e6082d009e8280c140a0b4b04eb820ec107200e1005d801140c82054902028102c140e0b0d003e8207401e6049d04e6819d40bde0037009380d8c034e0357034481b0c068e006783098047c00c3098b00cb401461066048f0551817840b42082d009e8275c0b520cc701408207c14e200d1060b82bcc0c260611040e817bc10420973064482614003b01a700cb4004600da081d04b982734135205a10416804f414060a0505a58275c0b4e05a90551820e401c200bb040c82a3c101e0813001b8049c017201a700288018400d6016900138019c0a0e0611002e8004417ca047102f5803dc130a003100af8047c033a013104d8826d402de09a3000e8097403720c0304af4019e139a09a9041682064140a080f040982044104200f704c2800c4023e019700ce80f5400ce09b104da8184c0536016f0519810dc13460635022682dea0023097304e6826a4105a013d050182814169609d70551820e401c200bb040c82a3c101e081303088017417ca047102f5803dc130a003100af8047c033a00af00988004200db081d050282ab4103605ca801bc207412e60c89002382084006e050703088017408e1004584d48205c04e6082d009e8280c140a0b4b04eb820e401c200bb040c82a3c101e08130339819e40bd605ed02f78192c0d6e064903598207400fa09cd04b98101c142e0a2900228049c017201a700b48057c0262006d007b826140062011f00ce802bc002309b104da805bc00220bf28036c205c04e60821002e8079a008b05ed040e817bc19120c5d0561400be006e046a8014c280c140a0b4b040b820e4077a0833053080e9c107603bb005d81bac14ee04c1008a804140666008f01408207a0007000100048205c105e0a05050182a34150e0003041b800a4008a0827053b8297c005e057702b3815cc0ade03df05b2820a41066054b00e180bdc13b60cfd003681b840c860823006080c5c0646032b019780cc4014e022904ca821a40b56082106448281c097a040d028c801be161a00f28036c20a4106609db05028280c16ca01c30413829dc102e0aab055882a2c15120a87041c819140966006d01ce80cac065e03310053808a4045e099500f9821a41056082d054e814cc142a0bc1029e82c340c1e06168036c209c102e04b3041b8281414060b65017b8297c062e031b0065833c4103a0a07021281034090a0b0d007981482005f0009040b80114104e0a5f0000829dc00520003041b820bc15160a8d054482a1c15c600a50139831940aa20cdd02a781b84006603db01eb807dc073a0323019280cac065e0331007d8077c106200fd001780bd405f2083b02af8338c07e20d3c8017c20c404e6083700198078c13b603d701ed8209c14be0aad055882a341512002f025480fc40abe0b61032d400be104e06e10411829dc10320a8f04078204c15160b11028c834f409c604dd034d826ac19c605b102d68022c0122081f0132820ec0452022f0416800bc00da006f00fa80424136609a301c380e0c049e09f9014e827b201fb0831040b82a34151200fd008e4077e102e0273041b8078c13b6082304138297c038602f7004b808a4132a027f040e809bc03bd027f841381b84102e0a5f053b8281c097a0407028c804740ab60493003e4077e104e06e1053b820741912021104108207c0c0604dd01598146c03e604fb063b813f40d4a083b034280e1a023b082703708208c102e0a5f053b82aac140a0a03040a8204415160a8d058882de40a3204e3026e81a4c0116081f05df82dc400460a41015a831dc103a04f30040834ac085d00fb840b809cc106e003300f180f5c07b6082703708208c14be00a5053b8205410220aa30190817a4023a00fb0418816740b26027f05208207412e60c6a808ec209c14ee0817052f81b84154605e90063820ec106e03210019809cc19e20167013782f9c0c62081d008e811e40d360414807dc209c0dc20817052f82a8c0bd2027304ed829dc01f604bd01fc8207412e60c890635820840b56086904008077c15520211040f8180c049704dd035240846004604028104c16ac0c4e061901be8081e02ee019e80efc209c140608150408831dc03bd) (ReplayFast.packedGroup 2 0x5010410826fc075603af020382cd40ce606790515825d4140e05ef0181818d4069a081d032b80a9c130a003102b08018c03b2016b0434403de104e0a7703758205c14be04c1028b8292c16f20b7d040a82044008a0833027780ee4076a03a5041d813ec16720535041082a9400a2081d005e802ec0bde0673033a815240c8e00690202828ac0c65))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xab1054682a241036053703758208c00220827053b8297c09820b7d028b8292c01ee0b63031e815fc00660bfd02e981a841a620d3d063b813bc103e083b0526813cc14a2) (ReplayFast.packedGroup 0 0x8c09cc0006082f05028280c155a))))
def a20 : List (Nat × Nat) := [(1,0x6182000a8037), (8,0xf907883741b00c304c815006e018), (14,0x9483380dc05e028013c08c00e), (20,0x2900f1064030c0d005802b814005c008), (23,0xee05f02c015e08e01b80b8052027), (27,0xa782b80dc03e01800bc04c00e), (34,0x8003c41c20dd06c03541860b805002040fa040), (38,0x7f83f41e20ee06482c015a070), (40,0x1f20f106c03541860b8054828010207d030815c06e018), (48,0xa703380dc05e028013c08c021), (51,0x6702b80dc05e028013c08c03e01800bc04c00e), (53,0x6702b80dc05e028013c08c03e01b80c005e029), (54,0xc305b02a014e037), (55,0x3581860bf04c825c108037), (69,0xff06c030c12c056), (71,0x7f836817e0ba057827012408a), (87,0x3fc1dc0da05802bc14c09c049023811402e), (92,0x1fe0f107003681a20c3058029813806102e015c0a004d02480c0040008), (93,0x7f83e41e20de06c030c15009903e81a00c205702800e006e02f), (101,0x11008003fc1fa0f107403401860b00380184040008), (259,0x29c0ce03701780ba050027813408c045), (260,0x29c0f107783a41c20dc067030c15e05e02e814008c045), (264,0x9402a00d003801a80b4052008), (293,0x8003f41f40ec06e030415a07c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d1000d820e400a2010b00c58069e10520cd70009817d41526016f04168067605c60b5680c5c042c00a205370411820e401c2082f0080830ac137a083504e880004104a04af000d82a2c150e0175012280dbc05c6016f0135805840872067301aa82e4c04f2082b040f8062c04f60a0d0517814c20317026d040e8281c105e00010412812bc02c2067302a4819d413a2053704118126c01aa011705398103c030b04970658405d6045607a30106805ce1062064d00b2405be106a016b8600805a6188a08568085c01441072082f0080830ac137a083504e88006c0002082505028280c1076012b0085820a419ae001302eb817d415260b4b0416809dc04020b5080a5c0b8c0455010b8000820941076012b0324801440a6e0823041c80384105e01010615826f4106a09d102578006c15160a8700ec8218c048a036f008582884145e0a5f008b8035c0cf2064105c980d5410560121813d814c20217082f0080826f4107200010412820ec025601d9041a8006c00a20863011d809140c920537041180384185609d102578042c01aa097103db8045c0cf2067503d681eac197607b503d8814ea021700010412820ec02560051041c80404137a05370411812bc106a001b04178126c0216081d0069804820257083101f28022a0243081d04b98076410ce08628085c0004104a083b0324801440a6e0823041c80384105e01010615826f4106a09d102578006c140a0a03050382b84080a0b6502a48076410c60679012280dbc05c60ab7006b80bbc0242011701ad8042c0fe607fb036140146105e01010615826f4106a09d1029b8208c0002082502578006c140a0a0300f4817141902005103248193410760b6501638076404060127815d8045605c602308080c20d413a2053704118006c105e0a05050182a34150e08330530821d403d2058702c08320410720b4b0070804040dda06cf041d8170405b2037101cd80b74059e02cb017082e4c0a9a03db0060800e4022a09b90023c0354022d0039841c8038406b2033b050182814169609d1040c82a3c101e0813040e8034c12e6026d008b8011c13620bf5001c81b72022b0839007080d5405e6083b01ac80ce4066e0335019d8280c140a0b4b04e88006c0002082505478203c10260a8b057082b6c16ca03e700938046c132209b100c28268c0dba0175017e805cc041e01148093c20ec06fe0379008a40406105e083504198320403d208750530827440a6e0823000082094095e001b05028280c00a206490326820ec16ca011f0093826e401aa014b040e81f040256010100ea8299c159a082080a5c0354137208390070820bc106a0c8100f48274400360225013680b640202014783d58045a0257053704118035413720a05050180004104a082f041a8006c095e087500f4801440c9a0b650324820ec107200e106408161c14c209d1050381f040202026b01368058408720cb1033980d54091a0c8501b88051c0a45010180f0825c401aa09b9041c8038414060a050417816041696083506408161c13a20a8d054383134056e054d016c80dc4059602db06308301402ba00c100808050c0db90127800082094105e0835000d812bc0a6e0823043a807a400a20649041d819340ca2083900708280c140a058105a5832040b0e0a6104e882aac155a0a8d05438126c189a02b702a680dc4073602cb017080f6c06b20355006080cec066a0337019c80bcc08720115059982c14176a0406808fc20cc0426020f02f080476152a082c808ac281414060b65041d82064151e080f040982a340382014b00de806c404a201b504f68268c05160109808080e0a0183097705ed402ee10460aab05028280c102a0811050382b6c07c20491024b829040a4604cb040f82efc12f20ae7021740146106a00090008c09ac02c206748004c20e401c2083506408161c13a20c4d015b819e406e20003817780d520003082f05028280c151a0a87040d80024102e00010001800440aea057702b3815cc0ade03df041b82d9410520833017b8276c078e03b501e080eac0792082705b1820ec14ee005102a5833f40c8608230060802ec097a081d04b9809bc062a03230195804aa0177081704138297c14ee0815040882a2c151a0517028c813840d360693059c813d416e206bb003e818dc0102040c8028c209c14be083b04148281414060b65041b82ab4156208150408815fc0b1a05d300e28146c098604a90259812f409ba06950698819641046081d040f81b0412e6026f0108816dc02d201528008c000c00020009040b820bc151a0a8701398004415c6055102a78208c07ae0051041b8319419ba0063006081b8c0066082701e0807b407560a77052f820ec017604bd01f88207401160973013780bdc062a03230644808441042081f005ec13ec1a3100bb840b8209c14be0a77040a8204415160a8d028b81464038a069b0349813d419c60b71035d801f40c6e0081020340146102e0815040882a2c151a06eb031e820e401ee04ef01de80ed4074a0827041d829dc14be04c105be82de409f60b39029a8208400a2081d005e802ec0bde0675035b81ab416e100bb81398207412e601d90643802ec02d206b702d9819d4105a010582f5821a201fb0aa3007dc165c0bd100f7841982a8c15a9001180048205c000202730001820bc140a0a03040a82044151a0a87040d80044106e00630413829dc14be06f70052803dc16c6058302ab8163c0b12057f02c6800cc0a9a0b4b04ed807b4075603d9041d8208c038a05d30254812f407f203f1028d82074011604dd034a834c412e6026f00e180bdc103e021104bc8069c0476016901e9808b4131600fb02db8294c105a0a330550821a201f7083b055682ac40d8206bf032c8184c0c1e0bb90683403de00c60827037b8297c14ee027305028280c102a081101da80e8410660c35041d816140b02057b00228169c193a0b4b059c812cc1482081d028d8208c12e6026f00c54018e140a0a03040d80edc078e0031801982d8a00230009040b800440001) (ReplayFast.packedGroup 2 0xd00a1806ec0262095f018e80934162d010b850182814105e005102c482d2c106a001b0080821d4137a04ff017182744000208250257818f40c92067900b080adc04ee0b5f00958076c0a6e0823006b8091c048a058d02bf8205410220527008b8046401c6050b035481a0c148209a701f0819ec080e0a17020840146105e01010615826f4106a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2470198808d4048a0a8d05438153407b6058d040a82044001a052700858045c14420a2d052b8038c02870b4102284003610320a8f04078204c12e207bb000c8057402b6) (ReplayFast.packedGroup 0 0xe38324819e402c202b7013e8207c04ea027705af8301c025601db029b8208c01ae))))
def a21 : List (Nat × Nat) := [(0,0x30c0a8037), (1,0x17c07e02000fa0790360170078035), (4,0x8003f01f20f607803841ba0d806a830c1700800340140082035), (6,0x1780a404601f20c304c82000f206a03401900b0057028013409203801a8080032014), (8,0x10007c83d81b00c305c01c40d2049), (24,0x1e20d806a830c14409904302100f8060), (28,0x5f029814009403f01b00cc061830015008003f81c40d805c024810406a01c), (35,0x140060020008203c01a80c0040019), (40,0x4001f80f907803741b00c304c82000a8041), (49,0x7883601aa0c304c82040f2041), (93,0x9604001ee0da06c030c1820b805b82d01600a9050027013206c02680f0060018), (94,0x10007f83f41820b005782b4140040), (96,0x4700b804d02080f003a014), (113,0x2e016108003fc1fa0f907a03c01c00dd06c03541860b805b826410007103081500a004d0248104060020), (123,0x4001e20dc06c030c132060), (125,0x8003fc1c20dc06d83601a00a0), (126,0x8003fc1e20e106e036c1b00a0), (128,0x1f20f006e836018609904001800a8041), (130,0x5201f20f1074830c0d005802b814009e008), (132,0x17e07f02000fe076037017808201f), (138,0xb882000c205e02e01600a0020), (142,0x70834418604e), (143,0x8003601860a003f81800be057), (144,0xd0066832818808c03e81c40da04c), (147,0x7802000e206e03601840bc05c02c0140060020), (149,0x1fe0d806182dc132056), (161,0x2000fd07a03b01780b0056827813809204602280f802c), (163,0x500192099040012408203c01c00c0040019), (165,0xb8838010006102f01700a0020), (180,0x2e00f006182000fe07d03881b40d0030), (181,0x2e00f006182000fe07d03881a00a0030), (183,0x170078030c10007f03e81a00a0030), (185,0x1f20de06c030c16e056), (186,0x16007c83801b00c305b82000fe06102e0140092020), (194,0xf7074030c1700b7058025c110028), (206,0x17107002000fe06102e014009e020), (211,0x3e41e00e006c030c13208003f81f40c205c0280120060020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49024f81b0406aa0b8703e7819e2010f00010412804c4009601d9041c80044104e0a5f029b8208c095e0835000d820bc151a0a87018f81bb40c02008702a88190402ee0223006182aec057e0293041d4021e00220827052f814dc104600010412812bc107206ed0300820bc106a031f0025804c40036058702c2816040af605c500ae80adc010e00c3041d4057614060a0505a580764107200010412820bc10320a8f040782ab410260371016e80b8c05c202e701aa80d640c8202ef017680bcc0cf2065103248193410760203016380cec066e0339011880704136609b705fa82fac12d2096b012a4012e00220827052f80004104a04af041a820bc106606ed00ae816140af6004b0292809ac04da016100ea819d41962019f82468146202bb001104138297c0a6e0823000082094095e0839041981bb40c020131041a8006c105e0a8d05438154402da05df0320820ec1462015d028c8065e138a013d827882082009700110413820cc0dda0a5f000082094095e08350417816140af6004b04cf82714060a05188025c280c140a082f0419816041696057b02c28161c00220827052f814dc104600010412812bc107206ed0300820d4063e0131000d80adc06e2039b016f80b4406aa06410177819e40ca20649041d8047c00960a9502f0834f414e60a6f040e8207c01c3097905734012e107608270416804f4051e038300cb813dc130a0b7d053482082002305370411820d40036082f05028280c151a0a8704e88024c00960551031e81904107200e103648004410520d3b066b8175c0bea0b4b015b8067603e606708008c20d40126004b041782a34150e0551031e820e40d9205370411803840c8209d1000082094026204af000d82abc15560a8b0008826f403b20177043182f8405c601f3015b820ac04ca026b01368182c103a0a6d05068281c19620533020d82a4410420ba10416405de106a0839036482a2c15120223015b80aec04d60161008d820ec181a0175814780a4c058e082104168173c19a1011b8367801e60c9206748008c20d40126004b041782a34150e0551031e820e40d9205370411803840a9e03d7032082744000208250098812bc00360a8b0544820cc14c2001100ae819a40dda0079012f80964023602bb060680a3c052602c70410820b40b9a0cd0808dc20e401c2081905478203c102602d901b8803fc06ba00d384d880246136a0bea803cc20cc106a001b000082094026209d100498012c105e0a8d0543815440c7a0641029b8208c107200e10530812bc0a9e03d70008805740dda0669036781b2407b6080f04098099c05b20371016f80b5405b6035501ae8279406760335007f82654131609b1003c826d4011b09a300ff807ea00f3083305308208c01c208350557828141406080f05568204c102a0811054582a24103601f904d1801e40236082d054a8179c0b2a05a30520801cc0122008d006982074140e0bc702128286c14ce053d00afc0a4c0c4900738412820641026047500394046e00360a89054380a3c027a020f00cb80684152a017700af8045e1412052c807fc046c022e00ff006982084103a0a6705038062a02bb0833041a820e40d92081905478203c102605df008f82894153e0a950652820b4051e013d015d80dc405be02db01aa80d74032e01f9006a8260c04be025905f5404c6151a0a89041881934020303e502af4004610660835041c81b24102a0811041d81b3c0c92048f0605817940bbe082d02d48169c0b2e0a25054f804f414820ca5028280044056e0371016f80b6c06aa035d034481b0c052e00d580cb8067c1312017700af4024e140a0a03040d80eec07960b63043a820ca0097083504e8814dc1046001b000082094105e0a05050182a34150e010104de830ac009605db006a820ec02ba063d02c4815fc0db6054d05a580f6c0262083b04de820d413a204af000d805d4048a023501198091c05c600050135809b4103a0a07006f8024c023600ff04108046614ce018a806fc2074022e0119006f803fc103e082105368062e083604268002c20ec106a09d1000d82a2c1512000480bfc0a4c0a79015d841d826f4106a09d1000d820e40df2051500d3826f4106a09d10412812bc00360a0300ba808fc05c6016f0135809b4103a0a07021382bfc08360821007f830341a4a0856806ac012c020209bd041a827440a6e0823000d820bc140a0a03036881b14107200e1006a820a41a6e0cd702eb817d4103a0b4b00698056e04ee00d7858a8045a01ab053704118012c0d8a0839007080004104a012b032481b44020205db0417830ac137a083504e8812bc00360a8b054380764044e024501b780b8c022e011b006b8035401a6050b040e8281c01c6026b033b815240c820b93020280d5410560a2105178048201c70835054582a1c056e02b9013d809dc04f20cbf04158207c105a0a0d053680a5c052a053104108287400a3041b02354012e105e01010615826f4106a09d1000d8014410ea004b0071804c610520cd70009817d41526082d00ce82b5a01c7004b041782a34150e0051031e8153407b60a030502816241696057f043a80404185609bd041a827440a6e0823000082094095e001b054582a2402ea00e3011a808cc048e02e3000380016188a02b90002820b405260a19000cc28bc0a7900078135805840ce5000584de820d413a2001b040c82a3c101e0813054582a2418020c09062280ae41042082d014980b1c1426053d0106828ac1526010b02038035412e201e5000c8057402b6096b0098805fc12be099b0003826b40009010b81f280f840b75004b850182814105e005102c482d2c10ea063d0080826f4106a09d1029b8208c0002082502578006c107604ff0324808ec05c6067900b08035c056e02b905af809f4103e00e30414834dc19520013040e82874144a0a93041680a5c052a08210284811ac0d86041d034a800ac009500e3850182814105e005102c482d2c106a001b0080821d4137a04ff017182744000208250257818f401c5) (ReplayFast.packedGroup 2 0x81d040f82084048e0a07020d813c41962042f0290817cc0876086902398284c10590023841c8209c104a0131041a8006c0092083b03688008a0093016f017181e8a00470827052f8208c104a04af041c81804026201d9041a8006c10760649027a82df40a3a0a7305378292c103a081f0273825cc01920023013c829e414fa0371017180b3c184e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa9100a94008e106a001b00008209402620011041c8012c03b200870064814dc105e0c2b001140326104e0a5f000082094095e082f04cb82664133e09cf04e58271410c6) (ReplayFast.packedGroup 0 0x576106a0839036482abc15560a8b0543820ac04ca060b0506814cc1532))))
def a22 : List (Nat × Nat) := [(2,0x1700a404602200fe07803801b40d806182e016e09904001a00c204d024810406a014), (3,0x10007c83d01b00c305c01c40d2049), (8,0x3e41e00d806182640a8041), (12,0x3b819e0ca063028411c04e), (17,0x3f01f20f006e836018609904001a00a8049), (36,0xf0070030c10007f03e81a00c205c02b8140092030), (37,0x1f80f9078036018609904001800a8049), (40,0x7702f816e0b005782a411c02e), (57,0x4c81860bb03900e806c033), (60,0x8003fc1f20e806c02e016e078), (67,0x3f01f20f0070836018609904001a00a8049), (70,0x3700c005d02d015009803a00f007002400a), (72,0x3f81f40f60660320108082022010807802400a), (73,0x3e41b00c304081c40a8041), (100,0x3e41c00c304c82000fa07103401840b005702a0140080031), (105,0x1fc0fa07b0330190084041011008402400a), (106,0x14e0a4033819006e03401780ba0500278134092046), (107,0x78030010007103601a00a004101e00e0060020), (111,0x5001d00c306002e016e08804001fc08203801a80c0050020), (112,0x12c05601b009a03c01a80c005a029), (113,0x5c01e00c305f02dc15208003e81a00a0030), (127,0x2800e806183001700b704c82000fe04101e00d4060020), (128,0x7b03601ae0d206302dc132056), (133,0x7f03801be0da05b826412e05e), (139,0x3a01b00d00648318188099), (140,0x3a01700b705782a4110028), (141,0x7f83e41d00e106c02e016e078), (152,0x1f20d806182dc132056), (158,0xc306082fc16e02e), (173,0xf006002000fa071034014009a04101e00e0060020), (174,0x5201f80f006e030c0d005802b8140098008), (175,0x7f03c01de0ea07302b80fe071), (186,0xe1065031818607f03881bc0c202e), (191,0xd0067832818c08e03f81c40de04e), (197,0x7402e016e0b005782a4110028), (203,0x1860c105f82dc0e2031), (206,0x17107e02000fa074036018409a03c), (207,0x10007b83041700b7058029c140040)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x930551036481904056e0371017180b6c10c6099500ae807cc00920355041d81b440c01
def a23 : List (Nat × Nat) := [(36,0xfc07c83c01c00dc06c03541a40c406183041700a004001f40e206803081600ae054028012406a030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1714 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1714 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1714 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1714 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1714 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1714 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1714 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1714 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1714 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1714 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1714 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1714 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1714 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1714 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1714 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1714 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1714 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1714 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1714 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1714 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1714 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1714 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1714 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1714 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1714 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1714 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1714 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1714 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1714 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1714 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1714 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1714 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1714 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1714 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1714 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1714 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1714 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1714 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1714 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1714 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1714 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1714 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1714 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1714 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1714 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1714 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1714 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1714 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1714 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1714 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1714 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1714 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1714 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1714 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1714 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1714 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1714 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1714 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1714 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1714 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1714 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1714 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1714 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1714 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1714 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1714 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1714 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1714 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1714 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1714 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1714 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1714 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1714 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1714 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1714 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1714 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1714 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1714 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1714 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1714 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1714 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1714 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1714 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1714 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1714 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1714 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1714 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1714 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1714 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1714 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1714 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1714 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1714 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1714 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1714 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1714 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1714 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1714 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1714 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1714 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1714 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1714 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1714 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1714 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1714 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1714 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1714 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1714 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1714 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1714 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1714 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1714 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1714 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1714 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1714 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1714 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1714 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1714 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1714 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1714 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1714 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1714 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1714 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1714 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1714 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1714 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1714 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1714 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1714 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1714 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1714 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1714 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1714 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1714 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1714 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1714 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1714 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1714 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1714 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 22, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1714 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8918) : outRef i%2≠0 → outRef i/2<1714 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8918 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8918 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8918 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8918 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8918 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8918 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8918 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8918 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8918 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8918 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8918 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8918 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8918 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8918 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8918 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8918 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8918 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8918 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8918 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8918 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8918 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8918 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8918 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8918 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8918 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8918 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 50, newAt (1664+i.val)<8918 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1714) : newAt i<8918 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
      · by_cases he6_7 : i<448
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
