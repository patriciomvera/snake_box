import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xc4832a0910c3230b81ac06a920547e05fb18045fe47dcb3014b0aa348091cf0c2030224fc87622a81a2229419f47c91e047302eb0bb052a0bd91cb09b050d09cc2d41858233185061347281bb06f81bd151c195013451c06c42520c84190063822c0c7031a062c2290b582ce088017b else 0x3514e082cecb4b34d0af32cd8b352cdcdf22b7d263493923248251fc4758a872a0ca6c32fca6b3304cbc32f8e0526009bf26e4c5f26e0c5d317091f37ad24d4909231486520847ed1e847547d81f787c21efccaf1f00cb11f18cae1b805a917d4448111cc521118c4c312d207475030f) else (if page < 3 then 0x41a079e1e7c7b31e907a21e80f7c183460e3d00f3e3cf4f02177c53e1500fdf3bc0eef3f60eec1050415105841b10604173dfcf763dd4f2e3cb4f240810f0d3c28ede49b926d49ad266494520c47fd1d93574bc62f15265492d245482d1fe2ebcbae499cb9b2e74ba0350cb9c3508ba1 else (if page < 4 then 0x4095026454114b3534d4e34e4ff5448111e3fdd16b4474d1c3378cdf3e84f973e58f9c4520f70331ccd6334ccd5335110a3d3cf4e3d34c0e2ff4bfb440d1023fe8b8f2e54b922e44b902c84ad141910c528fca3941b89aa269c9a52698f6624d908a4224f44421cf434218908242d070 else 0x2f4cbbc2e88b382a9ca9829d894622387ec1f286241560529113832d0b8024a07d01ad3b2cec63b14eb63ad4eb43a890e943b50ec43bd1844368e9c3a610d645c91a44334e5a3938e4f3870e1a42cd0b042c8e10429d0a642951a84205080449912336acda936a0d633588d60409d14c))) else (if page < 7 then (if page < 6 then 0xee83b30ec43a90ea03af0e983ae0e9039f0e6040f0fe03e90f2c3c20edc3ac0e7037a0de43780df43740dc836e0db037b0d5434d0cfc33e0cf43f70cf03e80f283380cdc3b60eac39b0d003524404bdf3b48ecd3afcea73a20e7b398ce233850e0937f4df336e4d6c3518d3633a8c66 else 0x1c7c7181c5c7111c407151c347931e3c77f1dc074f1cc871d17145d716e85b216e458816dc57315c856e38dce2d3ab8d9235f8da113b0b622ae84c3284097b127849d16ac409104840e0fd83f40fe83f3104440d0f943e40fb03e10fac3d80f5c3c90f203ce0f183cd0f143bf0f103b5) else (if page < 8 then 0x25dc97e257c95e258c95c254494822e8ea838ece3838ccd983650d812e28b862dccb6328989fe277c99a262c97c258478e1e287891e587921e3477d1df077b1e0477a1e547911e3076f1db876d1dcc76a1dc87591d3874d1d4874c1d4474a1d107391cdc72b1cd07291c9071c1c6c71a else (if page < 9 then 0x3aace3638f4e2b38e8e2a3aa8e923a38d913628d9b3614d973640d7d35f0d7b360cd9a3658c9c3260c8a326cc9731e4b842df8b7d2e34b892dc0b6f2db8b882e08b612d80b662d7cb652d54af82b18a292834a0a28909fb27dca0027889da27489a1263c99d262498d262099c25e8979 else 0x4489052413d04e4134fbe3ed8fb53ed0f413cfcf353cccf303cacf293c98f223bc4ee23b7cfb83d08f373bd0eeb3b94e6f2514e0438088b02fe8bf92fe0ded381cdf1188c4fb1394d440b7c2de0b74c530b7016e046c0013150c13131047d11b846d069419c06441834a952a44a8529d)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4668cbd26909a34664ba7466d05b133d17a4140f533fed0c646d91b546d109044d11ab44c91a941951984659194413105a41651ac41611a34681057465d195464d00f44c500d45f512f3fa4fe6443d10e3f9d10d3ec8fc43f0d1833f0917145b4c243c7cf1e446cf1c44191054410ed9 else 0xbe0f862e4c3073f44f6e40e00441f4cc874670d1832d50fb3ebc03e01243bb3e9904a3ec0fad10801ae3efcead1ebce21292c7ab37c0ec0107475f3bf104b4534f8733290f64389092430032c3f50fac41150f140d832b3eb8a2f40a0a3422407df00981b3094ce5c3dccf7800e8f36) else (if page < 13 then 0x2ca4b974a6cb964a68a554a64a572b5d29824449af4a5c8bc244c9ae4a592954a512934a480253ab0e9d35c8db236cccec3280ca13040b9829589b0370ccee4a7002700c11443288d152eacd4c1d4c28e1e98f7942ed1464514f9b0b202c621f51133b5475b17680463eac4423ff0bbf else (if page < 14 then 0x18102bc0b042c30b002bf0ae42c40ae02ba084cce630a0bce2a6ca8e352889f1f945e617945e7001c0230cbc46c0020e26389ce283994e643998e5e36e8de336f8de43800dbd37a06f71be0808201ce943a40ecc3af52a84a9cdc44a98d163474ced33bcd1734792a34a7cc124a80ae7 else 0x10b094c06189be1f3c6c63dc4ec309587d6299428428b42ee013c7dd0b88dc22910d19328c0091144e49114ce423794d6d1be4e5139302f0417116836eccc329b8ca61cbc6f23964d9f1bcc00d201880520087fc1fdc00c008801e00685ff0aa892a09e460b182860918206031814602))) else (if page < 17 then (if page < 16 then 0x408503c430d0f22cc4e9f1ef4db741090c443d5100463918f46c519046c86d617b87bb17bc5e82970a5d29807ba29650ac408cdad3fbd0203e350eb43450ae46e91bb439519140911b31f4843f17b091b245891836d4ebe36d842e110d02d438503a436d0c1098cb6d1f5428229007ee else 0x1e68bd21ed0fa03e7ced10b8cfbd09547cd2ee424e3b28f6c3e407c840c47a11e8d0c71b446d71b64bbb2d149ab41e107d46e4f8f3e44a932a5cf9441ed0981b246ce1f9c7e91fad0933e490ab42a8b2e1ef0bd11fa8a942ed90c2426509a426d0e33fb0f8a3e3103940ece6136d1022) else (if page < 18 then 0x3960dbc3d4915839542b442a11522ea4e4b1b283fd3a1426442e841e3ddd11931542924254a5b32a42f31bd42c91e64a7e1b210943c04f000e0502f41dcae143dc6cd202804a4150c4a3124c560bd0a793d407d4104c7ce3aec2770ac81dc36fc4341ea843000f03040b907b21f44d5e else (if page < 19 then 0x1ec04350ea8cc22ea80340ad42830148bbd2f0c7971b8c27239191860a5028c0adc3050a286cc1b7c6d24460a0e313cd710a209ad3ae89f51b790af315ca471bd87f40a24a450a3ccbb3700a48014ccdc44d82814494079095c9a2428cc4d38b0e4d4144d1340450120acd0493ae0e57 else 0x12a909f0a2e2998e4009d877e09ec296394c2973ac827d0ab07491d2c6c540402ab447d0481bb82750a2c6da1b6037309d0e2409f80450a1826f1b1c25c0a1c28009e10a4)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xfc078f413027c4ac8b5d0bad2b24ac86da33a46f13ea0052454d2b24ac839c4ac8c9f3db904e17892b217f42e610592b210887154ac827d4ac80571e885f83b486ef41507901d2c3a500d92b20d803773e2035f409002f1d280820bb12b2414c7a81b1d0150a0c04f289c0001b20287 else 0x4ac92b24ac92b24ac92b231542ef365c2ee28a12b24ac92b24ac8f6a36f52b24ac92b243212b24ac8a424ac8f6d1ec898622b40512678f8f4ac9026106ca760fd12b21c592b226052b2108c2674ac92b24ac92b24ac92b24ac92b201380484ac86e8356005033646e10dd894825852b2) else (if page < 3 then 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac82d54ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac825d4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2 else (if page < 4 then 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2011d2b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac85fc else 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2))) else (if page < 7 then (if page < 6 then 0x4ac902b4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2 else 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2) else (if page < 8 then 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b21ec52b24ac92b24ac92b24ac92b2 else (if page < 9 then 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2 else 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2 else 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2) else (if page < 13 then 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2 else (if page < 14 then 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2 else 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2))) else (if page < 17 then (if page < 16 then 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2 else 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2) else (if page < 18 then 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2 else (if page < 19 then 0x4ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2 else 0x12b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b24ac92b2)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x29c0ce03701780a004f025003b3c0a204f007db026812c017ac0b604d025db02781340978e067023801f1c09e047003cec23f3b08ece817403e01e00ec06402a00d4e817407a01f00f007603200d4e817407a01f00f007602a00d4dc23bfc0ee03f01bcd816c03e01c00dc06402600b7603701a80ce5e11f9784465c0ae03700f806002f015003a5c0ae03700f806002f013003b580ec05e02b9402a00d003801800a404c024ce037017809f7017809c00f9c06e029013de029013801e3e11d8f84663e1118f027807c02000f806802c00e8f02780bc02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8e84463809c02e008003a01a00a00323809c02e00f004001d00d00523809c02e00f004001d00d0033d00e806c01b6c07601d00ddb00e806c0176c03e01d00df601f00e806e321118c026007002000c80580280088c02600b0038010006402c0088c02600b00380100064028008dc03e01900bfc032017003c5012805401a006002a0120026a01d00c805620090028008002200e00600222009002800c00400110070032780bc03e00f9e02f007801e7807c01e0079e01f007802e780bc02200f9e01f008803e7804401e0079e011007802e680b403a00d9a01d00880366807401a00bc8044012007,0xef60e920e630e350e070dd90daa0d7b0d650d4f0ceb0c870c230c0d0bdf0b7b0b4e0b380b220abe0a5a0a2c09c8099a096d093f091208fc08e608d0086c080807a40740072a06c6066205fe05d105a305750547051a050404a0043c03d803ab037f031b02ee028a022601f801ca019c016e0140011200e400b60088005a002c0000) else (0x3f81f40f605bfe07d03d81aef00f804001e40ec06802c00e3c81dc0d2039f20770348166ec0f603c01dc0e406602b00dbf81dc0ce037f207703380dff81e40ee037fe07903b819fe81e40ea035b88586e2141b884bee211fb88476e2111b803c010007103701b00a0030b803c010007103701a00a0030fe06f02780bff81bc0d604fe206f02780bff81c40de04fe206f033813f881bc0d604ffe07103781aed80ec03e01c00da06a03200b3e81b409a02de206d02680b7e81c40da04dda06b02680b7e81b40d604de206d0358137881a40ce029f2071034819ec2141b084dec212fb084a6c211fb08476c2119b08446c00e003081780b80580280082c00e004001840bc05c0280083f817c09e01fbe05b027807ff817c0b604fc205f027807ff81840be04fc205f02d807f0817c0b604fba05b0268076b00d803c01640ac0540240063c81840b2019e205102680470814409a011e206102881368813c09a011e205102781370814409e04da7847e9e111a701b80bc050027812808c00e,0xbe60bb80b8a0b260af80aca0a660a380a0a09dc09ae0980096a0954093e0928091208fc08980834080607d807aa077c074e072006f2068e06600632060405d605a8057a054c051e050804f204dc04c604b0049a0484046e040a03a60378034a031c02ee02c002920264023601d201a401760148011a00ec00be0090007a00640000)) else (if page < 3 then (0x1ce0af054829ef814009f04d025811c01ede050027c134096047007b7817c0a004f826812c01ede05f028013e09a047007b7817c0a004f825811c01ede05f027c134096047007b7c13e097047ed027813809b0490228035b40ba04e026c12408a00d6d82ec13608bdb04f826c1177609f04d822f601700a004c8258128088d805c02801320960440062d813c09804b824810c016d605b026012e092043005b5c16e09f04beb827c12e087b704f825c10fae09f04c825e7c132097043d8028012208e0460220021a00a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c01400910470220021a00b005002441180880086782bc13e08fcf057824411f9e09f048823ebc12208f045cf824411e08bad0488234117940aa04d023811808b0056482a4122089c904c824411392091044821efe17dbf85e6fe171bf8586fe141bf847efe11dbf8446fc0fe04001fc0f4076037017afc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa161be84eefa137be847efa11dbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbd85b7d81ac0b603bfe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfa07b035816ff81f40f603b,0xe490e1a0dc40d6e0d180cc20c6c0c160be70b910b3b0b0c0add0aae0a580a0209ac0956092708f808c9089a086b081507bf0769071306bd06670638060905da05ab057c054d04f704c80499046a0454043e0428041203fc03e603d003ba035602f2028e02780262024c0236022001bc01580142011400e600b8008a005c002e0000) else (if page < 4 then (0x6f836c19e09fe106f833c13ffe0e106f833f841be0d7067f003741b40d406602700b9f80e006e835019809c02e7d03781b80db06502680b5c20d90648267e41c20d9064fc83641ae0c9e106c835c133f20e106c835f841b20d7064fb03781b00d706302580adc00d1067033019009002878034419c0cc06402400a1e20e10688247c41a20c9048f08344192091e1068833c123e20e1068833fb81bc0d0067832818c08eef067823c09fde0df067813fbc19e0cb027f7834419e04fdf068833c09fde0d1067831fac1b60cb045f5833c19608bdb067832c117d00d8068032418c0880246b831c10e047c9063821c08fce0cf064831f5c19e0c9063fd02f81780bb05902a81357c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec16409a01d7d02f81780bb0550268075f40bc05d82c815409a01d5f02e016e0b2053025806de80bc05c02d416409401a7a82d41660a5bb05b82d4167dc0be05802bc15408e0177702f81600af053023805dde0af055829fb01780b005682a814802cec05e02c015a0aa04600b3b01780ad055029011802cec05e02c015a0a404600b3b417a0ad046f502e815c0ab0510228055d60bb05782afac1760ad055dd82b415608beb05782b41575e0ad055822eec15e0ad055f402c01520a60520220051d00b805802a41480880147382dc15e0a7,0xf8f0f600f310f020ed30e7d0e270dd10da20d730d440d150ce60cb70c610c0b0bb50b860b570b280af90aca0a740a450a1609e709b80989095a092b08fc08cd08770848081907ea07bb0765070f06b90663060d05b70561050b04dc04ad0457040103d2037c032602d0027a024b01f501c6019701680139010a00db0085002f0000) else (0xbf01fde80f6ec0776e037b3019d880c6bc05f5602ba5012d080867c03f3601b9700bca8056440231e00f8d006c5802e240130e0078003fc1f40f607703780fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f4001fa0fa07a037017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f01f60f2075036817407aff07d836c177fe0fb07582eff41f60eb05dff83f41f60bbff07e83ec1b70007c83d81e80e806c02e2000f907b03d01d00d803c4001f20f60740360170078ff07b839c16ffe0f907b835ffc1f20f7073fe83e41ea0b58003c41dc0ec07403400e1e20ee07603a01a00b00384001e20ee0740340160070fe07803bc1d40e605701bbf81de0ea073033815c06eff077833c15fde0e706782bfc41de0cf057fe03c01da0ea07203300d9fa0f107682b7f41da0eb056f883b41d60adfd07883b41d7f20e906482a7c41d20c9054fc83c41d20c9f1074839c1930007083781b80d80500182000e106f03701a00a00304001c20de06c0340140060fe070037c1b40d6067017bf81c00df06d035813c05efe06f83681ac0ce04f017bfc1be0cf04fff837c1ae0cf,0xd200d0b0cf60ce10ccc0cb70ca20c8d0c780c630c4e0c390c240c0f0bfa0be50bd00bbb0ba60b910b7c0b250ace0a770a2009c90972091c08ed08be088f0860083107da0783072c06fd06ce069f0670061905c3056c051604c004910462043303dd03ae037f0350032102f202c302940265020e01b70160010a00b4005e002f0000)))) else (if page < 7 then (if page < 6 then (0x1e60ae04800b8021e00ae04801c005c010ba057024007402e0087f02b012007e0160043f015809003e00b0021e60ac04800b0021e00ac04801c0058010e50560240058010e005602400c002c0087982a01200280087002a01200600140043f814609003f0043c01460900380043801460900300042e814609001d0042d814609001b0042b81460900170042b01460900160042a01460900140043f813c09003f0078021f809e04801f003c010f004f02400e001e00872827812001e00870027812006000f0042e813c09001d00780215c09e04800b803c010ac04f024005801e00851827812001e00872826012001800870026012006000c0043f812007e0098043f012007c0098043e01200780098043c01260900380043c01200700098043801260900300042e812609001d0042e812003a0098042d81200360098042b81260900170042b01260900160042a012609001400428c1200130084c024c12001800871c18dc7023404103fe07ffd03efd81efdc0efe6073f1038f781bfb40dbd606be9034f3819f840c3be05fdb02dec8167440a39a04d,0xcad0c710c280bdf0b960b4d0b110ac80a8c0a430a0709be09820946090a08ce08920856081a07de0795074c070306c7067e063505ec05a30567052b04e204a6046a042e03f203b6037a033e030202c6028a024e021201e301a70191017b01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1ca0ac04f00b003dc00ac04f018005801eba056027807402c00f7f02a013c07e014007bf015009e03e00a003de60a804f00a003dc00a804f018005001efe05182780fc01efc05182780f801ef005182780e001ee005182780c001eba051827807401eae051827805c01eac051827805801ef307802600e0018fe07282600fc018f307002600c0018f007002600e006000c72838013006000c7002b01300600160063801460980300063cc13c09800f00639413c09800f00638013c0980300078031f80f004981f00e1e009303981c3f01ca09303e7e038012607c030780380126070030728380126060e50700180027c00ba0498180075e00b404981c0069e60ae017004fc015c09303800bb8015809303000b3cc13c01e009f2827803c013ce04c024c09c018fe07e02400fc07c0087f03cc12007e0087e03cc12007c0087f03c012007e0380043e01e009003c01c0021e60f004801c0021e009003981c0021fc0e504801f8021f80e504801f0021fc0e004801f80c0010fc07002400f80600087983801200600087803801200700300043941c00900300043cc19c09002700439419c0900270043f817409003f00e8021f80ba04801f0074010f305d0240074010f005d02400e003a0087282e812003a0087002e812006001d0043f016c09003e00d8021e60b604800d8021fc0ae04801f805c010,0xfa90f6d0f240edb0e920e490e0d0dc40d880d4c0d100cd40c980c5c0c200be40ba80b6c0b230ae70a9e0a620a2609ea09a109650936090708cb088f0860083107f507b9078a074e071206e306b40678062f05f305b7056e052504e904ad0471043503ec03a30367031e02e202a6026a022101d8019c0153011700ce008500490000)) else (if page < 8 then (0xf007002b00e00600167283801580600167f02e815807e01d00b3f01740ac03e00e8059ca0ba05600e8059c00ba056018007402cf305702b005c02ce005702b00c002e0167982b015002c0147f03f014607e03e7f03c014607e0387e03c014607c0387c03c01460780387f038014607e0307e038014607c0307803801460700307f02e814607e01d7e02e814607c01d7802e814607001d7002e814606001d7f02b814607e0177002b81460600175d02b814603a0177e02b014607c0167802b01460700167002b01460600165d02b014603a0167f03f013c07e03e007bf81f009e03f01e003df80f804f01f00f001efe07982780fc01efc07982780f801ef807982780f001efe07802780fc07000f7e03c013c07c038007be01e009e03c01c003de60f004f01c003de009e03981c003dfc0e504f01f803df80e504f01f003df00e504f01e003dfc0e004f01f80c001efc07002780f806000f7c038013c078030007bcc1c009e030007bc01c009e038018003dca0e004f018003dca0ce04f013803dfc0ba04f01f807401efc05d02780f803a00f7982e813c03a00f7802e813c07001d007b9417409e01d007b8017409e03000e803dfc0b604f01f806c01efe05a02780fc03400f7802d013c07001a007bc015c09e03800b803dca0ae04f00b803dc00ae04f018005c01eba057027807402e00f7f02b013c07e016007bf015809e03e00b003de00ac04f01c005801e,0x106c10230fe70f9e0f550f190ed00e940e4b0e0f0dd30d970d5b0d1f0ce30ca70c6b0c2f0bf30bb70b7b0b3f0b030ac70a8b0a4f0a1309d7098e094508fc08c00884084807ff07b6076d073106f506b9067d064105f805af0566052a04e104a50469042003d7039b0352031602cd0284023b01f201a9016d012400db009200490000) else (if page < 9 then (0x7f03f01e607e03e7f03f01e007e03e01c3f81e60f003f01c3f81e007e03981c3f01e60f003e01c3f01e007c03981c3f81f80e503f01f3f81f00e503f01e3f01f00e503e01e3f81f80e003f01f00c1f80f807001f00f0060fe07983800fc060fe07001f80e6060fc07983800f8060f807983800f0060fe07803800fc0700307e03c01c007c0380183e01e00e003c01c00c1e60f007001c00c1fc0e507001f80c1f80e507001f00c1fc0f306701f809df80f306701f009de60f006701c009dfc0e506701f809df80e506701f009dca0e0067018009dfc0fc05d01f80f803afe07c02e80fc07801d7e03e017407c03c00ebf81e60ba03f00ebf01e60ba03e00ebf01e00ba03e01c0075f00f005d01e00e003af005d01cc0e003afc07282e80f803af807282e80f003afe07002e80fc06001d7e038017407c03000ebcc1c00ba03000ebc01c00ba0380180075ca0e005d0180075ca0ce05d0138075f80e005b01f00c0036fc07982d00f8034fe07982b80fc02efe07802b80fc0700177802b80e60700177e039415c07c0177f038015c07e03000bbc01c00ae038018005dca0e0057018005de60ba05700e805dc00ba057018007402ef005b02b80e00360177f03cc15807e0167f02b00fc0730167e03cc15807c0167f03c015807e03800b3cc1e00ac03800b3c015807303800b3f01ca0ac03e00b3f81c00ac03f0180059f80e005601f00c002c,0x102b0fef0fa60f6a0f2e0ef20eb60e7a0e3e0e020db90d700d340cf80cbc0c800c370bee0ba50b690b2d0af10ab50a790a3d0a0109c50989094008f708ae0872083607ed07a40768072c06f006a7065e062205d9059d0561051804dc04a00457041b03df0396034d031102d5028c0243020701cb018f0146010a00ce009200490000) else (0x1ca0c9b3051d5828e9c1474a0a3b3049cd824e5c1272a093cb04d822eac13608bcb047822eac11e08b9b047822f2c11a08bab046822e6c11a08b8f046822e9c12e087a7044821e5c112087a3049d1822e4c1174608793043c5821fd81cfd81ac057ec0da06bde06d035f7033809fb819c08fbc0ce047d2067023f7034819f981af9819fd816c037cc0276c027cc0b7b409a00dba04d006d102680376814409b3409600da303180cc056024011c00d3400b9409b5409b340939804f6013b804ea0138e027003c700b801e3803c00f1c012007e2c703e046efd6069dcbc64b,0x6ed06d806c306ae06990684066f065a06450630060e05ec05ca05a8058605640542052004fe04dc04ba04980483046e04590444042f041a040603e503c403a3038203610340031f02fe02ea02d602b502a1028d027902580237021601f501d4017d016901550141012d011a010800f600e400c300a2008100600048003000180000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x1b101cbc7033813efc03941780b004580b3941780b0056822c059a70ce60e5be03f010007d03d01c40b604d01e74038b83a81cd5f81473603b00f8070037009ff03f01f60f2075036bb01780b0056828fb01600ad0550290119f40be05d82c815409af3059fd83cfdc1e7ea0f3fb07582afec1d60cbfb07783afb41d60cbfb07683af9414bea0e5ed072f48397c81d40e6072028bcc147d60a3f3075f3828fcc1cfd60e7e5051f98397ac1cbce0e5fb06d826fec1b60cbdd06d826fec1ba0dbdd06d832fdc1ae097d7063825fdc1ae0c7df06b831f641ae097d906b831fc81b40d606a024bcc127b6093f306deb824fcc1afb60d7ea06d033019608a025748324113b20c9044f48344193920c7044f4832418fb20c9063e8832418fcc0d6067032018e086,0x921090908e6089a0851082c07bb07890771072706de06a20659061005fb05e605d105bc059a057805560534051204fd04e804d304be0482046d04580443042e0419040403ef03da03c503b0038e036c034a0328030602e402c202a0027e025c023a01fe01e901d401bf01aa019501800137011500f300d100af008d006b00490000) else (0x23c09e02f00f807602000f807401da20cf047f982f81780bb04d00ebc015c08003881b80d805001f00c005e02a0076f02f814009f04d025b7817c0a004f825811d0007883841b80d7050554027804401e004fe07002000fe07a03701840bc05c02c00f8041e0093038013b9f03a81cdbb8d8a05a02b6f02f813e000ff07d03b81bc0bef2070837c1a80cf04955409702b80dc03e01800bc05a0290070012aa013c05e00f0025a0240068010f206f835019e09f0497903c41de0e4067828bfc1e40df06a033c125fe0fb07b83c81c80d406582881259c093048004338126007e5067024ff019c09303e6782f814009300f57024c0fe071037ec4057024c05d3c09300f7f037819ff812607e8003841a00cf06482c014009104600434419e0a004f824c09e01ee706782f81600af043ff83c81de0e4067828b8e0d7067ef833c11f0007f83cc19e0be027c001fe0eb06f036c19e0befe07d83a81ae0baf007683a81c80cc0564001e20ee0740340161bc09e00ff605f02e016e0b204b7902e81680b3051024bc81de0e406782bc1450007e83e81e80ec05e4001c20de06c03401417c09e00ff207503981b40d6051024bac19e0be05802bc11c08b0176f835c13f7c0b0057828c11c02e9b01d807c03801b80c804d6004001840bc05c0280082aa002800c00488024009e03001000440180088801400600200088038019e00e503872833c124091047f2833c13e092047cb815c072037019007c03b01b80c005e0220090038009ca0b005782b412208b,0x1176110510e3109a10030fba0f710f270ee80e510e220dfd0dcb0daa0d600d170c8a0c4b0c1c0bd30b8a0b410ad10aa20a800a5e0a2f09f309b7098509630942092008a2084c080307ba07970775072b06d40698064f060505e4059b0552050904bf0475045403fe039b0379033002d90282025001ec01950173013700fb00490000)) else (if page < 13 then (0x325188416c036c460ba01d64a311e4a31082e8075920c43888bf20ae0176222fde2005700bb1117e4168034c405f9bf45d105400a2e982b00597e8ba77e81580a801600a2fc02a00517e8ba20ac0165f82e8dd22d5dd02d4da82c0da62bfd7e045021801400600276907f03f00fc07ced60f803c71607203800c8060e046ed07001837783800c1ac41ac0d402b0153581a6c19c04ed3a0ce02765f06401232402e80757ec15c02ebf00ac01671637683900c9b10d360d402a672324d54043001800955011400a00271819dc60276c507f03c80fc06402d015af80fc03e81cc0d805c01e4001f80f207083681a80cc063828013809202e64a05d027807401efc04001f40f4050026812807802d00e8033c81ac0d406782f81760a004f823803d9e0af051024811f0007883b81d00e406a033c161e20e406a034419fc80e106a034419fc80d4068833c123980ac04e023411400ccc04e024011a08a0067202d01500a50510093901a80cc0645102481140868003c81c20dc0678280124070030013c03d700a004c824c110018aa804f00f803c009e40b605a02cc144092b802000fe071034013c060011eb06d82f81780bb055026afc08003f81cc09e03e,0xde60db40d8f0d770d450d2d0cfb0ce30cbe0c8c0c740c420c1d0c050bc60ba10b6f0b570b3f0b270b0f0af70aab0a6c0a470a0809d609b109720940091b08f608d108ac088708550823080b07d907a70791077b072206cb063305f4056a04ed04b1044d041103d503990350030702be028f026001d5018c014d010400a0004a0000) else (if page < 14 then (0x47c1b407a02f01700b604a00d4b419806c02e014009a04a0065c419806c02e014009a04a0065f419806c02e014009a04a00658419806c02e014009a04a00653c19806c02e014009a04a00647419806c02e014009a04a0065fc19806c02e014009a04a00644419806c02e014009a04a00647c19806c02e014009a04a00653c11404a015006801c00c005c4820583400a10287c20ca0257c03a305f00fba21bb82e01640380196ec34d05800c22483781b805e02e698323053009b220500082d51604130018b5057f04c0062d302600316a81240900450218024010005001800960012408a04300480140060025802aa824812001200857e2aa824802560012008a043004001400600276a39f83c81e007203874107903c00e4070ed00f207801c80e1da8e820f203976839f83c80e5d0c1e4072e860f003870307503981c806a0330193a11c5c1d40e6035019ba11c0c1d40e40350193a003a81cc06a03374038b83a80d5d08e060e607201980c9d00e2e0e60335d22d3828813c02200f5a9051027804401eba45a9051008ae8169c144022ed20fe07c01f80f1da41f80f803e01e3b583f80fddac1f807ced4743ed0741e8070307201939f1c5f6283681ac05a02b6ee36283580adac41b40d402d0153771ac41a8054ddc0da06b01680adbb01ac056dd86c5d3865fd340c802469a339e2105d02d8074036,0xfbf0f5b0ef70e930e2f0dcb0d670d030c9f0c3b0bd70b730b410b0f0ade0a930a620a2309f209ce099c096a094508c5085f081307e1077b072f06f006b1067f064d0628060305aa055e051204d304a10455042303d703980366033402f502b60291026c0254023c020a01f201b301810142011000d100ac0094007c0057003f0000) else (0x96047022006c02e013c09a04a016808804001d008e222e883f01e40ee07603ac1b40cf065028812408b01700b220050023808002200c003f4108083c80e406d02680b7c00e206c03081780b805002780bc0411e04f01780b604f017808003e01dcf051024812208fff07d03c41bc0cf05f01fae016c09e03c017808003e01d0070032c008003081700b60500278083b585f81fa0fb05d82000dc05b02780be3805c02d80ec04001d0067702f815e0ad047022c05d74023c09e02f008804001a00b003ae8071c144092043019c024004b001c40c205e02e0140041700a0030016807403401100774238183a81cc0e4032620077033c17c0b0055028812402edd805a02b5f028813fc81c80d406382880e4066032015009004701100480140060025d22aa828813c02200f004a000f107703b01c80d406782c00e1888aaa0e0057018005c0220094001fa0f207883901a80cf05802880e1d00e2e06a0336ed07903901a80d106781c80e00640305d004f008803d0007703941600708003941a00b00384780bc03e010007c02c00ee80717051eee36283681add08e060e403501980c9d00e2e071037813fa01c5c0de04f017ef028813fb81bc0be05802bc14009f04700b803d69c1e40e006f835019e092030015004401e8003b81ca0d00384001fa0f207203841bc0d00660280124060ba45a707002780c002200f7203501980c8022009002800c004bd81c80d4066032008aee07203501980c8022b681c80d4066032008a8e07203501980c80228a81c80d4066032008b901680ac05401100480140060025ec04401200500180096d01100480140060025640440120050018009d40da03d01b80d806b02f01700b604a015006ba819807a03701b00d605c028013409402a00647c1d407a03701b00d604a0156d03300f406c02f01700b6050026812803400cbf83680f405e02e016c09401abe83680f405e02e016c09401ab883680f405e02e016c09401ab083680f405e02e016c09401a8e83680f405e02e016c09401a9783680f405e02e016c09401a8883680f405e02e016c09401a,0x17e817431682162b15d2155514e414a8145213d6137212f2129b124511d2116c111510b310670ff40fcf0fae0ee30e8a0e190db30d350d030c830c510c140bd70b800b5b0b290add0a9e0a5f0a3e09c1093408f7086c081307a4075a071006c6067c063205c30579052f04e5044e03b7035302bc025801f40190012c00c800640000)))) else (if page < 17 then (if page < 16 then (0xbf057827efc1437e0b1bf05eff01f80de040fe079fe03f00fc081fc0c301050c041630105ec0417f010788386020f9070c041f20f18083f41c30107e83c7d01a8077901b8067f01b807fc80e403308074033f80dc05ff80ec05ffc07e02ffc05e01fe2031017df82ec15f7e0bb04ff083781b00d0058818384142099e1050827f841420918003fc1fa0e505dff82fc16ffe0bf057c041fe0f98083fc1fbfe0bf05dc041fe0e1ff05f827e020ff078d0010003e01e00e0060020c405a011e4052019f2039014e202f014f101880a6040f20618103f81f6040fa0618403a011e2031008c0017c0bc05c02c01410105cdc8286f4173720b1aa808603581700a004d025011c05e0200088032f407e03e01ec0e406a01d5800fa06102e016c0a004f0106c02e016c0a004d02500ec04001d0067702ec15e0ad04700bb25169c1e40e4067828812408601d00b8058022,0xa680a460a310a1c0a0709e609c409a30981096b0955093f0929090608e308c0089d087a085a083a081a07f907d907b90799077807580737071506f306aa068806660644060705e505c305a0057d055b0538051604f3049c047c045c043b041b03fa03d803b6039403740353030902f302de02c902b4021a01c3015f00e3009a0000) else (0x7903841ba0d906a033c17c0a004f824811c01ec900ba05b00ff7819e0af050027c13401e8003841bc0dc0678246000e106f036019e091ed60fe07c02063c09e03f813c03e01a008803ac41273c09c04081780b802000f807403400e0065000fe07101f00f00700290105f81fc07f03b01b80bc03dcc036017009e04d02500b40400110070033fc1f40f607703780fddc0be057829812208eee06782f815e0aa048df80fe07603701840bc01fff07203841b80d406782838419e09f04d025811c01ee106782f813e096047007ae416e0b5f405a01df407601dfa03d00ec080f7d01cf602e415a0aa05200b2c415a0a9b905b82a6020fd07cd882a4123620ad048fa03181018f882c4123e20b1054f882c415b0807c03b8404201dc4043e808604043620af056d882bc1237e0b7057f882c415ff80ec06ff80ec03f0203ffc043f80c7f01ede82c6f416a0adbd05d82b7f417a0adfd05e82ee8413e099a104c82468413e091b1050de8286040fe071810388186fc16e09f,0xbb30b1c0aea0a940a4a0a0009ce096a095508cb086708100786073d06f406ab065405fe05a805520530051004f004cf04ba04a7045e043c041a03f703d503b303a0038b036903470325030502e402d102be02a90287026502430221020101e101cc01b901a60193017e015c013a011800f600d400b20090007b0066004400220000)) else (if page < 18 then (0x4001fe0e5070833c0e1c0c1e00e403901c00cc064bc05802b41540a40464001fe0fd07703901c20de06d8342000ff07903c41d40e707203581a80cf06601c3f81f807f03e81e80dc06c02e013c09a04a01f00f00190007e83e81e80f1056c001fe0fa07b03c41c20cfbe03f01ca073030817007900072833c160070fe073030813c09a02f0100077f81c80d4067832415a0a205002480fc0730084001fe0eb070836c1ac0d406781da2004f02680bc0400110064001f20f107703901a80cf06482c3401920ad051028012409104700433c14409f049023f8e0cf064f5035819c06702d015809bdacbf057f08003c41a80cf06482c014009c0488238114061027813405e01d0064001e20eb06a033c1600adbf00d006482c012208e04580c405fb141e40e4068033c1940c605102380c806102f81680ac04f9e03381780a004f02500c005e02000f806801d7401e40db06a033c17c0a0047022c04401ed006603241580a205002701240910470228019e40d406782f814009f04d024811c01eb803c00f2071037019c0a0030b001c40c2050027813404001f00ec001e20ee075835019e0b0056e802f412208b0446802c01400910458223a81cc0e406b02400b405602680880210007203841ae0d40678324141e40f107583901a80cf06482c015a0a9c9410007f83901ae0cf05f02880fc03a01b4001fe0eb06d833c17dbbcba457f072036c1a80cf064828814002201080774e169c1ca022afc0900080013681ac0d4051ec406a013809bae0d402d013809baa056026c7813c05e017808003e01a00774238185c01e00e404001c40d8064028013c061e20cf050024411c08cb001c40c205c02d814009e020c7058028012208c0438043c00e206c03081700b605002780bc041fa0fa07a03b01b807cd806102e016c0a004f026808003a01a0067802000e206e03601700a004d02500c00195541e40e406a033c17c0a2050827811c06002a00b804401e0090044013bb42000fc07903501a00cf05802040fe0720380192000fe079028009e0300168074023bc0d706782ec1440a004f826812401e8003f81e40a0030013c06002d00e8046aa04b823c06e02f00c005e02000f80380092e03f81b806002f013003a3c07f027807c0340110076f02ec14009f04d025803dfc08003f81e80dc05e01f00f00700300105f81fc07f03d01d80dc05e,0x1afb1ab11a581a0f199e19061855180b17b4175d172016be162715b6155f14ee147e1442141f13c912c7127011fd113c10a510180f810f040ea00e2f0dcb0d8f0d460cc90c650be80b5b0b110a6a0a380a0609d709a50969094708e308490800079c074606c9068005f7056d048503de036d02f0027201e5018e013700e100570000) else (if page < 19 then (0x3fc19e0a0049807a000fe07903500fe072032013c05a01d008ff03cc1a00cf064828814009203f00b0021c5c1fc0ea07301c40de04fbe03f00fa07a03881b00b803caa8110028013c0600200088030009c0c1fc0ea07303900e206e03601780b805b028013409400cfe05e02e016c09403b01000740196981e20d006783241440920108074009c0c2fc0fe07503981c808003c81900b604f01f5f81fc08003f81e40ce05e01f4001c20d6068033c1920a204f826812408600f76b0be03f00fe06c02e016c03b3806b02e014009a04a016808003a01a0064001e20ec068033c15e070fd07983b01b9dac1f806b030816c0a004d0250074019ac0b8050026812805e02d00e8032000e206e03601a00b80500268128019fc07f03d01c40dc05e017809801d3805a02b013404401d0065800fe061027813404001dfe03f81cc0e2061027813403bfc0e005701cc0e204f02680b803b0007203841b80d706a033c1930007e03c81e20e406a033c1980be057828811c0700176d032c15604f026eed08083fc1e40e403e01c80c8060e8071731003c81c80d406782f816009204001c40b804f02680b804401d0065f807602f01760b005782900590007f03f41ca0dc06b81f37684001c80d706a033c1920af05181900c002ee0610007f83901ae0d406782bc0e405c027813403b00078839419e0afe801c707203580ac04d8003b81d60e106f036c1a00cf06482bc1440920175d007903c41c20cf05f028812402200f55507003581a807303001580a8022c4010007f03c81c80d406782f814409203f81c409a02e0110074019dc0e706782f815e0ad051024805d8801d60cf05f02c012407f038813c09a02e00e8033a11c0c38e0e4064819009fc0c1e40e405181931003ac19e0be056824805d8882000fe07e83c81e20e406a033c14404f017008803a004bf05c01fc0f004001fc0e206e036019c0bc0508003f41e60f00720370199c009c04001840b805002780ec03e01d00671c1ce0c9aa81c7064813c0093c05e02e00ec04001f00e80380197e02000f107283841ae0d4066027011602c8003f41e80ec06d82b6bf04001ca0510278136000eb07403401260730384001e20eb0740340160070fd07882b4147b141cc0e406b01c80cc06402d015a020e106f03681b00d40680330139f80dd06d035019809c8003881b80d605c027813406000c8003fc1d40e406f035c19e0be0514001fe0fd07603ac1bc0dc06781f2000fc07883a81ce0e406a033c198070,0x1c5e1c221b971b0d1ab41a5019dd191c18ad182d1793172f1697163115a71550152114a1143213b5134512ef1298123511c5116110af107310000f0b0ea50e4e0db40d0d0cd00c840bdf0b5f0aec0a1109a108fa08a108620809074806b0065905cf05ac056d04fd0470042603da0383032c02fd028a021901d0016000ef007e0000) else (0x2fc10007f03c81d80e406f035019e0c906302e814409f04e024810007a03801a80bc05b02a013c09a03a016007a000e406b835014409c03e01c00c205b0280134074022010007803a00cee05f02ec1600af047022c05d7e07f02000fe07a02f013c05f0007883b81d80e406b83501920be051027c0e11c08003f41d80dc04e01f00c205e02e016c0a004a010007403400c8003c81e20ee07603901bc0da06a033c1920c605d028813e09c04901c003d0007f03c81c80d4067828813c09c04901c00c205b028013c09a03a011008003c01d0064402000f107703b01c80d406782780e004f02680b004001e0064001e20ee076039c1c80d406783240e11008003f01dc0ec072035019e09e03e01c009e04d01000780190007e83e81d80dc05d81f2000ff072035c1a809c02d813404402000f0074019d80e0066028c13807c03000b00190007203681ae0d406482f814609e04e018007401e8003901ae0d406482e814606001d007a000ff072035c1a80a204e01c40c005b02680e803c01d8003fc1c80e106d035c1a80cc0510273b01980ba05182700f803a01600338e0d7064c001fe0e406b833c1760a2b4e0ba04f00e804401e9c03d01840bc05c02d814009402000e80680190006b02700ac04d0110074019ca09301e8077f810007f03701780b805b02500f807601de846ed07f8390192093032018009e01e00864807f83ac16409c04d01b00b6050026812804001d00d0033a084001d60e8068024c0e4070e8464a07f03901ac0d405d027011408603f81b80d405b028013c09a022010007c03a00cafc08a043013c03e00f0027f02700fe07103701b00bc05b028013409402000e8032700e206c02f01700a004f026812804001f00e80680191d07802f012607002f01700b604f02500e804001f00edc022008003f81dc0e4071035014009e04d01100800240110065f82380fe04e01fc0ec06e02f01700b602000e8033d01840b805b028013c09402000f80740193807d03081700b6050027808003a01a0064001fe0fd07603ac1b80ad,0x176a1602151c14b9145513bd12e411f110d7100b0f8d0ec10e6a0dc50d550cb00c320b800b020a920a6f0a1809cc093508d108a20818078b06ca0664054804ef043e038d02db020f016a00e100570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1255 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4777 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x4000000000000000000000000000000140041010401082400400000490040001040104004810a0000400100040000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4778 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4778 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4778 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4778 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4778 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4778 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4778 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4778 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4778 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4778 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4778 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4778 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4778 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4778 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4778 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4778 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4778 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4778 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4778 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 39, refAt (1216+i.val)<4778 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1255) : refAt i<4778 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4778, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1255) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4778, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1255
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59701b3c01dc06cf051501b3c025c06cf028701b3c12b406cf049d01b3c0a0406cf06ef01b3c1c3c06cf071301b3c09a406cf027101b3c223c06cf017301b3c06d406cf080901b3c202c06cf015d01b3c0c6406cf060701b3c25f406cf08e501b3c069c06cf0945020d40bf6134e02fd831880bf60f8208bc8112c165c044b09a70112c18c4044b01b90112c145c044b05150112c1764044b09c10112c1f1c13890219803280866136a02198140808660c22021984d3808660c5e0219803b808660c620219828a80866012e0219814380866095a0219824d80866093a021983a3808660cbe02198336808660cee0219831b808660d060219831c808660d120219810c80896053e0225848480896129e022581d680896074a022583268089606da0225834c80896052602258361808960df20966810cc0a0404330287010cc019404330515010cc127404330611010cc269c04330631010cc12b40433049b010cc1d1c0433065f010cc19b404330677010cc18dc04330683010cc18e404330689010cc1d24043302fd010cc26d40433062f010cc01dc043306bf010cc145c04330097010cc089404330293010cc1bbc0433021901b3c0ef406cf03a501b3c07e406cf01e701b3c22f406cf087701b3c1f1406cf07fd01b3c0b5406cf097d01b3c239406cf038101b3c0e3406cf05a301b3c188406cf018700d14086605020219830880866134e02198318808660a2a0219810c80d9e03f2036780f380d9e129e036783e280d9e0e9a0908810cc12740433064d010cc0eac0433074d010cc086406cf021f01b3c209c06cf06b701b3c0df406cf095d01c4408960502022581438089600ca0225828a80896093a0225830880896134e0225831880896095a0225824d808960e8e0225832f808960cda0225833b808960c6e02258341808960c7202258344808960e920225817e808960c76022584da808960372022583178089600ee0225804b80896095e0225824f8089606ce02258041808960dde022581b6808960d8e022581de80896074a022581dd808960d32022580508089603f2022580f380896117a0225843b80896102202258242808960f8a022583fe8089605aa022583478089612fa02258241808960702022583438089609020225833d808960ce602258333808960ea6022582f880896071e0225813480896006202258319808960996022580c680896035e022580cd80896048a022582718089609ba022582a5808960d66022580ea80896044a03ed826180fb6071a03ed83c580202071f03bd01c7c0494071f003d01c7c0a1c071f003701c7c1c04071f081b01c7c2144071f07dd01c7c0a74071f04c501c7c0e3c07db05a101f6c1d2c07db023301f6c25ac0771036d84d380db60c62036d831780db60a2a036d82ec80db60ea2036d840480db6107a036d841c80db6117a036d816880db606fa036d84be80eb206cf028101b3c184406cf09a701b3c18c406cf062f01b3c145c06cf051501b3c127406cf036701b6c0ef406db03a501b6c07e406db01e701b6c22f406db087701b6c1f1406db07fd01b6c0b5406db097d01b6c239406db038101b6c0e3406db05a301b6c188406db018700d140d9e05020367830880d9e134e0367831880d9e0c5e0367828a80d9e0bb2036783a880d9e137a0367813a80d9e10120367841e80d9e111a0367845e80b4205fb0611017ec269c05fb0631017ec145405fb0399017ec0e5405fb01f9017ec079c05fb094f017ec1f1405fb074d048440196136a00658140801960c22006584d3801960c5e0065803b801960c620065828a80196012e0065814380196095a006581458019603ee0065803280bf60a8e02fd827d80bf609fa02fd817e80d9e06ce036d83e380db606da03ed81f68104e052603de81f6c0a1c07db029f01f6c260c07db056d01f6c09a40acd03df827e80f7e09f603df82a380f7e013203df803b80f7e012e03df814380f7e07a603df81f680f7e0ada03df84aa80f7e036603df82b380f7e015e03df813e80f7e04d2003681e9c204407a709b701e9c06d407a7029d01e9c09a41341036d827e80db609f6036d803b80db6012e036d814080db61132036d837b80db604d2036d84aa80db60f0e036d80da80db6102203ec81b3c126c06cf049d01b3c24ac06cf048501b3c1a3c06cf048301b3c1a1c06cf048101b3c134c06cf057101b3c0a0406cf061101b3c0f7c06cf064101b3c0f6c06cf067901b3c255406cf063701b3c187406cf066d01b3c02ac06cf06f701b3c1a0c06cf029301b3c18e406cf096301b3c1a2406cf03d301b3c18ec06cf08e501b3c1cfc06cf02e301b3c1b0c06cf014301b3c202c06cf083d046c40bf6013202fd803b80bf6012e02fd814080bf606e202fd81b480bf606da02fd84aa80bf60fe202fd830e80bf6025a02fd837b80bf6052602fd84b180bf606ce02fd84e380bf6053a02fd807f80bf6136e036e8032c0a0400cb06110032c269c00cb062f0032c026400cb09b50032c18c400cb01b90032c01dc00cb05170032c145400cb00970032c12bc00cb04ad0032c26fc00cb05970032c237c00cb09cb0032c1e6c00cb07870032c260c00cb00ab0032c04b400cb00af0032c1bdc00cb02690032c00c400cb04b30032c0a4c00cb00c10032c032400cb09cd0032c1f1c00cb088f0032c05cc00cb08090032c202c00cb080f0032c057400cb015b0032c0bf400cb02950032c176400cb05a30032c108c00cb09c70032c261c00cb01210032c01940825042381958108e11ca0422817ec145c05fb060f017ec1f1c05fb0281017ec184405fb09a7017ec18c405fb08df017ec18bc05fb0515017ec126c05fb049d017ec127c05fb09c5017ec1b1c05fb0699017ec121405fb068f017ec120c05fb0687017ec120405fb09cf017ec271c05fb0781017ec272405fb0657017ec1b5405fb02fd04e8c1b3413a3058f04e8c17c413a30001000d4273e081609cf81958273e031a09cf84728273e0346042284e6c0a04139b061104e6c126c1399) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x650000c0a04000306110000c0864000302fd0000c193c000309b50000c269c0003062f0000c01dc000306310000c145c000305150000c025c000302870000c12bc000304ad0000c126c0003049f0000c0894000306c70000c1a640003064d0000c10bc000304610000c1a24000307c70000c0284000306390000c1a0c000306370000c19dc0003066d0000c197c000306a70000c195c000306cd0000c0e3c0003080b0000c203c000303190000c0d74000305f10000c030c000308070000c25f40003029f0000c1e74000300ff0000c0ffc000303ed0000c09a4000300310000c18cc0003058f0000c063400030001000dc06bc0037001b01b3c15b406cf012501b3c271c125100c383188030e085e00c381c78030e101600c3818c8030e101200c383178030e08c200c380508030e0f8e00c382568030e0a2a00c383638030e050e00c3804b8030e050200c380fb8030e0a2e00c3846f8030e0b2e00c3803b8030e093e00c3822f8030e136e00c384088030e053a00c381228030e049a00c383598030e06ce00c380618104e07fe041381f68104e04d2041380188104e02e6041383198104e02ba041380c68104e036a041380ce8104e034e060681f6c0a1c07db070501f6c1c0407db003701f6c210412e9038f83e380e3e0a2e038f846f80e3e0b2e038f844780e3e0bea038f80b380e3e02b6060e81b3c18bc06cf046101b3c035c06cf00a101b3c10bc06cf07c701b3c18c406cf051701b3c237c06cf) (ReplayFast.packedGroup 0 0xc12740003))))
def a0 : List (Nat × Nat) := [(0,0x10007603901ae0d405102700e005b0280134074022010007803a00c), (50,0x8003901ae0d404e01c00c205b0280134074022010007803a00c), (268,0x100072035c1a80a204f02700e005b0280134074022010007803a00c), (274,0x10007883b01c80da06b83501920a204f82700e001e), (382,0x4001c80e106b835019209f), (438,0x8003f81e20ec072035c1a80c905102780e4070032018003c01d), (455,0x35c19e0bb051028013e01e), (489,0x8003f41d80dc05f02ec1640aa04e01f00c205e02e016c0a004a01d008003a00c), (495,0x4001fc0f2076037017c0bb05182700f806102d814009e04d01d008003a00c), (502,0x155013807a02f01700b6050027812804001d00d0044018004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf58347803d604f200f5812e803d6090600f5807a803e60e5200f98343803e601f2036d807b80db60016036d824080db6004e036d804080db60daa036d824780db61112078081b3c126c06cf049d01b3c127c06cf028101b3c22c406cf02cb01b3c195c06cf06ad01b3c199c06cf067301b3c19ec06cf048101b3c1a1c06cf048301b3c1a3c06cf048501b3c1adc06cf018f01b3c091406cf019b01b3c06bc06cf04df030a40ba60ffa02e9824d80ba6093e02e983cb80ba611ca02e984ba80ba60b1602e982c680ba604c20894816bc034c05af0805016bc126c05af049d016bc127c05af0627016bc268c05af02cf016bc120405af0657016bc1e5c05af0687016bc1b3405af0483016bc25d405af05f1016bc1a3c05af0083016bc037c05af0081016bc121405af0605016bc12ec0e75023b824e808ee0502023b80fb808ee072a023b8326808ee0756023b835b808ee048a09b6810bc1274042f049b010bc1d1c042f065f010bc19b4042f0677010bc18dc042f0683010bc18e4042f0689010bc18ec042f0281010bc1844042f09a7010bc18c4042f062f010bc1454042f049f010bc1a84042f039f010bc0eb4042f06c3010bc07e4042f01e7010bc22f4042f061b010bc253c042f0877010bc1a64042f07c5010bc201c042f07fd010bc2424042f02d9010bc1214042f0797010bc1a3c042f0483010bc1a1c042f0481010bc19ec042f0673010bc199c042f0753010bc25d4042f06ef010bc02fc042f00c7010bc1acc042f0385010bc063c042f0245010bc066c042f01af010bc137c0c2901ed824e807b6093601ed83a3807b60cbe01ed8336807b60cee01ed831b807b60d0601ed831c807b60d1201ed831d807b6000201ed814b807b6136a01ed8140807b60c2201ed84d3807b60c5e01ed803b807b60c6201ed828b807b60a2a01ed804b807b6050e01ed8257807b6095a01ed824f807b6051601ed804c807b6100601ed8450807b603ee01ed8055807b6025a01ed8057807b601d201ed837b807b6052601ed805f807b6018e01ed8062807b605d201ed8069807b6130e01ed814d807b6131201ed81b3807b6030201ed834f807b6070601ed816b807b60d8601ed830c807b60ee601ed83a5807b611c201ed825c807b601da01ed83c8807b601b601ed81e2807b60f4201ed80f68085e04760217810b80dda0303028700c0c025c0303028100c0c0a2c030301f700c0c02640303065f00c0c19b40303007700c0c12b4030306bf00c0c126c0303049d00c0c270c030309b700c0c12cc0303024500c0c271c0303012100c0c152c030306b700c0c09fc030307f700c0c12140303068f00c0c120c0303068700c0c12040303067b00c0c19fc0303067300c0c19d40303018101b6c198406db05a301b6c188406db082d00d040d9e0a2e0367825780d9e1346036781bd80d9e073a0367816780d9e0cae0367840980d9e1386036783b980d9e0d9a0367812780d9e04d20367801880d9e0b5e036782ad80d9e0aba0367831980d9e027a013a8174c1a8405d3039f0174c0f2405d306c30174c26dc05d30245035940006136a00018140800060c22000184d3800060c5e0001803b800060c620001828a80006012e0001825680006093a0001800080ba604f602e9801980ba60ed202e983c280ba6007a02e9805780ba6052602e9803280ba60d4202e9836180ba606ce02e981f580ba606e202e9839f80ba609a602e982a180ba60a8e02e9830e80ba612c602e9817e80ba60c9e02e982f580ba607ae02e984c180ba60d8202e9847280ba60ca602e9817480db6121e036d80a180db61016036d841e80db60c2e014c81b3c0a0406cf061101b3c269c06cf062f01b3c01dc06cf063101b3c145c06cf051501b3c025c06cf028701b3c12b406cf036701b6c165c06db08df01b6c0bf406db022501b6c07dc06db06c501b6c118406db009901b6c260c06db09a101b6c164406db00a901b6c11f406db029d01b6c20fc06db079f01b6c0a1406db024f01b6c1a9406db078f01b6c1fe406db081901b6c201c06db081301b6c05dc06db05f501b6c102c06db016d01b6c14ac06db089101b6c08ec06db032b01b6c142c06db050f046040d9e05020367830880d9e134e0367831780d9e00ee0367831880d9e0a2a0367804b80d9e050e0367825680d9e093a036781de80d9e0bb2036781b680d9e0ea20367814580d9e0132036784c180d9e13420367840c80d9e03ee036784dc80d9e053a024e8032c028412e1000184da8000605020001830880006134e000183178000600ee00018318800060a2a0001804b80006050e0001825680006093a000180328000600020367827d80d9e09fa036784d780d9e01860367817e80d9e0f8e0367832780d9e07ca036781f080d9e0e7e0367830e80d9e0d860367810c80d9e05260367837c80d9e0de6036784b380d9e121e0367840880d9e079a036780da80d9e10ae03678134800da0433062f010cc0f94043300a1010cc0f84043307c7010cc13f4043304fb010cc151c04330077010cc18c404330097010cc0a1c043304ad010cc258c043303d5010cc086406cf029f01b3c1e7406cf00ff01b3c15b406cf09c701b3c159c06cf026903864086607ca02198269808660c620219831780866093a02198140808660d3e021984d980866121e021984be808660c2e021981728086602860219840580866107a014c8061c269c018706310061c0dac018709b10061c1ff411790001803280006136a00018140800060c22000184d3800060c62000180dc800060c5e0001803b800060a2e0001828a80006012e0001814380006095a0001824e800060432000182cb8000611be0001817e80006000200c381498030e0dde00c3800d8030e085e00c382308030e0f8e00c381c78030e101200c384058030e063200c384be8030e11ca00c381ff8030e083600c382d18030e030e01a2800dc17640037061d000dc075400370557000dc14440037054b000dc13b400370901000dc1d34003707fb000dc202402ed) (ReplayFast.packedGroup 3 0x2b8000800ae136a002b8140800ae0c22002b84d3800ae0c62002b80dc800ae0c5e002b803b800ae095a002b828a800ae0d7e002b828b800ae012e002b8143800ae095e002b824c800ae093a002b824f800ae042e002b8402800ae0142002b8069800ae131e002b805f800ae018e002b8062800ae0476002b80fc800ae03ce002b845e800ae0c36002b84a7800ae10ee002b83e2800ae100e002b83fe800ae0f86002b8484800ae05ae002b81b3800ae0f2e002b8174800ae0056005d801e8017600ba00838041803d601be00f58092803d60c0a00f584c3803d6051e00f5814d803d6097200f580e0803d603ca00f58392803d60e7600f5812d803d604ce00f5826b803d6090a00f580b0803d60c1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b8318800ae0a2a002b804b800ae095e002b80f6800ae0056008381498020e0dde0083802e8020e075a008380fc8020e03ce0083845e8020e10ee0083817480b6200bb0077002ec028400bb00d304c7400ae1152002b84ab800ae133e002b80f6800ae0936002b83a3800ae0cbe002b8336800ae0cee002b831b800ae0d06002b831c800ae0d12) (ReplayFast.packedGroup 1 0x2b8454800ae12ae002b84cf800ae0002002b84da800ae0502002b8308800ae134e002b8317800ae00ee))))
def a1 : List (Nat × Nat) := [(0,0x2000e406b835013807002d814009a022010007803a00c), (13,0x10007903c41da0e406f03681a80cf066031814409f04701c009401e), (21,0x2000e405102781380560280134074022010007803a00c), (46,0x7f02700fe071036016c0a004f026808003a00c), (50,0x7f02e016c09e04a01d808003a00c), (97,0x8003901b40d706a032414609e04e018007401e), (192,0x5d10bf04702000fe07e83c81d80e406a033c1760a204e024810007f03e01b80d406102d814009e04d016008003a00c), (268,0x1dac38c10007f03c81d80e006a03401760a304f82700e006002d813403a00c), (372,0x8803c81c80d4067828814209e04801c40c0050027813404402000f004802200c), (435,0x74207e83b01c80d405f02f01760b00510278138090035013407402c011007802000c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59818f801660f2e058a8029c0a0400a706110029c0bf400a709a70029c18c400a705170029c237c00a700010029c26d400a7062f0029c01dc00a705150029c025c00a700590029c014c010702930041c1bcc010706fd0041c1bbc0107005d0041c10d40107038f0041c202c0107031f0041c1dfc010708e50041c100c0107041d0041c168c0f050053802c8014e050e0053804b8014e0502005383088014e05fa005380fb8014e0002005384da8014e134e005383178014e00ee005383188014e095a0053828a8014e0d7e005382578014e09360053824e8014e093e0053805a8014e00ba0053805f8014e018e005380628014e0106005381c78014e101600538029803ce116200f3818e803ce0cae00f384db803ce0d4e00f38122803ce0cbe00f3835b803ce0cda00f38326803ce0cee00f38344803ce0c6e00f3831c81a0a00a702810029c184400a709a70029c18c400a7038f0029c202c00a708090029c201c00a707c70029c18bc00a700d30029c028400a7049d0029c0bf400a7064f0029c0a1c00a700970029c07dc00a705170029c237c00a705970029c26d400a705150029c12b400a7049b0029c03cc00a7069f0029c100400a706c30029c1a6400a706b30029c1d2c00a7064d0029c063c00a706890029c066c00a706390029c185400a704df0029c1a0c00a701730029c06bc00a706370029c057400a7029d0029c156400a706770029c10a400a7075b0029c014c01eb000f04ac403ce01a600f38402803ce093a00f38327803ce095a00f3835f803ce093600f384db803ce048a00f38359803ce0d6e00f38361803ce0c9a00f38344803ce0c7200f38341803ce0c6e00f3833b803ce126600f38472803ce024a076a8041c0004010702810041c1844010709a70041c18bc010709b50041c12b4010704af0041c025c010700770041c0a1c010702fd0041c07dc010700590041c02d40107005d0041c0314010700c70041c0284010708050041c126c0107064b0041c1a3c010704830041c1a1c010704810041c18c4010705170041c237c010705970041c06e40107049f0041c10cc010703f50041c19e4010708130041c19b40107024f0041c197c0107029d0041c16bc0107055b0041c1564010706a70041c0754010706570041c1864010706cd0041c0c1c010705f10041c1e5c010703ed0041c162c010701250041402d6093a00b58140802d60c2200b5817e802d60c9e00b584d3802d60c6200b58317802d60a2e00b5828a802d6093600b5824f802d60d4200b5821a802d60d8600b581c7802d60d3200b58405802d60c9a00b5818f802d60d1200b583cb802d60c7200b58341802d60c6e00b5833b802d60cda00b5832f802d60d4e00b5832b802d60d9a00b584ba802d60dde00b5805f802d6018a00b58359802d608da00b58122826da00b30281002cc184400b309a7002cc18c400b30517002cc237c00b30597002cc000400b309b5002cc18bc00b30077002cc145400b30097002cc12bc00b304ad002cc126c00b3049d002cc127c00b30099002cc200c00b308a1002cc02ac00b3012d002cc02bc00b300e9002cc1bdc00b30293002cc02fc00b300c7002cc031400b30059005ac034c016b0987005ac2624016b00b50079c1f1c01e7038f0079c201c01e708090079c202c01e708b10079c195c01e706a70079c197c01e701810079c19b401e7069f0079c0bdc01e706770079c1b0c01e706370079c1a0c01e706390079c1a2401e7063b0079c1acc01e7074b0079c063c01e700f3007ac066c01eb0305007ac185401eb04df007ac057402e500b58256802d6095e00b58140802d60c2200b584d3802d60c5e00b58000802d6100600b5804b802d6114200b58055802d600b200b5803b802d60dee00b5805f802d601d200b5804c802d6015e00b58069802d6136a00b58096802d6130e00b584c4802d6018a00b58063802d6052600b58143802d605fa00b580fb802d60c6200b5828b802d611be00b58041802d6138600b581fc802d6061e00b5830c802d6101608e08041c0a04010706110041c269c0107062f0041c034c010706310041c145c010708df0041c165c010705150041c09a4010704b30041c271c010701210041c09fc010707f70041c05cc010709330041c05740d010059800080166012e00598140801660c22005984d3801660c5e0059803b8016611420059837b80166018a005980638016605260059805780166016a00598055801660132005981438016605fa005980fb801660c620059828b8016611be005982cb80166136a005980dc801660a2a0059825780166095a0059824d80166093a0059824f801660d4200598361801660d3200598242801660d1e00598241801660d0e00598240801660cf600598339801660cce00598354801660cb200598041801660f8e005981c78016610160059807a80166066200598458801660d9e005984e1801660cae00598134801660062005983538016602e6005982c7801660cbe005980ae8016602b600598336801660cfe005983c0801660fa600598139801660f960059806a801660bbe005980288016201eb0097007ac01dc01eb0281007ac228401eb06f7007ac031401eb00c7007ac02fc01eb00ab007ac026401eb0517007ac237c01eb0597007ac145401eb04af007ac12b401eb049f007ac1e5c01eb08e5007ac162c01eb0975007ac002401eb000b007ac1b3401eb071b007ac195c01eb0789007ac1e0401eb09a1007ac056c01eb026900b94020e0a2e0083833c8020e0892008381fd8020e0cda008384098020e0cbe008381278020e0d4e008382d78020e0ab6008382ac8020e0cae008380ea8020e0d9a0083830c8020e0622008383cb825d2005708a90015c255c0057099f0015c0004005709b50015c0a04005706110015c269c0057062f0015c01dc005706310015c1454005700970015c12bc0057002b0041c1da4010700650041c00f4010700af0041c2284010703ad0041c07e4010701e70041c22f4010708770041c0ba405b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x650029c017400a703690029c030c00a702930029c031c00a700c50029c0a2c00a703650029c0dbc00a701f70029c205400a703d30029c1fec0ad5002b8454800ae12ae002b84cf800ae0002002b84da800ae0502002b8308800ae134e002b8318800ae0372002b8317800ae00ee002b828b800ae0a2a002b804b800ae050e002b8256800ae093a002b80158014e0b2e0053846f8014e05fa005380fb8014e00a600598019801660ed2005983c28016600ca0059801e80166015e0059814980166017e0059806380166018a00598350801661142005982018016608da00598361801660c9e0059840980166049e0059835980166053a005982ad801660ab2005983828016603aa005982ce801660c32) (ReplayFast.packedGroup 2 0x10702810041c0f940107005d0041c0a4c010700c70041c031413650059803b80166012e005981408016611420059837b8016605260059806380166018a005984d4801660f8e03de8029c13f400a704fb0029c0a0400a706110029c269c00a7062f0029c01dc00a700970029c0a1c00a703710029c028400a7))))
def a2 : List (Nat × Nat) := [(21,0x80039014409c02b014009a022010007803a00c), (41,0x8003f81c80d706a028c13c09c038816c0a004d010007803a00c), (44,0x10007f03c81b80a304f82700e206102d814009e04d01d008003a00c), (65,0xfe070028c138071030016c0a004f026808003a00c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67300c0c199c030306a900c0c19640303018100cac22c4032b032b00cac1b3c032b065700cac1fcc032b060900cac1a9c032b003f00cac21bc032b065f00cac012c032b012900cac1bfc032b003700cac0a74032b04c500cac1f74032b085700cac1684032b00cb00cac19bc032b072300cac08cc032b096b019440606005e018181358060605020181830880606134e018183178060601460181804b80606001a018180b08060603020195843980656008e0195802580656003201958420800da0303028100c0c1844030309a700c0c18bc0303007700c0c145c0303051500c0c025c030304af00c0c12b40303049b00c0c12740303049f00c0c1a84030306c900c0c1a5c0303063b00c0c1a240303063900c0c1a0c0303063700c0c19dc0303066d00c0c197c030306a700c0c195c030306cd00c0c0fb4030304c500c0c1e240303010f0065405860f52075e807cc0a0401f30611007cc269c01f3062f007cc02d401f3002f007cc09ac01f300a3007cc01dc01f30631007cc145c01f30515007cc025c01f30287007cc126c01f3049d007cc127c01f301f7007cc193c01f3064b007cc1a3c01f30483007cc1a1c01f30481007cc19ec01f300f5007cc03e402c3029f00b0c214c02c3003700b0c012c02c3070500b0c1dd402c300ff00b0c107402c3043500b0c118402c3062100b0c1f24129900f98017803e6014600f98256803e601f2015b80ad8058608be0161818e805860bb20161841e81d4202b7012300adc1fcc02b7002f00adc028c02b7028700adc12b402b7015b00b0c1b1c02c3042f00b0c26dc02c3029d00b0c091402c3070500b0c1c3402c306b300b0c00dc02c300d700b0c21440241015b80918056e0fe6015b83398056e0cce015b83548056e0cb2015b81358056e0146015b82578056e0bb2015b830e8056e12c6015b83a88056e124e015b813a8056e107a015b841d8056e1072015b800b8056e0eea015b806c8056e0d9e015b81758056e05de015b802f81782024704610091c0c7c024705d90091c20f40ea100f98135803e604c600f98006803e601f2012384398048e008e012380258048e003201238420800da01f3026b007cc1a8401f30461007cc11b401f306c3007cc176401f309bb007cc1d4401f30927007cc1abc01f302750468403d6005e00f58135803d6014600f5828a803d6050e00f58100803d60b7200f584d2803d6085e00f5830e803d612c600f583a8803d6082a00f583fd803d60eea00f582f2803d6053a06fe8029c255c00a7099f0029c22a400a702810029c184400a709a70029c18bc00a700010029c02d400a7002f0029c09ac00a700a30029c18c400a701b90029c01dc00a705170029c145400a700970029c0a1c00a704af0029c12b400a7049b0029c127400a7049f0029c1bb400a706f10029c1bcc00a7070f0029c00dc00a7029d0029c09f400a7081b0029c214c00a7003f0029c010400a705a90029c003400a706090029c099c00a706cd0029c195c00a706a70029c197c00a7066d0029c19dc00a706370029c1a0c00a706390029c1a2400a707490029c014c01eb00f3007ac07e401eb01e7007ac253c01eb07c5007ac21dc01eb01e5007ac242401eb029b007ac1d3401eb09870195403ce093a00f38140803ce03ee00f38326803ce049e00f3834c803ce0d3e06c28029c184400a709a70029c18c400a709ab0029c07dc00a500b58017802d604d600b58051802d600ee00b5804b802d6095e00b58256802d6093a00b5824f802d6130a00b5844c802d6130600b58262802d6052600b5805a803ce0f1200f383f9803ce12aa00f38058803ce015e00f3801f803ce006e00f38008803ce002600f3842b803ce0e3200ca805ac025c016b002f005ac2264016b0293005ac01dc016b0985005ac1314016b0983005ac09ac016b00a3005ac12bc016b049d005ac127c016b010f005ac032c016b0857005ac00dc016b00af005ac1db4016b086f005ac0044016b0013038d4014e0a2a005381008014e0b72005384d28014e0bca005383fd8014e0ff2005383a88014e049e043e8000c22a4000302810000c18440003099f0000c269c000306310000c06e4000309570000c18bc000300770000c145c000305150000c025c000302870000c26d4000300010029c0a0c00a704a50029c022400a707350029c1d5c00a7008b0029c021c00a70053005ac165c016b02fd005ac02d401e700650079c0f9401e704610079c237c01e7001b0112402d6093a00b58140802d60c2200b5817e802d60c9e00b584d3802d60c5e00b5803b802d60c6200b5828a802d6050e00b58256802d600b200b58269802d60a8e00b5827d802d609fa00b58172802d60e7e00b581f0802d6135e00b580a1802d6101600b5841e802d60d8600b583e3802d6029a00b5810c802d60c2e00b58487802d6032a00b582b6806ca00b30611002cc0bf400b30597002cc269c00b30631002cc06e400b30517002cc145400b308df002cc0164016b001b011240166063200598217801661016038e8029c26d400a702810029c184400a709a70029c18bc00a700770029c025c00a702870029c126c00a707470029c197c00a7066d0029c19dc00a706370029c1a0c00a706390029c1a2400a70053002cc0dc400b3006500614014e0502005383088014e0056005384d38014e0c620053828a8014e012e005381438014e093a005380298016603f2005980f380166129e005983e2801660e9a09088029c176400a704ad0029c1afc00a702d10029c0eb400a7064d0029c20f400a706990029c1d3400a7061f0029c238c00a706c30029c0eac00a708930029c084400a703a90029c259c00a700ff0029c1ac400a700ed0029c04cc0245002b84d3800ae0c62002b816a800ae074a002b83df822f2000308a90000c255c0003099f0000c26d4000302810000c1844000309a70000c18bc000305150000c025c000302870000c00040057002b0029c014c00b302fd002cc07dc00b30083002cc228400b30059005ac02bc0ed1) (ReplayFast.packedGroup 3 0x1e700c0c253c030309ab00c0c1f140303087700c0c07940303090900c0c1d340303029b00c0c261c065500f98326803e60d3200f98361803e60d8e00f9834f803e60e9a00f9810f803e6104e03f08029c255c00a7099f0029c22a400a702810029c184400a709a70029c18bc00a700010029c02d400a7002f0029c09ac00a700a30029c01dc00a706310029c145c00a705150029c025c00a702870029c12bc00a704ad0029c126c00a7049d0029c127c00a70053007cc03e4030301f900c0c079c030308bd00c0c186c0303094f00c0c26ac030307c500c0c21dc0303080700c0c24240303074d00c0c0a7c030306c700c0c1a640303048500c0c1a3c0303048300c0c1a1c0303048100c0c19ec0303))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49b0029c127400a7049f0029c014c01f30293007cc1bb401f306f1007cc1bcc01f30775007cc00dc01f3081b007cc214c01f30857007cc00fc01f30041007cc16a401f3000d007cc182401f30267007cc1b3401f30657007cc1a9c01f3065f007cc19b401f30677007cc18dc01f30683007cc18e401f30689007cc1d2401f300f900c0c07e40303) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9a70029c18bc00a700010029c02d400a7002f0029c09ac00a700a30029c18c400a701b90029c01dc00a705170029c145400a700970029c0a1c00a704af0029c12b400a7) (ReplayFast.packedGroup 0 0x29c255c00a7099f0029c22a400a702810029c184400a7))))))
def a3 : List (Nat × Nat) := [(0,0x2000e404e015809a022010007803a00c), (21,0x4001e00e406b835019209e038018003c010), (41,0x100072028813807002b014009a03a011008003a00c), (44,0x4001c80da06b83501980a204f82700e006002500e803c010), (90,0x9c03801840b60500278134074022010007c03a00c), (121,0x37684001f40f207603901c00da06a02f013807c03901800b804d), (122,0x4001fe0ec07203801ae0d406782880e006002e016c09e04a01d008003e01d), (145,0x10007f03c81d80e4070035019e0a203f01c00c0010), (173,0x71731104001fc0f207603901c00dc06a033c14409c04901f00e006002e016c09e04a01d008804001f00e8040018004), (176,0x1700a002d00e806802200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d000fc195c003f05a1000fc1a9c003f065f000fc19b4003f0677000fc18dc003f0683000fc18e4003f0689000fc18ec003f01ab000fc00fc003f0049000fc012c003f0085000fc038c003f0129000fc00dc003f003b000fc0204003f011f000fc213c003f0841000fc1f74003f0265000fc0a6c003f04bf000fc036c003f05dd000fc0794003f074b000fc1c7c003f0721000fc08cc003f0267000fc1b0c003f001f007bc128401ef0651007bc122401ef00f70013406ae0a2e01ab828a806ae04c201ab800b806ae012a01ab832c806ae0d5201ab8333806ae0cd201ab8339806ae0c7e01ab833e806ae0b46078280cac025c032b002f00cac0a04032b061100cac269c032b062f00cac01dc032b00a300cac2634032b00c500cac031c032b00bf00cac0a4c032b051700cac1454032b04af00cac12b4032b049b00cac1274032b049f00cac1a84032b06c300cac1a64032b048500cac1a3c032b048300cac1a1c032b048100cac19ec032b067300cac199c032b06a900cac1964032b009500cac03e4032b029d00cac1e24032b072700cac0a34032b054b00cac011c032b013d00cac0c44032b02f900cac063c032b019b00cac06bc032b04df030a404f60f2e00188023c09ac008f0047009ec00f4027b003f009ec206c006d00f98017803e604d600f98143803e60e0a00f9837f803e6006e00f9840d800fa012b000d004ac1b3c0c11005381358014e0502005383088014e134e005383178014e01460053803b8014e0c62005382568014e0a2a0053835f8014e0a2e005381438014e093a005380fb8014e0c9e0053802980256012a00f98402803e601a600f983f9803e6015200f980c0803e6053a00f9807c804f60866013d834f804f60802013d818e804f60d86013d840a804f60c32013d83b9804f61086013d8359804f611c2013d80c7804f60ffa013d80cd804f6035e013d809e805ba0303028700c0c1c34024100f98127803e6136e00f9840980fd2015302630054c1e5c0153000d0054c0064015300470443402560d2e00958360802560d420095832980256086a0095836180256136e0095812281aca00a702810029c184400a709a70029c18c400a7049b0029c127400a709a50029c190400a703f50029c10cc00a706370029c260400a706830029c1adc00a706390029c19340d110041804b80106005e0041803b801060146004184c680106018a0041805f80106052e0041813580106095e0041825680106093a0041824f8010610060041845080106130a0041805880106025a004180578010601d20041801b8010610360041842080106007e004182d4801060022004180098010601b60041838d801060e520041825c8010610c207888011c255c004700010011c00bc0047026b0011c267c004708a90011c0a04004706110011c269c0047062f0011c028c004700770011c18c4004705170011c1454004700970011c0a1c004704af0011c12b40047049b0011c12740047049f0011c014c004707690011c246c004707850011c0194004707050011c005c0047000d0011c1824004700110011c004c004702930011c0a74004701050011c1b34004706570011c008c00830041004ac133c012b04d3004ac24ac012b06d1004ac1214012b0659004ac1a3c012b065b004ac120c012b065f004ac1a1c012b066d004ac1204012b0677004ac19ec012b0637004ac19d4012b0683004ac2504012b0689031c4010605020041830880106134e00418318801060a2a0041824d80106093a00418353801060cbe00418336801060cee0041831b801060d060041831c801060d12004183a4801060082009580fc8025603ce009584a7802561356009583e28025610ee00958484802560e9a032a8020c0a04008306110020c269c008306310020c1454008301230020c03cc008302010020c16e4008307f902f24008e12ae002382578008e093e002384cf8008e1152002381408008e0c22002384d38008e0c5e002380008008e012e002380518008e04d6002380298008e1236002380098008e0022002382568008e093a0023803b8008e0f0a002380178008e050e002383b48008e0e0a002382628008e0e52002381468008e0a2e002383048008e0d9a0023832b8008e1046002380258008e0082002381338008e0e2e002380828008e053a002381498008e002e002381308008e015e002380328008e0a2a0023824d8008e0932002381458008e1242002380548008e03ee002383cf8008e050a0023804a8008e004600f9807c80606099e0181827c8060609a60181827e8060612560181836880606090a0181832c806060d1e0181832d8060609060181832f806060d0e018183368060609020181833d806060cfe0181833a806061052018180d5806060f1a0594807cc0a0401f30611007cc269c01f30631007cc145401f3049b007cc127401f306a7007cc152c01f3065f007cc19b401f30677007cc18dc01f30683007cc18e401f30689007cc18ec01f30697007cc1b0401f300f900c0c1a84030306a500c0c1b240303021300c0c17640303061d0118403e60a2a00f98100803e60b7200f9812b803e6120600f9811b81a8a00a709570029c000400a7002f0029c09ac00a7099f0029c22a400a702810029c184400a709a70029c18bc00a700a30029c01dc00a705170029c025c00a702870029c02d400a70053007cc134c01f304fb007cc13f401f3016f007cc03e40303029300c0c1bcc0303070f00c0c00dc0303029d00c0c09f40303085300c0c215c030301ad00c0c0f6c030303dd00c0c087c079500f9827e803e609f600f98017803e6134e00f98318803e60c5e00f9807c8060603f2018180f380606117a0181830d806060f8a0181843b80606100e018183fe806060ad6018180da8060607960181817180606001a0160807cc13f401f304fb007cc00bc01f3026b007cc028c01f30287007cc0f8401f303d9007cc187401f30963007cc0f5401f30017007cc1dd401f3076f007cc1bfc01f3027d007cc0a740359) (ReplayFast.packedGroup 3 0x1f81438007e0082001f800f8014e09a60053827d8014e09fa005384d98014e1352005380b78014e117a005384038014e0ffa01b4800fc255c003f099f000fc22a4003f0281000fc1844003f09a7000fc18bc003f0001000fc008c003f0041000fc025c003f002f000fc01dc003f00a3000fc2634003f00c5000fc031c003f00bf000fc0a4c003f0297000fc09ac003f0631000fc06e4003f0515000fc0a1c003f04af000fc12b4003f049b000fc1264003f049d000fc127c003f0053000fc07e4003f01e7000fc22f4003f061b000fc253c003f09ab000fc1f14003f0877000fc201c003f07fd000fc1f0c003f0909000fc0654003f0805000fc034c003f07f3000fc02a4003f0181000fc22c4003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6370029c19cc00a706750029c1a0c00a706610029c168c00a7082d0029c062c00a706390029c068c00a706890029c1fe401e5001f80118007e12ae001f804b8007e0002001f80178007e133e001f84548007e0502001f83088007e134e001f83178007e00ee001f80518007e131a001f80628007e018e001f81498007e04d6001f83188007e0a2e) (ReplayFast.packedGroup 1 0xa7049b0029c0a0400a7064b0029c26cc00a7068f0029c1a9c00a7054b0029c120c00a7065f0029c1a1c00a7066d0029c120400a706770029c19ec00a7))))
def a4 : List (Nat × Nat) := [(15,0x4001c809c02b014009a03a011008003a00c), (17,0x4001c809c03801580a004d011008003a00c), (32,0x9c03881840b60500278134074022010007c03a00c), (35,0x22209c02f017004001f00e806801c00c), (41,0xb4e10007d03c81d80e607203801b40d4067827011c07c03901800b804d01700b004400c), (74,0x2c0024812004f00f804801e004), (84,0x7f038814009e02000f806802200c), (124,0x2700f405e02e016c09402000f807401c00c), (158,0x8802400e2050010004401c00c), (192,0x3f810007f03d01b80bc05c02d812807c01a), (202,0xfe072035c1a80be05e02c014409c04801f80e205b0280134074022010007c03a00c), (213,0xe406b833c14409002780e805802200f804801e004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a1007ac100c01eb06c3007ac031c01eb0739007ac1bec01b900c3828b8030e11be00c382cb8030e0a2a00c382dc8030e0f5e00c380ea8030e038a09048042c165c010b02970042c01dc010b00a10042c179c010b08970042c031c010b04030042c0d64010b07af0042c055c0be9007d82cb801f6058a007d80ab801f60bea007d83d7801f6063e007d8050801f601a6099a8011c0a04004706110011c269c004706310011c06e40047062f0011c145c004705150011c0b44004703510011c008c00fb0619003ec1dcc00fb0137003ec080400fb05b9003ec238400fb0151003ec075400fb04e30466401660a2e005982698016606d6005981728016606ae005980b6801660b2e005980a18016602ae017a8015c126c005708350015c0a04005706110015c269c005706310015c09b4005708bd0015c192c0057068f0015c120c005706870015c12040057067b0015c19cc005706670015c20dc005707d50015c1e64005705170015c127c0057002b002cc165c00b308df002cc006c00b30319002cc0d7400b30619002cc04dc00b30157002cc052c00b307fb02fa4006e0c22001b84d38006e0c62001b828b8006e11be001b82cb8006e0372001b828a8006e003602248015c269c005706310015c09b4005708bd0015c20d4005708370015c1e64005705170015c0b440057002b002cc1cac00b3061904b74014e0502005383088014e134e005383188014e04da0053845e8014e106a0053841b8014e0faa005383cc8014e1066005384178014e0c5e0053803b8014e050e0053800f8014e00a60059806180166135e005981728016606ae005982cb801660f8e005980a18016602ae05f48029c0a5c00a7049b0029c0a0400a706110029c269c00a706310029c22f400a7064b0029c1a3c00a704830029c1a1c00a704810029c18bc00a700770029c145c00a700970029c26b400a700230029c0e3c00a708df0029c10d400a703070029c19e400a700d30029c186400a7066d0029c225c00a708e10029c031c0c790023814b8008e0502002383088008e05a2002381d68008e0c32002383b98008e01a6002384708008e112e0023806380df2003f0281000fc1844003f09a7000fc18c4003f026d000fc22f4003f0835000fc20dc003f07d5000fc1e64003f001f0011c030c004703e10011c0b94004703570011c18740047083d0011c050c0047013700a54007e0936001f841a8007e0502001f83088007e134e001f83188007e04da001f845e8007e0c96001f83478007e0906001f83438007e0902001f833d8007e0ce6001f83338007e106e001f83cc8007e0a2e001f824f8007e00b2001f81688007e0056001f83958007e0c32096e8000c255c0003099f0000c22a4000302810000c1844000309a70000c18bc000300770000c18c4000300970000c0004003f00a3000fc09ac003f001f0011c0a0c004700890011c022c004700870011c01f40047091b0011c03e40047029d0011c008c00a701f90029c079c00a708bd0029c1f1400a708770029c201c00a707fd0029c014c010b04fb0042c13f4010b01b301714014e093e005381408014e0c22005384d38014e0c62005380fc8014e03ce0053843b8014e11620053832b8014e050e005384a78014e12120053845e8014e0ffa005384038014e012e005383178014e00ee005380518014e01f20053814e8014e04d60053848d8014e005e0053828a8014e095a0053824d8014e093a005384d58014e0e9a005383538014e0d8e005381858014e06560053832f8014e0fe6005380838014e0cda0053801f8014e0cee005380258014e0c6e0053801b8014e0d06005383ee8014e10ae0053831c8014e0bba005381798014e0d120053831d8014e0d660053810e8014e031e005380ce8014e0b42005380d3806ca004700970011c0a04004706110011c269c0047062f0011c01dc004700a30011c03e40047029d0011c09ac0047091b0011c00bc004705170011c0a1c004700230029c134c00a704fb0029c13f400a703d90029c05bc00a705670029c1fe403590023824d8008e0c96002383478008e0906002383438008e09020023833d8008e093a002383278008e050e0023804b8008e0502002380fb8008e0c22002384d38008e0c5e0023803b8008e01460023807c8008e04d60023848d8008e005e002383188008e0a2e0023828a8008e093e002380118014e00a60085814f8021610a60085807f80216006e008583b78021600960085801f8021604fe008583ec8021611720085818f8021608c20085820e802160ee6094c8029c145400a704ad0029c1a5c00a706c10029c0a7400a7026b0029c246c00a7002f0029c014c010b0085007ac1fcc01eb0107007ac00fc01eb004b007ac00dc01eb0857007ac03d401ef00f7008fc117c023f069f008fc1004023f083d008fc1b0c023f08d70359403de01ee011f841e81d3201ef06c7007bc0ffc01ef021d0359403d6063a00f5818c803d6043e02ee8042c0c7c010b04610042c194c010b083d03a64014e0a2a005381008014e0b72005384d28014e0bca005382178014e0866005383fd81d32004705170011c1454004700f50011c048c004700ff00ad4007e12ae001f80008007e005e001f81358007e133e001f84548007e0502001f83088007e134e001f83178007e0146001f803b8007e0c62001f828b8007e0a2a001f804b8007e050e001f82578007e095a001f824e8007e093e001f80118007e131a001f81498007e017e001f80638007e018a001f800f8014e0ed20053848d8014e00ca005380578014e0e0a005381308014e002e005380068014e0c12005380088014e0026005384508014e053a005383668014e0e520053832b8014e051a005380298021603f2008580f380216117a0085830d802160f8a0085843b80216100e00858042803de0ad602dc8042c1844010b09a70042c18c4010b08bd0042c1ff4010b01f90042c079c010b08770042c1454010b054b0042c26ac010b03010042c0be4010b05a30042c062c0345) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x99f0000c255c000302870000c22a4000302810000c1844000309a70000c18bc000306310000c01dc00030001000fc09b4003f0799000fc1f54003f0837000fc20d4003f08bd000fc014c003f0089000fc007c0057002b002cc09ec00b30033002c4014e093a0053841a8014e0502005383088014e134e005383188014e04da0053845e8014e0c9e0053841b8014e0faa005383cc8014e1066005384178014e103e005380dc8014e0c5e0053803b8014e0a2e0053828a8014e012e005381438014e095a00538029801f604f6007d8019801f600b2007d8015801f60046007d846f801f600fa0085830c8021611c20085846680216010a00c38061803d601ea00f780698266a01eb0297007ac0a0401eb) (ReplayFast.packedGroup 2 0x1f82db8007e0c5e001f803b8007e127a001f824c8007e09fe001f83218007e0902001f828a8007e012e001f81408007e0e8e001f81c58007e06fe001f832f8007e001e001f83af8007e1122001f83368007e10d2001f80198007e0542001f81008007e0ee2001f833c8007e0192001f812180ec20003))))
def a5 : List (Nat × Nat) := [(0,0x800390138056026808803a00c), (13,0x10007883901b40d706a033014409f04e01c009401e), (15,0x4001e20e506b833c17c0ac05002780b605002680c004402000f007402200c), (17,0x7203801ae0d4051028013c09c04001c40c005c028013409403000f006002000c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7fb0042c1fe4010b00790042c25940af5000b80048002e0932000b827f8002e0c86000b82408002e0cf6000b83398002e0cce000b829e8002e0a2e000b828a8002e012e000b81438002e095e000b82568002e093a000b824f8002e0502000b82c48002e00160085803b80216003e0085831880216054e00858152802160afa00858292802160a520085829080216037e00858039802160c1e0085831a8021604ba00858366802160ea600858394802160cae008583e0802160d4e008582cf802160c520085832f802160506008583368021600fa0085833c802160066008584b2802160cc20085841c8021610260578803ec059c1109001f82c48007e0516001f829e8007e0a2e001f828a8007e11da001f80fc8007e11fe001f80eb8007e04ea001f83fd8007e1012001f841e8007e1072001f83978007e0f8a001f849b8007e0c1a001f80e98007e0cc2001f843f8007e112202d28005c14f4001705170005c025c001704af0005c127c001702810005c18bc001702a70005c0a94001705b70005c1494001705290005c1484001701bf0005c1914001703a10005c183c001705770005c22cc001707c10005c18dc001706570005c167c001706770005c1b34001702830005c077c0017066d0005c18d4001703130005c24640017048b0005c1ea40017075f0005c09a4001700330005c221408550009824c8002609fe00098342800260a7a0009828b80026012e0009814380026095e0009824d80026093e000981408002603ee0009800f800260012000b81d18002e0c96000b83478002e0906000b84598002e0cae000b83668002e00a6000b802c8002e00ee000b848a8002e0016007d83c2801f60056007d8216801f6062e007d8405801f6071e007d8318801f6054e007d8152801f6037e007d8039818d200b3062f002cc16dc0c8d005382a88014e0a9e005380638014e018a005381fe8014e08ae0053840980932005702630015c1e5c005705f1000c4002e012e000b81408002e007a000b83778002e0ed2000b80628002e085a000b822b8002e0f7a09428004c14f4001305170004c025c001304af0004c12b40013049d0004c127c001302810004c0234001300090005c18c4001702a70005c0a94001701bf0005c183c0017025d0005c002c005700770015c15f4005708a10015c01cc005706f70015c02fc0e51000b83188002e054e000b81528002e037e000b80468002e0932000b827f8002e0d0a000b829c8002e0a6e000b82568002e0a2a000b835f8002e0a2e000b804b8002e095e000b824d8002e093e000b83228002e0c8e000b84598002e0d1e000b832b8002e090a000b83668002e090e000b831a8002e0ae6000b803a8002e0d86000b835c8002e00f2000b805f8002e12be000b83c28002e053e000b84a18002e0f7a042a8004c0234001304990004c13fc001306430004c1204001305530004c15440013054f0004c15340013053d0004c145c001300970004c12bc001304ad0004c0a04001305b70004c18bc001300770004c2284001300ab0004c02bc001300e90004c1bdc001307690004c02fc001300c70004c0314001300090005c002c0057002b0029c202c00a7038f0029c10e400a703f70029c204c0499002b8184800ae0642002b83de8250a001703970005c0ec4001707bd04a140026011a0009840180026052e0009833d800260ce60009824e80026093e00098131800260f2e000982c6800260032000984728002612ea0009812d8002604c2000982d4800260012000b8005800ae0d9a002b806d800ae0e52002b832b800ae017a002b8353800ae0cd6002b832f800ae0cc2002b8425800ae0cda002b833a800ae030a002b80c1800ae0cf2002b83c1800ae033e084c800fc145c003f0097000fc12bc003f049b000fc127c003f001f0015c192c0057068f0015c120c005708b30015c195c005706cd0015c003c005706310015c112c005702a70015c0a94005701bf0015c01cc0c69000f81d18003e0b2e000f82c48003e0a2e000f82db8003e11da000f849e8003e0b0a000f83178003e04ea000f83fd8003e1012000f841e8003e1072000f820c8003e122a000f80bb8003e062e000f81fe8003e001e002b813481d7a003f0287000fc025c003f0281000fc07dc003f0499000fc13fc003f0643000fc1204003f067b000fc19cc003f0667000fc1544003f054f000fc14f4003f0539000fc14dc003f04ad000fc1454003f06bf000fc145c003f04af000fc126c003f049d000fc127c003f001f0015c18c4005702a70015c0a94005705250015c14a4005701bf0015c183c0057025d0015c00ac00a700770029c15f400a700870029c01cc00a706350029c1ca400a706cd0029c1d4c00a706570029c22cc00a704830029c1a3c00a704850029c121c00a705730029c1b0c00a7095f0029c0a7c00a709430029c093400a707af0029c201c00a705f50029c13940bed002b829e800ae0c1e002b8318800ae054a002b8153800ae0b12002b824c800ae09fe002b8342800ae0a72002b829b800ae095e002b824d800ae093e002b8322800ae0c8e002b81d0800ae0aee002b8459800ae0d1e002b831b800ae0cae002b8242800ae0cee002b8366800ae090e002b831a800ae00ea002b835c800ae00f2002b80158014e0626005384058014e107a0053809f8014e0e8a005382fa8014e052a005383d78014e0ffe02288015c18c4005702a50015c1624005704ff0015c0a04005702630015c023c0057078b0015c078c005706710015c209c0e85001f82c48007e0aa2001f82a78007e0a2e001f804b8007e0b6e001f84768007e0c5e001f813a8007e0ff6001f84048007e1032001f841e8007e1072001f80438007e003e002b8169800ae0b0a002b82cb800ae02ee002b8134800ae1306002b812680c82003f05b7000fc18bc003f0087000fc24f4003f0551000fc153c003f0517000fc025c003f001f0015c1614005705970015c05dc005702690015c260c0057024d0015c10140057041f0015c003c0ebd) (ReplayFast.packedGroup 3 0xbd8464802f6102600bd83de802f6075e00bd82d0802f60d4200bd80f4802f6047a00bd814e802f6014200bd814d82202010b000b0042c0a5c010b00090042c1264010b04ff0042c1a14010b053d0042c14e4010b05370042c12b4010b05150042c1afc010b05170042c025c010b04af0042c126c010b049f0042c0a04010b062f0042c0164010b02a70042c0a94010b05b70042c1a3c010b05250042c14a4010b05210042c06fc010b06450042c0e84010b04850042c183c010b05770042c22cc010b07c10042c121c010b06370042c195c010b059f0042c01f4010b06770042c1b34010b02830042c0784010b042b0042c19b4010b06350042c04fc010b00330042c01d4010b05f50042c1ae4010b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd828a802f60a7200bd829b802f60ae600bd8361802f6011200bd803b802f6052e00bd824c802f609fe00bd8321802f6090200bd833d802f60ce600bd82a8802f60a9e00bd82a6802f60d7e00bd824f802f6050200bd83cb802f6005600bd806f802f6024a00bd8377802f6017e00bd8063802f6018a00bd835c802f60cc200bd834f802f601a2) (ReplayFast.packedGroup 0 0x2f6095a))))
def a6 : List (Nat × Nat) := [(4,0x10007283801ae0d404e016c09a022010007803a00c), (5,0x100072835c1a809c038016c09a022010007803a00c), (7,0x2bf04001ca0e006b833c0e006002e013403c01d), (15,0x2fd04001ca0e106b835019e070027808803c01d), (21,0x55408801c40a004f0100044018004), (41,0x8003941c00dc03881b40c004d), (44,0x3581a6c1ae04e), (62,0x3781760a004f825811601e), (66,0x100072835c1a809c02d813809a022010007803a00c), (94,0xe2e5d12aa04001ca0e106b82ec13c07102e016c09e04d010007802200c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75826281bd2007b00a3001ec01dc007b0517001ec025c007b0287001ec12bc007b049f001ec0a04007b0809001ec2064007b083d001ec17cc007b0095001ec2424007b00f9001ec0a740b4100198005800660012001980178006609320019827f800660d0a0019829e800660a720019829b80066095a0019828a800660d7e0019828b80066012e001982578006609360019824f800660c5e0019802c80066054e00198152800660b6e00198347800660a4a0019829080066037e0019832280066090a00198307800660aee0019845980066090e0019831b800660cae0019833b800660d9a00198336800660c6a0019803a80066091a00198245800660d720019803c800660032003d805f800f6007a00858141802160122008582cf802160f7e0312801ec09ac007b0281001ec1bb4007b06f3001ec0114007b081b001b40066051600198140800660b120019848c8006612ca00198141800660f8a07428005c00240017053d0005c145c001700970005c0a1c001704af0005c12b40017049b0005c12740017049f0005c0a04001701f70005c002c00330077000cc00f4003300190042c18c4010b02a70042c0a94010b057d0042c06fc010b00730042c183c010b06350042c0974010b06cd0042c1ca4010b06570042c22cc010b04830042c1a3c010b064b0042c021c010b09850042c04340169003d8051800f600ee003d8017800f6012e003d8044800f6131a003d8029800f61006003d8490801020033053d000cc1264003304ff000cc190c00330481000cc19ec00330673000cc199c003306a9000cc1964003304af000cc127c00330589000cc23b400330275000cc20f400330095000cc0064007b008b001ec021c062d0019804b8006601460019801780066008e001981358006612360019805a80066003203168005c00bc0017026b0005c1264001704ff0005c1a140017054f0005c14e4001705370005c12b4001705150005c1afc001705170005c025c001702870005c12bc0017049b0005c127c0017062f0005c0164001702a70005c0a94001705b70005c1a3c001701bf0005c112c001706450005c12140017009b0005c22cc001704870005c195c001706cd0005c18d4001700750005c12340017048b0005c1ae4001700430005c246c001700790005c1bfc0017042b0005c0a74001701030005c26dc08990009824c8002609fe000983218002609020009833d800260ce600098333800260a7a0009828b80026012e0009825780026095a0009824e80026093e000980048002e0016003d8042800f600ee003d8044800f6007a00bb8318802ee054e00bb8152802ee0afa00bb8292802ee0a5200bb80df802ee00e600bb8307802ee0c6a00bb812e802ee0d9a00bb83a9802ee0e5200bb832b802ee0f8200bb805f802ee0d4e00bb803e802ee0f0a00bb832f802ee0cf2066c801ec002c007b0085001ec0224007b0077001ec0024007b0499001ec13fc007b0643001ec1204007b067b001ec154c007b054f001ec14f4007b0517001ec1454007b0097001ec0a1c007b04af001ec12b4007b01f9001ec02ec007b07c1001ec1614007b038f001ec02f4007b0033001ec1da4007b0785001ec0194007b003d0061c031c018700c50061c030c01bf00df007ac21e401eb0877007ac076401eb0523007ac21fc01eb085d007ac1fec01eb016d007ac137c029900df82a98037e0a9e00df81788037e064200df81918037e102600df83d78037e02ee00df80b68037e09be00df827580662018700890061c19cc0187049f0061c00ac018708e50061c1b34018706570061c1a9c0187065f0061c1984018706750061c20b40187087b0061c05b4018704df0061c13ac0ad100bd83e0802f60a7a00bd81c7802f60a2e00bd82c2802f603f200bd824c802f609fe00bd8321802f6090200bd829c802f60a6e00bd828a802f60d7e00bd824d802f6093e00bd8320802f60cf200bd831b802f60cda00bd82bb802f60cbe00bd8241802f60d4e00bd8347802f60cae00bd8242802f60d9a00bd8243802f60ae600bd8361802f6017a00c384588030e10f200c3843b8030e03b200c382918030e10fe00c3842e8030e0ff600c381348030e02da00c3826f80532017b0499005ec13fc017b0643005ec1204017b0679005ec19b4017b0089005ec0a5c017b0551005ec153c017b054d005ec14e4017b0537005ec127c017b0281005ec1e5c017b002b005ec037c017b06ef005ec02fc017b00c7005ec0314017b06b9005ec18f4017b069f005ec0344017b08c9005ec204c017b0437005ec1684017b01e9005ec08f4017b023702d7402ee001200bb80fc802ee001600bb8042802ee011200bb803b802ee093200bb827f802ee0c8600bb8240802ee0cf600bb8339802ee0cce00bb82a9802ee0a9e00bb829e802ee0a7200bb829b802ee0a2e00bb828a802ee012e00bb8143802ee095e00bb8256802ee093600bb824f802ee050200bb83a3802ee0d5a00bb83a9802ee0cbe00bb832b802ee0cda00bb833b802ee0c6e00bb82bb802ee090600bb8347802ee090a00bb8243802ee0ae600bb8361802ee017600bd8313802f60ed200bd83c2802f600ca00bd801e802f6018e00bd8062802f6076600bd8015802f60cc200bd834f802f6116200bd8421802f6102600bd843b802f603b200bd82c3802f60af200bd80ce802f60a4200bd8288802f604e200bd80c9802f6044e01d4805dc12b401770515005dc14e401770537005dc126c0177065f005dc19b401770677005dc18dc01770577005dc120c0177068f005dc121401770487005dc15cc017706c3005dc07e401770089005dc15440177054f005dc1afc01770097005dc0a1c0177049f005dc0a04017700bd005dc22c401770879005dc21dc01770909005dc0a14017701eb005dc07a4017707bd005dc204401770353005dc194401770875005dc25e4017706a1005dc1684017707d7005dc02840177005d005dc0a74017700bf005dc1ae4017700bb0061c03b4018700fb0061c04c41101) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2970023c14f4008f04990023c13fc008f06430023c1204008f067b0023c19cc008f06670023c1aa4008f06590023c1544008f054f0023c145c008f02870023c12bc008f04ad0023c1274008f049f0023c0a04008f0047003ac21e400eb0877003ac076400eb0909003ac148400eb01e9003ac01d400ff07bd003fc204400ff05a1003fc0a7400ff00f9003fc1c1400ff0709003fc16a400ff0011003fc004c00ff0037003fc1ca400ff081b003fc214400ff0841003fc060400ff08c90238401d60a2e007582c3801d609320075827f801d60c8600758240801d60aa6007582a8801d60a9e0075829e801d60a720075833c801d607ee00758336801d6102600758421801d6033a007582d0801d60af600758138801d61296007582d7801d603260075811380752008f00a30023c00bc008f05510023c153c008f04af0023c0254008f0047003ac03e400eb013d003ac0a7400eb02f1003ac0c8400eb0309003ac20540b41003d8004800f60032003d8051800f600ee003d8005800f60a7a003d824c800f609fe003d8321800f60902003d833d800f60ce6003d8333800f60d52003d832c800f60aa2003d82a7800f60a2e003d804b800f6095e003d8256800f6093a003d824f800f60502003d82c4800f6007a00758476801d60e8a007583a1801d60c620075814a801d603be00758153801d6054a007582be801d6012a007580df801d600e60075807c801d60c1e0075812e801d60e5200758141801d600fe) (ReplayFast.packedGroup 1 0x8f000b0023c07e4008f003d0023c025c008f00090023c00bc008f00190023c028c008f00770023c0224008f098d0023c0314008f00c70023c02fc008f))))
def a7 : List (Nat × Nat) := [(4,0x8003941ae0d404e016c09a022010007803a00c), (5,0x8003941c00d706a02700b604d011008003a00c), (12,0x8003941ae0d404e016c09c04d011008003a00c), (30,0x8003941ae0d404e01c00b604d011008003a00c), (35,0x100072835c1a80cf04e016c09a03a011008003a00c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2890029c072c00a701d10029c16d400a70053003fc080c00ff0079003fc1db400ff0075003fc02bc00ff06f7003fc1da400ff0293003fc258400ff003b003fc09a400ff05fb003fc110400ff030d003fc19e400ff00c9003fc238400ff066d031e401e60fd6007983f4801e6050e0079822d801e608d2007983ef801e600ca00798232801e6086200798429801e601fe007982fd801e604d200798382800da00eb0077003ac025c00eb0281003ac1db400eb00ab003ac02bc00eb06f7003ac239400eb0769003ac0a4c00eb0961003ac00ec00eb0269003ac05f400eb05fb003ac110400eb0417003ac19e400eb00c9003ac068400eb01a3003ac19b400eb063d003ac136c00eb01890307400ee0aca003b82af800ee006e003b84c1800ee0076007583ee801d604ca007580d48109a00a702890029c0edc00a707ad01034011e0aca004782af8011e00ee004783f58011e0f26004783f78011e0fd2004781518011e012e004781408011e003e004783b68011e015e0047837b8011e0ed2004781498011e12c20047801e8011e11be004780bb8011e04d20047801b8011e13060047801d8011e0fba004781328011e03520426801ec0f04007b039b001ec260c007b026902fd4007e0fde001f83f48007e050e001f81d38007e08b6001f846f8007e0f5a001f83ef8007e02ee001f82348007e08ca001f81348007e0142001f807f8007e10a6001f8382800da001708a90005c255c001702870005c22bc0017049b0005c1924001702810005c1844001700010005c1fbc001707ed0005c025c001704ad0005c127c0017062f0005c0a9c001702a50005c23740017093b0005c1414001705030005c06f4001706470005c1a0c001706370005c19dc0017066d0005c197c001706a70005c1d1c001706570005c002c003f07b1000fc1f84003f07e7000fc242c003f0289000fc003c003f04d1000fc1474003f05d1000fc1704003f05cd000fc17b4003f06c3000fc1954003f00c5000fc03fc003f0967000fc01ec003f003103854003e050e000f84568003e0e7a000f82428003e0502000f83088003e0c5e000f81538003e054a000f80de8003e0a06000f82848003e123e000f846e8003e115e000f82578003e093a000f824f8003e0a3e000f83078003e0ec6000f82a28003e08aa000f82298003e08a2000f84608003e0d76000f80668003e018a000f818a8003e00f2000f8048825ca001706770005c19b40017065f0005c0a04001706110005c18bc001702a70005c0a94001701bd0005c0a1c001708ad0005c1cf40017091f0005c2374001708af0005c1fbc001707ed0005c1fa4001700970005c127c001701f70005c192c001700090005c13cc001704d10005c13c4001704f50005c1474001705d10005c17dc0017054b0005c1954001702890005c08240017007b0005c00c4001707ad0005c1ed4001705ed0005c17340017008d0005c0314132d0009814380026115a0009839e80026090a00098140800260c220009831780026054e0009815280026037a00098281800260a120009848f8002611ba0009845780026012e0009825780026093a0009824f800260a3e00098307800260ec600098366800260a8a00098460800260d620009835d800260c6a0009818a800260d3a0009803c80026011e000983bd8002612be0009837780026052609608000c255c000300970000c0a1c000304af0000c12b4000308a90000c12640003049d0000c127c000302810000c267c000305170000c0004001304ff0004c14f4001306430004c12040013067b0004c19cc001300090005c09b40017082f0005c20cc001707990005c1f54001708370005c20d40017000b0007c01dc001f000f000fc007c007b003d0023c18c4008f02a70023c0a94008f057d0023c06fc008f00730023c183c008f025d0023c1ca4008f00cf0483400f60a7a003d828b800f60a2a003d80fc800f6007a0047843c8011e10ee004780ec8011e0b0e004780f58011e0a46004781a98011e071e0047843f8011e10ba004783fd8011e04d2004780b68011e09be014c801ec07e4007b0551001ec153c007b053d001ec14e4007b0517001ec0b4c007b02c7001ec1614007b038f001ec07ac007b0157001ec17d4007b020f001ec1fe4007b07af001ec2424007b05af02d04007e0a7a001f83338007e0d52001f832c8007e0a2e001f82c48007e003e003d8318800f6054e003d800c800f60a4a003d8290800f60d9e003d80ef8167a001f057f0007c1a24001f05390007c14dc001f05170007c126c001f049f0007c0a04001f01f70007c0e8c001f035b0007c192c001f064d0007c165c001f01570007c1a3c001f04870007c120c001f08b30007c195c001f06cd0007c2454001f00190007c18c4001f000f001ec1614007b0297001ec014c007b05f5001ec225c007b07af04bc40066054e0019815280066037e00198039818d2001705510005c153c0017053d0005c14e4001705170005c14540017062f0005c0a9c001702a50005c16dc001705250005c14a4001701bf0005c112c001703a10005c0c4c0017060f0005c18a40017007d0005c04fc001705f50005c1fe4001707af0005c16bc0b410009829e800260a2e0009804b80026095e0009825680026093a0009824f800260012000b80178002e0032000b803b8002e0146000b801e8002e0112000b84c68002e017e000b80058011e0c62004781538011e054a004782be8011e037e004780398011e0c1e0047812e81ca20017003d0005c025c001700090005c00bc001700190005c028c001700770005c02240017098d0005c031c0017000b0023c09ac008f053d0023c1264008f04ff0023c190c008f04810023c19ec008f06730023c199c008f06a90023c1964008f05510023c153c008f05170023c0a1c008f04af0023c127c008f02810023c07e4008f0047003ac1da400eb091b003ac1c1400eb0609003ac025400eb029d003ac1b3400eb0879003ac195c00eb0909003ac1a9c00eb05a1003ac204c0cc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x30d0029c031c00a708e1031e4011e01120047803b8011e0fd6004783c98011e05460047804b8011e05020047801d8011e008e005382328014e10a6005380628014e0de600368023c0224008f05450023c1504008f00770023c1ed4008f09610023c11a4008f09790023c0a4c008f00a104c7400ee012e003b83b6800ee1132003b8057800ee0526003b84b0800ea007b0077001ec025c007b0281001ec0e9c007b076d001ec02bc007b06f7001ec1da4007b0293001ec25840079001f803b8007e012e001f80238007e0eae001f80438007e074e001f800f8014e040600788023c01dc008f07eb0023c1e4c008f07ef0023c1fb4008f07e90023c0a8c008f00970023c0a1c008f02810023c011c00a7) (ReplayFast.packedGroup 2 0x3f07eb000fc1e4c003f07ef000fc1fb4003f07e9000fc0a8c003f001f001ec0224007b003d0029c237c00a700470029c09a400a700330029c05dc00a705fb0029c072c00a701d10029c080c00a704310029c19e400a704430029c01d400a7066d0029c017400a7))))
def a8 : List (Nat × Nat) := [(0,0x400138056026808803a00c), (4,0x2e815f81c80dc06b03501600a004901840b604e026808003a00c), (5,0x3901ac09c02b013809a022010007803a00c), (7,0x2e803f81f80f007203581a80b005002480bc05c02d813809a00c), (12,0x5540e3835c09e004), (15,0x1c5cc9410107983801b80d6067832414409c049016c09e04d010007803a00c), (29,0x3cc1b80bc05c027010006102d814009e04d010007403400c), (35,0xe2e10107983801b809c038816c09e04d010007403400c), (60,0x4041fc0f307002700e006002f01700b604f025008003a00c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a70005c003c0017060b036a40026093600098454800260c9200098241800260d0e0009824080026093a00098345800260c7600098000800260fd6000983f4800260546000984ab80026012e0009825680026001600098017800260012003b803b800ee0146003b801d800f609e6003d8266800f609a2003d827a800f60a3a003d835f800f6007a007983d8801e60fc2007983f3801e60b82007983f9801e600ca0079803c801ee0112007b84c6801ee01a6007b805f801ee1326007b80c0801ee053a01b0803cc028c00f3002f003cc0d3c00f3098b003cc214c006d003d8256800f6093a003d831d800f60076003d828e800f60d7e003d827a800f609a2003d8266800f609e6003d8051800f600ee003d8017800f60fd6003d83f4800f60546003d804b800f6007a00798044801e6131a0079805f801e6018a00798020801e60c9a007984a4801e606920079835b801e60e76007982e0801e601a200798032801e6132600798122806c2008300890020c025c008309210020400f600ee003d8017800f6012e003d8143800f6007a007982e0801e600ca0079803a801e6010e00b4803ac147400eb04f5003ac13cc00eb07eb003ac1fa400eb0347003ac0d0400eb07df003ac06c400eb01b5003ac15740ad9003d804b800f60f5a003d83da800f6068e003d81a7800f6010e0982801dc028c00770077001dc00bc00770287001dc22bc00770281001dc1844007707ef001dc025c0077051f001dc150400770545001dc00ec007b07b1001ec1f84007b07e7001ec00f400eb0089003ac263400eb00bf003ac031c00eb00c5003ac103400eb069f003ac11fc00eb069d003ac02a400eb06b9003ac0cb400eb0047003ac15f40c610047830d8011e0ee608e0801ec0a1c007b0477001ec11ec007b0853001ec03fc007b0705001b400ee00ee003b83f5800ee0f26003b8151800ee012e003b8143800ee0502003b80fb800ee008e003b801e800ee010e003a801ec01e4007b07ad022d40026001600098135800261152000984ab80026050e000984578002609360009832480026050200098308800260002000983c9800260fde000983f68002605460009804b80026095a0009824e80026093e0009831780026115a0009815380026054a0009846e8002612760009848f800260e7a00098284800260a0a0009828180026037a0009832380026090a00098341800260c6e0009833b800260cda0009832f800260d4e0009832b80026007a000983258002600120075804d801d609a200758277801d609e20075828e801d60ba2007580b2801d60d7e00758361801d60caa00758199801d60d620075803d801d6097a0075825f801d6097600758029801d60bda00758046801d612b6007582c8801d6018a00758096801d60b9a00758430801d60f6a05c08029c026c00a702a30029c1eb400a707df0029c1f8c00a706a10029c1a7c00a706510029c1fcc00a700ff0029c024c0bdd003d83d8800f61216001f814480812001302870004c22b40013073d0004c025c001302810004c07dc0013000903254002e1152000b84ab8002e050e000b84578002e0936000b83248002e0906000b83438002e0902000b833d8002e0ce6000b83338002e0d52000b832c8002e093a000b83458002e0c76000b80008002e0fde000b83f48002e095a000b80058007e003e003d83d8800f60fc2003d83f3800f6007a0053828e8014e0b96005382e08014e0b9a005383188014e1276005383638014e01120053806280172007b07e7001ec1ec4007b0287001ec22bc007b0281001ec1844007b07ef001ec1fb4007b02a3001ec025c007b04af001ec12b4007b049b001ec1274007b049f001ec147c007b0541001ec1514007b003d0029c18c400a702a70029c0a9400a7057d0029c247400a705090029c140c00a701bd0029c01cc00a706cd0029c183c00a706570029c097400a708c10029c1a9c00a707290029c1b3c00a7065f0029c19b400a706770029c18dc00a706830029c18e400a7073d0029c121400a708fd0029c25e400a707970483400f60a8a003d82a0800f60fce003d83f0800f60f62003d803b800f60502003d8308800f60fde003d83f4800f6012e003d830d800f6007a005384bc8014e01120053804b8014e0fd2005383f78014e00ee005383d88014e0fc2005383f38014e007a005382b28014e0a8a005382a08014e0ac6005383f58014e0546005381438014e050200538029801d611be007580fe801d61216007580bb801d60a0a00758134801d600ea007f8063801fe018a007f8206801fe08fe007f8032801fe0882007f80d9801fe1296007f80c3801fe045601d4803ac0a0400eb06f3003ac225c00eb0841001b4014e0786005381e08014e018a005c801ec0a1c007b047b001ec11dc007b03b7001ec0284007b00ff001ec214c007b08df001ec07f4007b0177001ec09a4007b0705001b4007e0016001f824d8007e1152001f83248007e0906001f83438007e0902001f824e8007e0d16001f831d8007e12ae001f81438007e115e001f81408007e0c22001f80008007e0fde001f83f48007e012e001f82578007e095a001f824c8007e093e001f800f800f609e6003d8278800f60a3a003d82e5800f60b8a003d82e8800f60bee003d835f800f60c62003d8144800f60412003d8496800f6054e003d8152800f61276003d82be800f60f6a003d8326800f60d86003d83aa800f60d3e003d8043800f600620982800fc0a1c003f0097000fc0a04003f01f7000fc22bc003f067b000fc19cc003f0667000fc1aa4003f0659000fc1fac003f0793000fc1fbc003f07ed000fc1fa4003f02a3000fc12bc003f049b000fc127c003f051f000fc007c007b0631001ec0a9c007b02a5001ec2474007b0509001ec140c007b01bd001ec1b34007b060f001ec195c007b08c1001ec1a9c007b06cf001ec197c007b008b001ec19b4007b0677001ec18dc007b0683001ec18e4007b073d001ec192c007b003b001ec09a4007b0033001ec17ec0cf1) (ReplayFast.packedGroup 3 0x793001dc1fbc007707ed001dc0edc00770327001dc0d8c007701db001dc04dc007701f1001dc052c0077090b001dc05c402c5000f84548003e0502000f83088003e0936000f824f8003e074e000f83258003e0636000f81af8003e0d26000f809b8003e0c72000f83418003e0c6e000f833b8003e0cda000f832f8003e0d4e000f832b8003e0d9a000f848e8003e0c62000f846f8003e0c32014a8005c0a1c001708af0005c0a04001706110005c1e4c001707ef0005c1fb40017062f0005c22b4001702a70005c23740017073d0005c1424001705050005c140c001706470005c192c0017090b0005c1a0c001707b10005c1f84001707e70005c0a24001706370005c19dc0017066d0005c197c0017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf83458003e0c76000f84548003e115e000f81408003e0c22000f83f78003e0fda000f81518003e0a3e000f82a08003e0a8a000f8007800ee0f62003b83f0800ee0fce003b801d800f60112003d84bc800f6120e003d844b800f6018e003d8062800f6081a003d834f800f6065a003d8023800f60d3a003d8318800f60afa06b8801dc1f9c0077) (ReplayFast.packedGroup 0 0x3e093a))))
def a9 : List (Nat × Nat) := [(4,0xe406b02700ac04d011008003a00c), (5,0xd6010107203581a809c03001700b604e026808803000c), (7,0x4041c80da06b027012406002e015809e04d02500c004401e00c004802000c), (15,0x1fc0df06d035819c09e), (32,0xe004e02000e206102d813c09a022010007c03a00c), (35,0x3901c20d4067832415a0a20500248122010), (41,0x1dac2020f107001b80c205c02d808003e019), (58,0x8083f81c00da04981c00c003a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x798027800da00ab03ad002ac0e3c0869004f81438013e0142004f807f81c12007b03ab001ec11b4007b038f001ec01940865000b81408002e0c22000b84d38002e0c5e000b803b8002e0a2a000b83f58002e0fda000b83f48002e0546000b804b8002e050e000b824e8002e0132000b80438002e0eda000b80968002e015e000b837b8002e0ed2000b81498002e0016003d827d800f609fa003d82b5800f6007a004f814f8013e108e004f83ef8013e07ce004f81ed8013e00f2004f8134806d2007b04fd001ec13ec007b0547001ec15b4007b01b3001ec0f2c007b00c901ee4002e012e000b81518002e0502000b83088002e134e000b83178002e010e000b83b68002e015e000b83b48002e00ee000b837b8002e025a000b804c8002e0c62000b828b8002e0a2a000b83f78002e007a000b80278002e0016005584c1801560192005581348015609660055801d80156077a005581cc801560702005584e380156071a005582d1801560c4207828027c00f4009f02810027c1844009f09a70027c18bc009f00870027c025c009f00770027c0a8c009f076d0027c1bdc009f02930027c02bc009f07690027c0474009f00b70027c02cc009f012d0027c0264009f06310027c145c009f05150027c1fac009f07ed0027c1fa4009f04ad0027c126c009f049d0027c1f8c009f061d0027c1764009f022f0027c0a3c009f02110027c0854009f054b0027c0a44009f007f0027c214c009f09830027c0324009f02690027c12cc009f003b0027c044c009f07470027c197c009f066d0027c19dc009f06370027c1a0c009f06390027c1a24009f063b0027c013c00ab09c7002ac01540123008f0048c12140123068f0048c120c012306870048c12040123067b0048c19d40123062100424023e0d7e008f839d8023e0b86008f84408023e0d32008f80768023e0ca206c28042c197c010b06730042c19d4010b07830330401560fda005583f480156070e005581bd801560c42005580c58068a009f06970027c1b04009f02910027c1a84009f06a50027c0e14009f03790027c0e7c009f06c30027c03ac009f018f0027c0674009f07a50027c1d2c009f03910027c06d4009f026f0027c09dc009f01a50027c0e4c009f00f10027c013c00ab0593002ac207400a9007f828a801fe0502007f8308801fe134e007f8318801fe0c3a007f8317801fe010e007f804b801fe00ee007f8151801fe0eda007f837b801fe0526007f83f6801fe0bb2007f8117801fe0422007f82a5801fe0fc6007f801e801fe015e007f83b4801fe025a007f804c801fe0a2e007f83f7801fe0fd2007f8257801fe095a007f824d801fe093a007f824f801fe0d3e007f8361801fe0d32007f8242801fe0d1e007f8241801fe0d0e007f8240801fe0cf6007f8339801fe0cce007f803d801fe00f2007f8134801fe0062007f8259801fe0076007f83a3801fe0ea6007f81e4801fe0cbe007f8319801fe138e007f833a801fe0c420598803dc0f1400f7038f0222400f6012e003d8151800f60502003d8308800f6134e003d8317800f6010e003d83b6800f6015e003d83b4800f600ee003d837b800f6025a003d804c800f60c62003d828b800f60a2a003d83f7800f60fda003d83f4800f6095e003d8256800f60936003d824e800f6093e003d814f800f6108e003d83ef800f60d8e003d834c800f6090a003d8347800f60906003d8343800f60902003d833d800f60ce6003d8333800f6007a007b803c801ee04d2007b8018801ee0966007b801d801ee0ea6007b81de801ee0c4e007b8319801ee138e007b81c6801ee0b46007b83108272200f30293003cc1da400f304ad003cc00dc00f309a1003cc206c00f30857003cc131400f300cb003cc043c00f30723003cc25ac0f11003d81dc800f6071e043c8007c0a04001f06110007c269c001f06310007c145c001f05150007c1fac001f07ef0007c1fb4001f07e90007c0a8c001f00970007c0a1c001f04ad0007c126c001f049d0007c0a84001f07ad0007c1ed4001f02010007c1b1c001f06990007c003c007b064d001ec0f84007b03a5001ec117c007b0689001ec16e4007b038f001ec237c007b003b001ec214c007b0639001ec10bc007b05f5001ec09a4007b0683001ec1da4007b0105001ec14ac007b016d001ec18dc007b0115001ec219c007b04df001ec13ac007b0677001ec0444007b024b001ec1554007b066d001ec0324007b019b031e4003e0f6a000f83d68003e0502000f83088003e134e000f83178003e00ee000f83f58003e0fda000f81518003e012e000f80438003e0eda000f837b8003e0526000f8007800f607d2003d82b5800f6019203ce8007c025c001f02a30007c0a04001f06110007c269c001f062f0007c021c001f076d0007c02bc001f07690007c01dc001f06f70007c126c001f049d0007c12b4001f05150007c1eb4001f06c70007c1a64001f04850007c1a3c001f04830007c1a1c001f04810007c1ed4001f06310007c145c001f07ef0007c002c001f09830007c0304001f00c90007c09a4001f003b0007c1d1c001f000f001ec197c007b06b3001ec19b4007b063b001ec19dc007b0689001ec18dc007b06390341400ee0fde003b83f4800ee11be08ca8007c1eb4001f07eb0007c1fa4001f06270007c0e04001f018f0007c091c035d000b81dd8002e071e043e8004c22a4001302810004c1844001300010004c1fbc001307e90004c0a8c001309570004c025c001302870004c12bc001304ad0004c126c001304990004c12740013049f0004c1a2c001306490004c22bc001300090005c20c4001708330005c1e64001707d50005c20dc001708350005c002c001f00770007c003c007704f3001dc13c40077051d001dc172c007705c5001dc1744007705f7001dc1afc00770631001dc0a2400770999001dc0a9c007702a5001dc24ec0077057d001dc0824007705c1001dc1b0c00770755001dc1f84007707e7001dc1a7c00770031001dc1b1c007700ff001dc1c2c0ae9) (ReplayFast.packedGroup 3 0x9180b680246038a06b2803fc025c00ff07ef003fc0a0400ff0611003fc269c00ff062f003fc18c400ff0077003fc003c00ff000b003fc1f7c00ff003d003fc214c00ff0515003fc176400ff07e3003fc126c00ff064b003fc1a3c00ff0483003fc1a1c00ff0481003fc19ec00ff0673003fc199c00ff0517003fc1fac00ff07ed003fc1fa400ff02a3003fc0a1c00ff04af003fc127c00ff0055003fc028400ff00ff003fc189400ff0079003fc09a400ff0031003fc00ec00ff0747003fc0ea400ff0395003fc0df400ff0753003fc18cc00ff018d003fc06bc00ff056d003fc155400ff055b003fc22ec00ff077d003fc0dcc00ff09c7003fc1f3c00ff07a3003fc1e9400ff012b03d5401e610a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f8317801fe0c62007f803b801fe001e007f8005801fe0fbe007f801e801fe0a2a007f82ec801fe0c3a007f824e801fe0c9e007f80dc801fe0a2e007f8143801fe095a007f803f8024604f600918019802460ed20091803280246020a009183c2802460e0a009181d6802460d42009180608024605120091846f802460076009183618024603aa) (ReplayFast.packedGroup 0 0x1fe012e007f83f7801fe0502007f8308801fe134e))))
def a10 : List (Nat × Nat) := [(4,0x720358138056026808803a00c), (5,0x4041fc0e406b8350138070030816c09a022010007803a00c), (7,0x4041fe0e4070035c1a809c038016c09a022010007803a00c), (29,0x101079035019e0a204f826812401e), (30,0xfe07e03801ae0cf05102800f806002e016c09e04a010007803a00c), (39,0x8e81fc0fa05c02d813c09401a), (42,0x1fc0e006b833c1440a003f018007401e), (60,0x2700fe07d02e016c09e04a010007403400c), (61,0x1f80f806b833c1440a003e01e007401e), (63,0x10107883901c00d706a028813807002d814009a022010007803a00c), (66,0x1888ba20ee05d823805c02c), (71,0x38185f81fc0f807903900fe07a03901a80c805e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8041800f6007a0055813d80156006600558032801560f0a005581d680156052600558063801560076005582018015602da0055826f8015609d6019a801ec126c007b000b001ec00c4007b000f001ec192c007b068f001ec120c007b0687001ec1204007b0281001ec1844007b09a7001ec18bc007b0089001ec020c007b0297001ec01dc007b0631001ec12b4007b0515001ec1afc007b0517001ec1fac007b07ef001ec1fb4007b07e9001ec0a8c007b0097001ec1274007b0055001ec0244007b00a1001ec0174007b00d3001ec18dc007b0293001ec02fc007b00c7001ec0314007b0683001ec00f400ff0639003fc211c00ff0689003fc193400ff0699003fc1adc00ff073b003fc1b0c00ff0651003fc03b400ff008b003fc261c00ff012f003fc232400ff07cb003fc1e5c00ff092f003fc01fc0157038f033c4022e052e008b80938022e01c2008b84b58022e103a08c88007c0a04001f06110007c269c001f062f0007c0224001f00770007c1fac001f07e90007c0a8c001f00970007c0264001f076d0007c02bc001f06f70007c1da4001f02930007c031c001f00c50007c003c011704fb0045c13f4011709a90045c06cc011701b50045c0a740117026904d04003e0502000f83088003e134e000f83178003e0112000f804b8003e00ee000f81518003e0eda000f837b8003e018a000f805f8003e015e000f83b48003e01d2000f80968003e0132000f814b8003e0c62000f828a8003e0fde000f82568003e0936000f824e8003e001e008b834f8022e0d86008b8045802ae01a600ab8048802ae130e00ab831b802ae0d0600ab831c802ae0d1200ab831d802ae0e9600ab825c802ae01b600ab8420802ae103a00ab801b802ae096601208048c19dc012306410048c19b40123038f0048c197c0e8d008b81e48022e071e04488007c0a04001f06110007c269c001f062f0007c0224001f00970007c01dc001f02a30007c1db4001f06f70007c031c001f00bf0007c0a4c001f00af0007c1da4001f00e90007c04b4001f00ab0007c0264001f06310007c12b4001f05150007c1afc001f05170007c1fac001f07ef0007c1fb4001f07e90007c12bc001f049b0007c1274001f08470007c003c011702690045c12cc0117003b0045c1d1c0117065f0045c19b4011706770045c18dc011706830045c18e4011706890045c18ec0117008b0048c034c012308810048c023c012309890048c12140123007f0048c1a3c012304810048c120c0d0d008b83508022e070a008b81cf8022e0d86008b83598022e031e008b8122806ba001f08470007c0a04001f06110007c269c001f062f0007c0224001f00970007c01dc001f02a30007c1db4001f06f70007c0314001f00c70007c02fc001f02930007c02bc001f07690007c03a4001f012d0007c02ac001f00990007c0a5c001f06310007c12b4001f05150007c1afc001f05170007c1fac001f07ef0007c1fb4001f07e90007c0a1c001f04af0007c126c001f049d0007c00dc001f08410007c003c011700d30045c21ac011700db0045c2624011704b90045c1cec011704850045c1a3c011704830045c1a1c011704810045c01fc0117038f0045c00ec011706790045c05b40117066d0045c137c011704eb0045c066c0c79007f833d801fe0ce6007f8140801fe0c22007f83a3801fe0c4e007f8330801fe06ce007f830c801fe0ee608e08007c1da4001f000f003fc111c00ff038f01e3400c6050200318308800c6134e00318317800c6001600318044800c600ee00318318800c60546003183da800c60062007f803d801fe07c6003c803dc025c00f70281003dc214c00f700c5003dc1be400f706f3003dc044400f704b3001b400f60a2e003d828a800f60fd6003d83f7800f60fda003d804b800f6050e003d81d5800f6071e003d801d800f60866003d8134800f602da003d83c2800f609be003d8275800f60526003d8063800f6033604008018c1ed4006302810018c1844006309a70018c18bc006300890018c01dc006307eb0018c1fb4006302a30018c025c0063076d0018c1bdc006302930018c031c006300c50018c00c4007b056b01e8400c609360031824e800c6095a0031828a800c60f6a00318140800c60c22003184d3800c60c5e00318044800c6012e0031803b800c60546003183b6800c60dee00318062800c60d3e00318361800c60d3200318242800c60d1e00318241800c60d0e00318240800c60cf600318339800c60cce00318063800c6017e00318057800c60ed200318074800c60156003183db800c6054200318318800c60a2e003183f7800c6095e0031824f800c600f600318007800c604d20031801d800c6070600318356800c60ea60031832b800c6005600318458800c60c32003183b982382001f07690007c0264001f02970007c12b4001f00370007c2684001f08410007c1e24001f07270007c03441191000b81408002e0c22000b84d38002e0c5e000b803b8002e0a2a000b83f58002e0fd2000b804b8002e050e000b80078002e001600318018800f60a8e003d827d800f609fa003d81f0800f607ca003d83ef800f600ca003d82b6800f6036603d88018c003c0063000b0018c0a04006306110018c269c0063062f0018c01dc006306310018c1fbc006300970018c00c4007b0461001ec0e94007b0065001ec0e3c085d0031824d800c6001e00318005800c60c9600318347800c6090600318343800c609020031833d800c60ce600318333800c6050200318308800c6134e00318317800c600ee00318318800c60a2e0031828a800c60fde003183f6800c60fd20031804b800c6095e0031824f800c60fbe003182ec800c6007a00318429800c600fe00318252800c60e6a003183ab800c6011600318048800c604d200318018802ce006600b38259802ce007600b3802a802ce072a00b383a9802ce05a200b3847a802ce0c6600b383b9802ce0f9e00b384e480e22012308530048c0a1c012300370048c01e4012307050048c041400a9) (ReplayFast.packedGroup 3 0x5b90018c00c4007b0089001ec2634007b0041001ec01ec007b00bf001ec193c007b0949001ec1a7c007b0689001ec1b0c007b0639001ec1d2c007b0683001ec18dc007b0677001ec251c007b07cb001ec005c11a100318051800c6005e00318135800c600ee0031804b800c6050e00318256800c6093a00318363800c6001e00318327800c608be00318429800c6006e00318025800c60e0a003183ba800c6020a00318081800c6083600318217800c60d6600318310800c6032201a28007c025c001f00870007c24840169000b81408002e0c22000b84d38002e0c5e000b803b8002e0c62000b828b8002e0a2a000b83f58002e0fda000b804b8002e050e000b80058003e0112000f80188003e001e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d834c800f60c9a003d8344800f60c72003d8341800f60c6e003d833b800f60cda003d832f800f60d4e003d832b800f60d9a003d8304800f601f2003d801f800f6020e003d8094800f612d6074a8018c028c0063002f0018c09ac006300770018c1fb4006307e90018c0a8c006300970018c12b40063049b0018c1274006307ad0018c1ed40063) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d8327800f60146003d8017800f604d6003d803b800f6012e003d8257800f6095a003d824d800f6093e003d8423800f60fbe003d8230800f60d8e003d822e800f60fe6) (ReplayFast.packedGroup 0 0xf6093a003d8151800f6001e))))))
def a11 : List (Nat × Nat) := [(5,0x10107203801ae0d404e016c09a022010007803a00c), (7,0xe004e02000e006102d813c09a022010007c03a00c), (24,0x2020ff07903901c00d4067828813809202d813c09a022010007c03a00c), (30,0x4041fc0fd07903901c00d4051027012407002d813c09a022010007c03a00c), (61,0x7e027010007d038816c0a004d025008003a00c), (69,0x23a0fe04001fc0f2071037019c0bc050), (72,0x324035c19e0a205000e804401e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x573003fc1e1400ff08fb003fc1de407f90055824f80156095e0055824c8015609fe005583218015609020055833d801560ce60055833380156007a005582db801560c5e005580448015600ee00558256801560a760055835f801560a7a0055829c801560a6e005583f780156012e0055824d8015605020055804c8015611420055809680156015e0055837b801560ed20055805f80156018a00558048801560c6e005582bb8015609060055834780156090a00558243801560ae60055835c801560d8600558068801560d3e005583da80156108e00558350801560ca2005580768261a004700110011c127c004704af0011c1264004704ff0011c190c004704810011c19ec004706730011c199c0047003d0011c16dc0047062f0011c01dc0047053d0011c1fbc004702a30011c025c004707ad0011c1f7c004707e30011c008c00ab03a3002ac116400ab038f002ac01940859003d828b800f60a7a003d8318800f6054e003d8152800f60a4a003d8294800f6037e003d8307800f60062003d81d0800f60ea600188018c1fbc006307e90018c05e4006304e502fa4008e095a0023829d8008e0d7e0023829e8008e0a720023829b8008e012e0023824d8008e0b6e002383178008e00ee002380438008e0132002382c88008e025a002380578008e0ed2002380488008e0c6e002382bb8008e0906002383478008e090a002382438008e0ae6002383618008e0d42002383288008e12be0023835c8008e0b86002380768261a0023057f0008c14f40023053b0008c14e4002305370008c1fbc002307e90008c0a8c002300970008c0a1c002304ad0008c166c0023073d0008c173c0023099d0008c0d14002304850008c172c0023009b0008c121c0023002f0008c15cc002300370008c1b0c002300af0008c0454002300a70008c12940023008d0008c1624002307ad0008c1f7c0023096702e0400260002000983f7800260fda000983f4800260546000984ab80026012e0009814380026115200098140800260c2200098004800460a2a0011828b80046134e00118317800460c620011803b80046001a00118005800461066001183cc800460faa0011841b80046106a00118018800460022002380448008e0046003d82cb800f6071e003d846f800f60076003d82fa800f604d2003d80b6800f602ae003d826f800f6058a003d830c80532006307ef0018c1fb40063036b0018c0b94006303570018c1864006301430018c04dc02950011824d8004605020011800680046106a00118325800460d1e00118241800460d0e00118240800460cf600118339800460cce0011841b800460faa001183cc800460c22001184d3800460c62001180dc800460a2e0011828a800460fde0011824f8004600220031830e800c60bb2003184b7800c60e5600318398800c6071e0031846f800c60076003180ea800c604d200318276805b2002307ef0008c1fb4002303a50008c0c640023035d0008c237c002306190008c04dc0295000d830880036134e000d83188003603ce000d80fc800360c36090a8005c255c001708a90005c0a04001706110005c0024001709a70005c18bc001700770005c0004001702a30005c025c0017000b0006c00bc001b00a30006c0034002300110018c02240063098d0018c0104006302930018c031c006300c504d940046005e0011803b8004605460011804b80046001e001181f0800460f5a001183ef8004607ca0011803c80f8a001b08a90006c0a04001b06110006c0024001b09a70006c18bc001b09570006c0004001b000b0006c028c001b002f0006c09ac001b00770006c18c4001b05170006c1454001b07ef0006c0a8c001b00970006c12bc001b049b0006c127c001b00310006c00f4001b00890006c2634001b00410006c031c001b064b0006c1a3c001b04830006c1a1c001b04810006c19ec001b06730006c199c001b06a90006c1964001b00110006c246c001b00650006c0984001b000d002ac025400ab0403002ac186411c1001184548004612ae001180008004600120011828a800460a2e00118140800460c22001184d3800460c5e001183188004600160011801e80046012e001180178004601120011803b800460146001184c680046018e0011805f80046052600118151800460082001180188004604d6001180dc800460fd6001183f7800460fda001183f480046050e0011825780046095a0011824c80046093a0011824f8004600aa001183f9800460152001180698004603020011814e8004600ba0011803f800460106001180d78004604e2001180c680046031e00118307800460a960011812c80046051a00118390800460e52001182508004600220081837580202015706190055c1dcc11c1008380b78020e09be008382758066a00ff0611003fc017400ff02ef003fc186400ff0773003fc053400ff08cd003fc138400ff04df00d740176060e005d81fa801760c32005d83b98238200ab0097002ac00bc00ab0281002ac184400ab09a7002ac18bc00ab0089002ac01dc00ab00a3002ac263400ab00c7002ac18c400ab0517002ac065400ab0403002ac098c00ab0619002ac1dcc11c1003d8018800f60146003d8017800f604d6003d803b800f60fda003d83f4800f60546003d804b800f6050e003d8256800f6093a003d8007800f60c9e003d801e8015610a60055803c80156006e005583508015608c200558025801560e0a00558361801560bb2005583ba8015602060055820e801560d6600558310801560346005580828015603220434801ec00f400ab049d002ac0a8c00ab000f002ac193c00ab00a3002ac00bc00ab026b002ac01dc00ab0097002ac12bc00ab04ad002ac126c00ab049f002ac117c00ab046d002ac1a7c00ab07e3002ac1fcc00ab06c3002ac11ac00ab0699002ac193400ab0689002ac18e400ab0683002ac18dc00ab0677002ac19b400ab065f002ac1a9c00ab0657002ac1b3400ab0609002ac03e400ab003f002ac041c00ab0129002ac25ac0e95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x57f0007c1a24001f04990007c13fc001f06850007c1544001f054f0007c14ec001f05390007c14dc001f07eb0007c1fb4001f02a30007c025c001f02870007c12bc001f04ad0007c126c001f049f0007c0a04001f01f70007c0044001f05170007c008c001f002f0007c003c0097064b0025c19340097068f0025c121c009704830025c0164009705730025c22cc009700770025c028c009706c30025c195c009706cd0025c1824009700f90025c0a74009700410025c1624009700890025c2634009700c50025c226c08ad004183d6801060fbe004183508010600f2069e8007c00bc001f026b0007c145c001f053d0007c025c001f04af0007c127c001f009b0007c003c0083062f0020c0a9c008302a50020c16dc008301bf0020c19140083060f0020c15dc008308b30020c0974008306370020c195c008306770020c1b340083066d0020c163c0083057b0020c12340083048b0020c215c008300430020c012c006d000f80208003a004700110011c145c004704990011c13fc004706430011c12040047067b0011c19cc004706670011c15fc004706890011c154c0047053d0011c14ec004705390011c14dc004707eb0011c1fbc004707ed0011c025c004702870011c12bc004704ad0011c127c0047003d0011c16dc0047062f0011c01dc00470023002ac162400ab0089002ac015400ff03a3003fc193400ff038f003fc00ec00ff0487003fc10b400ff0269003fc05b400ff04df003fc13ac00ff) (ReplayFast.packedGroup 0 0x1f))))
def a12 : List (Nat × Nat) := [(4,0x390138056026808803a00c), (5,0xe407002700ac04d011008003a00c), (6,0x8083901c20da06b835019809c), (7,0x4041ca0e006a02700b604d011008003a00c), (24,0x2020de04f825811601e), (30,0x5d208083941ae0ce0110078024004), (32,0x3b584041e209c02e016c09e04a010007403400c), (46,0xe4070035019e0c905d028814009203000e8058010), (85,0x1c80d4067832415a0a20500248122010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92b0046c22fc011b04850046c1a4c011b06390046c1a0c011b06370046c19dc011b066d0046c197c011b063d0046c1d1c011b08430046c202c0291008780438183a011308a90044c0a04011306110044c18c4011302a70044c140c011305090044c247c011302a50044c126c0113049d0044c127c011305190044c1514011302990044c1a540113068d0044c22fc011308db0044c22b4011304850044c01cc011308fd0044c1c740113083d0044c0cdc0113080b00a44021e0a9600878043802260112008d836380236064a008d820380236027e008d840582382011309110044c20f4011308390044c22c4011306610044c1a9c0cad008783338021e0e8e008783568021e0cc20087832b8021e1162008784218021e1222008781da81b1a0097049b0025c22a4009706490025c120c009706870025c12040097067b0025c19cc009702810025c18440097049f0025c01ec009700830025c012c010f064b0043c1a4c010f068d0043c18e4010f05190043c1a0c010f00650043c18dc010f06770043c19b4010f065f0043c18f4010f06a70043c195c010f08b10043c202c0155008384548020e0502008383088020e09360083824e8020e0a360083828e8020e10e20083834a8020e0d1a0083831c8020e090a008383418020e0d320083831b8020e0cee008383368020e0c7a008380408020e069a06c6803dc22a400f7049b003dc127400f70543003dc151c00f70549003dc24ac00f708bf003dc121400f70619003dc1a4c00f70639003dc1a0c00f70637003dc19dc00f7066d003dc197c00f7063d003dc1d1c00f70843003dc202c00f7014300a64012e1152004b824d8012e093a004b8025801ee0a32007b82a0801ee0a8a007b834a801ee0d1a007b845f801ee0c72007b8242801ee0ee6007b8341801ee0eba007b831b801ee0d7a007b833b801ee1146007b8336801ee1016007b832f81d1a0097049b0025c22a4009706490025c120c009706870025c12040097067b0025c19cc009707590025c12740097063b0025c1a5c009702810025c18440097049f0025c012c00f70065003dc01ec010708090041c202c010708b10041c195c010706a70041c197c010706610041c19b4010706770041c18dc010706830041c18e4010705e90041c1214010706990041c0204010703250363402060bb20081802a80206118a008181088152a00f708df003dc22a400f7051f003dc126c00f70649003dc120c00f70687003dc120400f7067b003dc19cc00f70667003dc1aa400f70659003dc0a0400f70611003dc237400f7062f003dc127400f7049f003dc01dc00f7007b0040c1fc4010309550040c04b4010300810041c09fc010706010041c1b1c010706990041c1214010706930041c18e4010706830041c18dc010706770041c19b40107065f0041c18f4010706a70041c02ac0107065704584020611be008180ff802061196008182fa8020602d200818307802060c660081826b8020600fe0081830c8054200ff02bb0367401ee0d42007b8205801ee11d206c8803bc176400ef08a3003bc22c400ef0657003bc1a9c00ef0661003bc20e400ef0055003bc231400ef021102a5401960cce00658454801960502006583088019609360065824e80196093e006583a3801960d5a00658004801960cbe0065832b801961012006583368019611620065833b801960c32006583b980196029e0065831b801960a1e00658341801960c72006582f480196090a0065834c8019600aa006581da81b1a00ab05d9030f4012e1152004b828f8012e0936004b83248012e0906004b83438012e0902004b833d8012e0ce6004b81408012e0c22004b824f8012e0542004b82eb8012e0b72004b80078012e0ffa004b82d88012e04aa004b81298012e0a96004b82998012e0a6a004b811c8012e0376004b847b8012e0046004b81928012e0576004b816a8012e0e3a004b846f8012e101e004b812c8012e02e6003781338057a004706190011c1dcc03a9000f82dc8003e0bae000f81508003e0012000f846f8003e0f5e000f84658003e0a6a02548004c199c001307470004c1ab4001306610004c195c001300ab04584000611520001824c80006093e000184ab80006095e0001814380006012e00018000800260546000983f4800260fde000980048003e09fe000f829d8003e0a7a000f83218003e0902000f833d8003e0ce6000f83338003e001e0023840f8008e1066002383cc8008e0faa0023841b8008e106a002380088008e0a3e0023801e8008e0b6e002383178008e00ee00238011800de0f62003783f0800de0fce003782c4800de01120037801b8012e01a6004b80508012e112e004b84cd8012e018a004b821c8012e071e03b0801bc0ecc006f0361001bc1614006f0157042d4008e062e002381ad8008e0746002380a18008e02ae002382cb817d2001f05530007c153c001f053b0007c14e4001f05370007c1fac001f07ed0007c0a8c001f00970007c0a1c001f04ad0007c003c004707b10011c1f84004707e50011c1f9c004705890011c008c006f026b001bc00bc006f004b001bc147c006f0037002ac01dc00ab00a3002ac022400ab098d002ac01ec00ab00bf002ac031c00ab0473002ac1a7c00ab046f002ac101400ab07f3002ac019400ab06c3002ac067400ab0439002ac1ad400ab0187002ac25ac00ab041f002ac04a40ee90037804b800de0c5e003782db800de089e00378226800de10a600378062800de01fe0037801b80156022a09768025c025c0097099d0025c17040097034b0025c00dc009700c50025c03fc0097011504bb4008e001e002383f38008e0b12002383f08008e0f620023824c8008e09fe002383218008e09020023833d8008e0ce6002383338008e0a7a0023829d8008e0fde002383f48008e05460023804b8008e050e002382578008e093e002380088008e0a3e0023801e8008e0b6e002383178008e00ee002380448008e00f6002382398008e0762002380328008e071e04388008c172c0b9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2970043c19cc010f06670043c126c010f049d0043c127c010f07470043c1ab4010f00090043c197c010f06610043c195c010f08090043c1ff4010f066d0043c22c4010f06770043c1864010f07730043c18dc010f014f0043c1a0c010f05090043c04d4010f06390043c183c010f05e90043c070c010f064b0043c234c010f07770043c19d4010f05a303b34012e0936004b84548012e0c92004b82418012e0d0e004b82408012e0cf6004b83398012e0502004b83088012e093e004b80258021e0c62008781538021e054a0087849d8021e123e008782838021e0a12008782818021e037a008780448021e011a008782a58021e010e0097848982652011b08a90046c126c011b049d0046c151c011b) (ReplayFast.packedGroup 2 0x226115200898140802260c220089846e802260c5e0089814b802260ce60089824d80226093a0089832f802260cc200898336802260cee0089831b802260d060089831c802260bd200898316802260c960089804e802260eee0089833a802260b46008983ff80226105a07328043c22a4010f02810043c1844010f08dd0043c18bc010f))))
def a13 : List (Nat × Nat) := [(0,0x138056026808803a00c), (4,0xbf40e406a033c1920a2050027812402c0110078020004), (7,0x5fa08003fc1e40e406d835019e0c9051028012402c0110078020004), (8,0xe505f028012601e), (17,0x1dc0e406f035019e0ca0630288124091), (27,0x1ac0b604c025c124086), (37,0x8003901c00d604601c00b405602680b004402000f007402000a), (42,0x10007903c41d00e406a033c1600a2), (50,0x5fa08003c81c80cf051027812408c03801680ac04d016008803c010), (59,0x2fd04001e40f1072035019e0c9051028011c08c0160088020004), (61,0x72035819e0a304601680ac04d016008803c010), (63,0x1600aaa0f004902400e0010), (64,0x2000f207883901a80cf06482c015a0a2), (65,0x4001c80d6067828812607002d015809a02c), (67,0xc440f207203801b60cf051027812408c03881b00b805a02b014009a02c011008003c010), (68,0xc445d107f03c81c80e006f033c1440a004f82380e206c02e01680ac05002680b004001e), (70,0x3c81cc0e406b034014608c04401680ac04d016008803c010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x515005dc12740177049f005dc22f401770009005dc165c0177038f005dc237c01770077005dc02ec018300bd0060c02fc018300ab0060c0534018301510060c18f4018306610060c09d40183082b0060c2114018301370060c19b4018306a70060c19d4018306650060c19dc018306790060c1b54018307d10060c1e9c018306370060c2154018306830060c18e4018305e90060c18b40183064b0060c1fc4018309550060c02e40f5500bf8454802fe093600bf824e802fe093e00bf8458802fe0cae00bf8353802fe0cbe00bf8044802fe0cda00bf805b802fe0cee00bf834c802fe0c6e00bf8242802fe0d0600bf82f4818e2017b0517005ec237c017b0597005ec1454017b02a1005ec16e4017b07af005ec0954017b01d5005ec156c120900bb8454802ee050200bb8308802ee134e00bb8318802ee0a2e00bb824f802ee093600bb8289802ee0d2200bb8241802ee0d0e00bb8240802ee0cf600bb8339802ee001200bb846f802ee0b2e00bb845e802ee115600bb828a802ee093a00bb830c802ee039a00bb8458802ee0cae00bb8353802ee0cbe00bb8336802ee0cee00bb831b802ee0d0600bb831c802ee0bd200bb8242802ee0d3200bb805b802ee011200bb8150802ee0f5e00bb82fa802ee0a560252805bc0c940d8d004b84548012e0502004b83088012e0002004b80018012e000e004b80028012e0956004b82548012e04be004b824d8012e093e004b83248012e0906004b83438012e0902004b833d8012e0ce6004b83338012e00f6004b80438012e009600b78145802de011a00b7805b802ee0c3600bb8007802ee001200bb82a0802ee0a8a00bb80fe802ee11be00bb845f802ee041600bb828680542016f049f005bc126c016f08a9005bc1924016f0483005bc1a1c016f0481005bc19ec016f0673005bc199c016f007b005bc0234016f0281005bc1844016f0631005bc02d4016f02a7005bc0a94016f01db005bc1424016f01bd005bc025c0c1d008d83df802360f82008d8458802360d5a06568007c178c001f061b0007c147c001f028b0007c199c001f06a90007c1964001f02810007c1844001f049f0007c0024001f000f0046c082c011b020d0046c1cb4011b08df0046c1434011b01f10046c07bc011b05310046c21fc011b00770046c0544011b09690046c09fc011b07c70046c2004011b08b10046c132c011b06d70046c18cc011b06cf0046c01fc011b02c30046c0b04011b02bf0046c0ad4011b02b30046c214c011b07d70046c03bc011b01010046c15bc011b011904bb401ee1152007b8140801ee0c22007b82a1801ee0a92007b803d802360c62008d8153802360a12008d828180232009708a90025c0a04009706110025c0004009700030025c001c009700050025c097c0097049b0025c021c0097004b005bc1464016f0541005bc1514016f0695005bc22fc016f0639005bc1a0c016f0637005bc19dc016f066d005bc197c016f063d005bc1d1c016f0843005bc202c016f00ab005bc18c4016f02a7005bc1424016f050300a44021e11520087824d8021e093e008782668021e0a36008782688021e10e2008782e28021e0d2a0087831c8021e115a008783418021e0c6e0087833b8021e0cda0087832f8021e0d4e0087832b8021e11620087832a8021e1016008782e88021e0b7a008780a180532009700010025c097c009700050025c001c009700030025c012c010f02970043c126c010f08a90043c1924010f04830043c1a1c010f04810043c19ec010f06730043c0a04010f06110043c12ac010f04a70043c12a4010f049f0043c147c010f0087005bc18c4016f02a7005bc0a94016f091f005bc1424016f0503005bc06f4016f054b005bc183c016f01c7005bc02d4016f08c3005bc025c016f0809005bc202c016f014f005bc1d1c016f04e5005bc139c016f0141005bc197c016f0661005bc066c016f0675005bc19b4016f021d005bc1554016f0677005bc07d4016f0637005bc07cc016f0683005bc0a24016f0639005bc191c016f0777005bc192c0bd10097804b802de027e0150805ac22a4016b0281005ac1844016b0631005ac247c016b049b005ac1924016b0483005ac1a1c016b0481005ac19ec016b0673005ac199c016b06a9005ac1964016b049d005ac127c016b08b1005ac195c016b06a7005ac197c016b066d005ac19dc016b0637005ac1a0c016b0639005ac191c016b057d005ac2474016b090d005ac12c40d9d009783338025e0e8e009783568025e0cc20097832b8025e11620097842180522010f08a90043c147c010f02970043c126c010f06490043c120c010f06870043c1204010f067b0043c19cc010f02810043c1844010f049d0043c127c010f08dd0043c18bc010f0087004bc237c012f0097005ac201c016b0809005ac1ff4016b080b005ac203c016b08b1005ac195c016b06a7005ac197c016b0661005ac19b4016b0677005ac18dc016b0683005ac18e4016b05e9005ac192c016b009b005ac02d4016f01bb005bc168c016f01cd005bc073c016f08d3005bc1ddc0ce900b58454802d6093600b58336802d60cee00b5831b802d60d0600b5831c802d6050200b58308802d611ba00b58317802d60a3e00b5814b802d60c9200b58241802d60d0e00b58240802d60cf600b5824e802d6016600b58316802d6013a00b583bb802d6126206748059c14fc016708df0059c07fc016702a10059c094c016705e50059c08e4016705350059c0924016702410059c05cc016702210059c00dc0167019b0059c132c016705bb0059c09c40325009b84018026e1152009b81408026e0c22009b846e8026e0c5e009b814b8026e093a009b82a58026e116e009b83168026e12a6009b804e8026e12aa009b80698026e121a009b80968026e01d20924804bc021c012f08df004bc07fc012f0673004bc22a4012f0281004bc1844012f049f004bc003c012f0089004bc1a9c012f0657004bc22c4012f0619004bc0534012f0151004bc1fec012f0135004bc233c0c1d) (ReplayFast.packedGroup 3 0x67b0032c19cc00cb06670032c0a0400cb06110032c269c00cb06310032c06e400cb08ab0032c145c00cb05150032c127400cb049f0032c1d1c00cb06ad0032c01940187065f0061c195c018702970061c19b4018708b10061c19dc018707730061c1864018706370061c053c018706830061c04e4018706390061c19ac018705e90061c1e840187064b0061c200c018700c10061c18b4018709550061c034c018700e9006e403060a2e00c1828a80306054200c18100803060b7200c18129803060bca00c182ea8008a0177049b005dc22a401770513005dc1a4401770483005dc1a1c01770481005dc19ec01770673005dc0a0401770611005dc269c01770631005dc06e4017708ab005dc145c0177))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4830062c1a1c018b04810062c19ec018b08ab0062c145c018b049d0062c030c018b062d0062c254c018b009d0062c2554018b00d30062c1afc018b07770062c04b4018b00e90062c19d4018b09250062c24c40d6100c384828030e0bca00c382aa8030e0aba019a8032c126c00cb08a90032c144c00cb06910032c120c00cb06870032c120400cb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x49b0062c19b4018b06770062c18dc018b06830062c18e4018b05e90062c1214018b02810062c1844018b09a70062c18c4018b05150062c0204018b05130062c1a44018b) (ReplayFast.packedGroup 0 0x18b08030062c22a4018b))))))
def a14 : List (Nat × Nat) := [(7,0x5fa08003c81c80e106b035019e0a2050024811806c02e013405802200f007402000a), (37,0x4001c80d604e01680ac04d011008003c01d), (50,0x8003901c00d705f02c014409e04601b00b40560280134058022010007803a010), (61,0x3901ac0a304601680ac04d016008803c010), (67,0x35814409304601680ac04d011007802000a), (70,0x2e903841440a10110078020004), (75,0x5fa0680288140091046022c11002c0110078020004), (77,0x1b142000f207303901b60d606782f814407103601840b4056028013404001d), (89,0x2000ff07803b81ce0e406d835819e0cc05f02f01600ad051027c13009204601b005801e), (90,0x3901ac0ce051024812005a02b0134044010), (91,0xe820f207802400e0010), (93,0x2000e406b828814008c03601700b40560280134058022010007803a010), (94,0x10007f83901ae0d0067831814409f), (95,0x31103f81e40f007203801bc0cf051028013e09004701b00b805a02b014009a02c011008003c010), (96,0x2000ff072035c1a80cf06302f8144091), (97,0x2000ff07703901bc0d706782f81780b0056828811802c), (98,0x17e42000ee07203781ae0be05e02c015a0a204601c40d806102e01680ac05002680b004001d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf825b81cea01b708a9006dc0a0401b70611006dc237401b7062f006dc19ec01b70673006dc199c01b706a9006dc196401b7000f006dc20dc01b70001006dc001c01b70005006dc12ac01b704a7006dc12a401b7025f006dc126c01b7049d006dc127c01b708b1006dc195c01b706a7006dc197c01b70661006dc19b401b7007b006dc19dc01b70087006dc18dc01b70683006dc18e401b705e9006dc121401b70699006dc02dc01b70081006dc192c01b7061b006dc178c01b700d1006dc09cc01b700c5006dc18b401b708f9006dc179401b708b7006dc033401b70249006dc088401b7019b006dc09c401b704e700c9403460cea00d1849c803461262054a8062c005c018900cd82f280336116e00cd8299803360a9600cd80dd80752018f08a90063c0a04018f06110063c2374018f062f0063c003c018f08370063c0004018f00070063c0014018f04ab0063c129c018f04a90063c097c018f049b0063c127c018f00c70066c146c019b08710066c020c019b06950066c1a34019b02970066c18e4019b06830066c18dc019b06770066c19b4019b065f0066c1a9c019b06570066c22c4019b06190066c16fc019b014d0066c192c019b01450066c032c0b8d00c784548031e050200c783088031e11ba00c783178031e093600c783248031e090600c783438031e090200c7833d8031e001e00c7841b8031e000200c780038031e000a00c782558031e094e00c782548031e04be00c7824e8031e093e00c780328031e0cda00c7833b8031e0c6e00c783418031e0c7200c7834a8031e0bd200c7828c8031e090a00c7834c8031e018e00cd8055803360ee600cd830c80336114600cd80a880336029a00cd828680336105600cd833a80336019200cd8065803360c9600cd82f1821da0197009f03bb40326080e06c68063c1274018f08a90063c126c018f049f0063c0004018f00050063c001c018f02810063c1844018f00650063c19b4018f06770063c18dc018f06830063c18e4018f05e90063c1214018f06990063c1a54018f05190063c2374018f062f0063c1924018f04830063c1a1c018f04810063c19ec018f06730063c199c018f06a90063c1964018f000f0063c20dc018f04ab0063c129c018f04a90063c097c018f08b10063c195c018f06a70063c1984018f007b0063c02dc018f00810063c192c018f061b0063c178c018f059f0063c0834018f072d0063c1414018f052f0063c14b4018f00870063c0754018f02610063c1884018f06750063c0314018f062d0063c1794018f07fb00574031601aa00c583e6803160f9600c5813580316100a00c580528031601ba00c580718031601ca00c5801f80316111600c5824a81b3a015f06110057c1464015f007b0057c0a84015f05e50057c219c015f07f90057c1ecc015f029b0057c239c015f02210057c066c015f02710057c139c03250087824e8021e11520087824d8021e0cda0087833b8021e0c6e008783418021e0c72008782f48021e090a0087834c8021e016e008781408021e0c220087846e8021e0c5e008781358021e093e0087814a8021e0b72008782d18021e0c5a0087833a8021e0fe6008784028021e014a008783e58021e002e0087806e8021e01c6008780728021e007e008784458021e092a06ce8040c19b40103067b0040c20dc0103026b0040c127c0103009f0040c231c010307770040c02c4010300af0040c19d4010305a30040c1884010307830040c19e4010308550040c208c010305ff0040c00b4010300390040c12440129007b841c80202009702810025c1844009708dd0025c18bc0097009f0025c19ec009708370025c09ac0097049f0025c17f40097061d0025c0734009700b70025c231c009707770025c02c4009700af0025c0214009706790025c2154009708230025c17fc0097002d0025c00e400970491004a4003e1152000f81408003e0c22000f83ac8003e0002000f80018003e000e000f80028003e0956000f82548003e04be000f824e8003e0096000f81368003e106a000f8007801ee0a92007b8495801ee00f6008783268021e134e0087845e818c2001f08a90007c0a04001f06110007c126c001f049f0007c003c010f05170043c269c010f06310043c22f4010f00650043c192c010f066d0043c17a4010f06770043c18e4010f0683031b4003e1152000f81408003e0c22000f824d8003e093e000f83248003e010e000f82418003e0d0e000f82408003e0cf6000f83398003e001e00c5831880316016a00c5815380316054a00c58284803160a0600c580de80316012e060e8007c126c001f08a90007c1924001f04830007c1a1c001f04810007c19ec001f06730007c021c001f02810007c1844001f049f0007c0194001f066d0007c19dc001f06370007c1a0c001f06390007c1a54001f05e90007c1464001f000f0325401960cbe0065831e801960d4e00658055801960cae08b08025c22a4009702810025c1844009700010025c000c009700070025c0014009704ab0025c129c009704a90025c097c0097049b0025c12740097049f0025c012c00cb05150032c145c00cb09a70032c18c400cb00650062c134c018b092b0062c18cc018b04850062c17a4018b06390062c1a0c018b06370062c19dc018b066d0062c197c018b063d0062c196c018b07470062c1964018b00bb0062c050c018b06190062c210c018b080b00a6402ee055606ce8032c126c00cb08a90032c144c00cb06910032c120c00cb06870032c120400cb067b0032c19cc00cb06670032c0a0400cb06110032c269c00cb06310032c06e400cb08ab0032c145c00cb05150032c127400cb049f0032c02ec00cb08070032c202400cb07fd0032c023400cb00650062c165c018b080b0062c237c018b08b10062c195c018b06a70062c197c018b06610062c19b4018b00810062c19dc018b06370062c1a0c018b06390062c17a4018b04850062c192c018b06990062c02dc018b00c50063c168c018f01cd0063c073c018f06750063c234c0eed) (ReplayFast.packedGroup 4 0x9b83ac8026e0002009b80038026e000a009b82558026e094e009b812f8026e093a009b828f8026e01b6009b83df8026e0ee6009b830c8026e101a009b80a78026e026a009b82878026e0272009b83078026e00aa009b80e18026e01c2009b80768026e0cee009b831b8026e0d06009b831c8026e0bd2009b83168026e090a009b83258026e013a009b83f88026e0fe6009b84aa8026e01be009b804d803c6025a00f18074803c612a600f18069803c60a7e00f18090803c60d7e00f1806e803c60d6e00f1814e803c60f4200f18084803c60cca00f1833c803c602d600f180c6806ba01db00050076c097c01db014f0076c04e401db08dd0076c18bc01db08370076c09ac01db00030076c001c01db04ab0076c129c01db04a90076c127401db066d0076c197c01db063d0076c198c01db06a70076c1b5401db07a70076c03ac01db02730076c1f3401db00170076c235401db00ed0078c035401e300cb0078c193401e306990078c03bc01e308050078c029401e300dd0078c17e401e300e30078c09c401e3003f0078c09a4027500ef8350803be08ce06c28076c127401db063b0076c1a5c01db00df0076c02e40c9900eb8338803ae0b460766805cc027c01730837005cc09ac017307cd005cc005c017308d5005cc03ac017306c9005cc1a84017307f1005cc2554017300b1005cc02e401db003f0076c00d40f5500eb8475811e201c305d70070c16e4019900df835e8037e0d3200df83638037e096a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9b84048026e100e009b84548026e0502009b83088026e11ba009b83178026e0936009b83248026e0906009b83438026e0902009b833d8026e0ce6009b80078026e106e) (ReplayFast.packedGroup 0 0x9b80638026e0ffa))))
def a15 : List (Nat × Nat) := [(7,0x10007202700b4056026808803c01d), (37,0xe8264a3109744b000f207203501a20cf04e024812006c03081700a004d016007c03a010), (50,0x2fc03901a80cf06482881400920160088020004), (61,0x10007903c41c80d4067832415a0a2), (64,0x64a2fc96001e40f0072033c15a0a204e024812007103601840b8050027813403e01d), (67,0x1888bf258007903c01de0e4067828812409003601680ac050026808003e010), (77,0x10007903901ac0cf051027012405a02b013404401d), (87,0x10007f83f01f40ee07203841bc0db06b035019e0cc05802b815a0a204782300d802c), (92,0x39f97e01fc0f207803401920b00488238116070030813c09a038017807c03a00d), (93,0xb005550518248120010), (98,0xb000f004902400fe071036014009e02f010007c020004), (99,0x8003901ac0cf051028013805a02b013404401d), (100,0xe820f207802b00e002c), (101,0x1e007103601840b805002780bc04001f), (102,0x10007f83c81dc0e406f036c1a00cf06482f814408e), (104,0x6222fc84001e40ee07203841bc0db068033c1920be056828812402e), (111,0xe060f207803900e0064), (112,0x10007f83c81c80db06a034019e0c905f028812408e), (117,0xc400f2072033c17c0ad051023811602e), (119,0xe820fe07903800fc060)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb58454802d6050200b58308802d6000a00b5830c802d604be00b580a7802d6027200b583ac802d6093a00b5831d802d60d2e00b58003802d6093600b5806f802d6090a00b582f4802d60c7200b58341802d60c6e00b5833b802d60cda00b5832f802d60c7a00b58331802d60d4e00b58075802d60daa00b583d3802e20137004b004dc1ff401370809004dc126c013708a9004dc015c01370513004dc1a4401370483004dc1a1c01370481004dc19ec01370673004dc199c013706a9004dc196401370281004dc1844013709a7004dc18c4013701b9004dc22ac01370517004dc14540137000f004dc20dc01370001004dc001c01370005004dc12ac013704a7004dc12a40137049d004dc127c013708b1004dc195c013706a7004dc197c01370661004dc19b40137007b004dc19dc01370087004dc18dc01370683004dc18e4013705e9004dc12140137009b005ac037c016b064b005ac26ac016b061b005ac07e4016b062d005ac0314016b0675005ac1884016b01a3005ac252c03a9004b824d8012e1152004b802b8012e0a26004b83488012e0906004b83438012e0902004b833d8012e0502004b83088012e134e004b83188012e1156004b828b8012e0a2a004b80078012e106e004b80008012e000e004b80028012e0956004b82538012e0952004b812f8012e093a004b824f8012e117a004b80328012e0cda004b833b8012e0c6e004b83418012e0c72004b82f48012e090a004b83258012e0d32004b8025802d6013600b583b9802d6114600b580a6802d601be00b58415802d601960674804dc19ec01370673004dc199c013706a9004dc196401370281004dc18440137049d004dc127c013708b1004dc195c013706a7004dc19840137007b004dc020401bd004b833d8012e0ce6004b83338012e0d52004b832c8012e093e004b830c8012e0096009b84588026e0d4e0656802bc22a400af0281002bc184400af0001002bc000c00af049b002bc127c00af009b002bc18c400af02a7002bc0a9400af01bd002bc015c016b051b005ac1344016b05d1005ac1a54016b0655005ac18e4016b0657005ac1a0c016b06a7005ac18dc016b065f005ac19dc0cd9005780008015e04be005780028015e000e0057804d8015e013a005783fe8015e1012005784038015e1152005781408015e0c22005783188015e054e005781528015e037a005782818015e0a120057848f8015e001e0057841b8015e04d6005780018015e09360057824e8015e093e0057805a8015e0c1e005783df8015e029e005782738015e04c2005782728015e0282005780638015e0ac60057828c8015e0a8a005782b28015e05320057834a8015e0d1a0057846d8015e036e0057831c8015e115a005782428015e0c96005783418015e00e60057835d8015e013e0057831b8015e0e3a005783208015e092a0057824b8015e067a0057842a8015e10460057802b8036e01da00db8038801b2018f00010063c0014018f009b0063c02d4018f08a90063c0a04018f06110063c18c4018f02a70063c0a94018f01bd0063c183c018f05090063c140c018f025f0063c001c018f009d0063c2024018f014f0063c0504018f04e50063c13a4018f02610063c139c018f07bf0063c1ff4018f08070063c141c018f091f0063c24ec018f049b0063c1924018f04830063c1a1c018f04810063c003c018f07590063c12ac018f04a70063c12a4018f049d0063c127c018f054b0063c147c018f06030063c031c01b7091d006dc035c01b700db007ac03c401eb064d007ac24d401eb06bf0496403c6106e00f18135803c6013e00f18065803c6118e00f18338803c6016200f1833c803b6104605fe806dc20dc01b7026b006dc032401b700df006dc1b1c01b7019b006dc193401b70421006dc10ec01b7021d006dc027c01b707cd006dc215401b70475006dc17fc01b7011703154035e052e09108063c20dc018f026b0063c22a4018f049d0063c0a04018f08ad0063c191c018f05e90063c1a0c018f04850063c192c018f06370063c19dc018f06410063c19b4018f08230063c18f4018f019b0063c0874018f05550063c086c018f01f50063c07cc018f00df0063c0a24018f07610063c02c40bfd009d8454802760502009d8308802760c62009d8153802760a06009d828480276013a00c784388031e029205d2804ec22a4013b0281004ec1844013b0631004ec0a9c013b0503004ec1424013b091f004ec126c013b0649004ec120c013b0687004ec1204013b067b004ec19cc013b049d004ec127c013b00b5004ec0524013b0843004ec18f4013b0661004ec19b4013b06a7004ec19dc013b0657004ec18dc013b0683004ec18e4013b0647004ec15f4013b091d004ec2434013b04b103664026e001e009b841b8026e04d6009b84548026e0502009b83088026e0002009b80018026e000e009b80028026e0956009b82538026e0952009b824d8026e093e009b846e8026e0c5e009b80638026e0136009d8266802760a36009d8268802760a3a009d8041802760d2a009d834680276052e009d831c802760d06009d831b802760cee009d8336802760cbe009d831e802760d4e009d832b802761162009d84c8802760caa009d83df80276101a009d8325802760daa009d804f802760196009d8463802760042009d82e3802760162009d83b2802760b46009d80a2802760f06009d801681902013700c7004dc1ff401370809004dc201c01370791004dc22a401370281004dc1844013708dd004dc18bc0137000f004dc20dc01370001004dc0014013704a9004dc097c0137049d004dc026c013b0561004ec158c013b0519004ec157c013b0541004ec1514013b05b3004ec1a34013b08bf004ec1214013b07bf004ec1dcc013b0619004ec1d74013b01f7004ec192c013b014f004ec1a74013b009f004ec1434013b050f004ec1a84013b023f004ec1fc4013b07f3004ec2554013b0651004ec04b4013b096b004ec1aec013b00d7004ec0484013b00fd004ec09440d3d) (ReplayFast.packedGroup 3 0x358341800d60fe600358402800d6014a00358069800d60c6e0035833b800d60cda0035832f800d60c7a00358331800d60d4e00358075800d60f420035836a800d6002e0035806e800d60f4e00358071800d601ce00358453800d6006a086c805ac22a4016b0281005ac1844016b0005005ac1864016b025f005ac053c016b0139005ac20dc016b0759005ac1274016b063b005ac001c016b04ab005ac129c016b04a9005ac02d401b700cb006dc200c01b708c7006dc03a401b700c7006dc1e8401b700dd006dc0a5401b700d3006dc1ce401b706a1006dc1b0c01b7040f006dc1d9c12a100c783398031e0cc600c783328031e0cea00c782d181d9a017308a5005cc03740173069d005cc034c0d41))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x358455800d6134e00358348800d60c6200358241800d6037200358343800d609020035833d800d6009600358404800d60ffa0035804d800d60f7e003583b9800d60c3200358406800d60182003580a7800d6026a00358287800d6027200358307800d600aa0035805a800d60c9600358326800d60bd20035834c800d601be0035831c800d601de) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x358454800d6050200358308800d60eb200358000800d6000e00358002800d6095600358253800d604be0035824d800d6093a0035802b800d60a260035828a800d60a2e) (ReplayFast.packedGroup 0 0x3e001e0035841b800d604d6))))))
def a16 : List (Nat × Nat) := [(7,0x100072028813805a02b013404401d), (78,0x72035819c0a205002300b405602680b0044010), (92,0x38185c01fc0f007202000e206c032014009e030), (99,0x31103c81c80cf05f02a014408e04580b8058028), (107,0x2000f107583a01a00b0), (118,0x8f02780bc03b010007c03a00e), (120,0xc940f005d02b80e206c03081700a004f026807c03a00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50016c12ac005b04a70016c12a4005b025f0016c22a4005b049b0016c127c005b002d0035c144c00d705170035c22ac00d706910035c120c00d705770035c22cc00d706370035c195c00d706770035c22c400d7066d0035c161c00d7065f0035c18f400d708430035c23b400d701970035c15a400d702970035c1fe400d708070035c205400d7014d0035c054c00d701d90035c018c00d7064b0035c20d400d700670035c01a400d700cb0035c19c400d705810035c219400d704d90307401a6119607468033c09a400cf04eb00b6400b60a6e002d829c800b60afe002d82f4800b6090a002d8243800b60ae6002d82a9800b60aa2002d82a7800b60a76002d8454800b60936002d824e800b6093e002d8324800b60d2a002d8241800b60a36002d82bb800b61166002d831b800b60cae002d833b800b61162002d8336800b60b0e002d832f800b60c7a002d848b800b61086002d8476800b6032e002d82b4800b604fa002d83fc800b6100e002d840a800b604e2002d80a6800b602a6002d8320800b603b2002d8325800b6006a002d8411800b6005a0067801c8019e053a006782648019e0d860067834f8019e0202006783168019e0bae006782f28018e039a006380e48018e054e062e801cc14ec00730069001cc046c007308ef001cc25dc0073069f0361400d60a360035829e800d60a7600358467800d60e8e00358307800d60bb60035826b817d2001f00010007c001c001f025f0007c22a4001f049b0007c1274001f000f001ac1fb4006b07eb001ac00d400730549001cc13ec007304f7001cc24ac007308fb001cc12140073063d001cc17a40073066d001cc18e400730677001cc1a0c0c6d00358007800d60fde00358454800d6050200358308800d6000200358003800d6000a0035812f800d6006a00398318800e6134e009c801ac003c006b07ef001ac1fb4006b07e9001ac0a8c006b08a9001ac0a04006b0611001ac0004006b0003001ac0014006b04a7001ac12a4006b025f001ac126c006b049f001ac2374006b062f001ac00d400730517001cc13340073051b001cc1344007305cb001cc1a540073068d001cc20dc00730639001cc1a0c00730637001cc19dc0073066d001cc197c007306a7001cc195c007308b1001cc264400730655001cc186400730149001cc053400730137001cc143400730145001cc16d4007306d5001cc171c0073090b001cc0084007307cd001cc192c0073009f001cc029c007300b103a0400d6115200358140800d60c220035846e800d60c5e00358007800d60fde003583f6800d6000200358003800d6000a00358255800d6094e00358254800d604be0035824d800d6093a0035824f800d600ca00358336800d60cee0035831b800d60d060035831c800d60bd200358242800d60d3200358025800d611620035801a800e60cae00398289800e60a2a00398006800e60d4e00398348800e60c9600398241800e6106a00398343800e609020039833d800e60ce600398333800e60cc200398354800e60cb200398031800e6007200678040802da00c700010031c001c00c700050031c127c00c708a90031c097c00c7000f0031c1fb400c707ef0031c012c00c708b10031c195c00c706a70031c126c00c700350031c144c00c706910031c120c00c706870031c120400c7067b0031c19cc00c706610031c0a0400c706110031c019400c7066d0031c19dc00c706370031c1a0c00c706390031c17a400c7000d0031c192c00c708350031c06e400c705150031c1fac00c707e90031c12ac00c704a70031c12a400c700090031c165c00c7003b0031c237c00c7038f0031c05d400c702690031c05b400c7052b0031c13ac00c704ed0031c066c00c700570031c02fc00c702a10031c1ed400c705b90031c219c00c7055501104015e0bb20057830e80752009706190025c1dcc02990035824d800d6115200358324800d6090600358343800d609020035833d800d60ce600358333800d60d520035832c800d6093e00358000800d6000a00358003800d6050200358308800d6001e003583f7800d600ca00358336800d60cee0035831b800d60d060035831c800d60d2a0035828c800d6093a003582f4800d6090a0035834c800d611ba00358317800d60fda003583f4800d6000600358255800d6094e00358254800d611620035832b800d6116a00358353800d60cc20035801a8012e0072004b80438012e016e004b80408012e0c96004b83d88012e0c5a004b80628012e0cea004b84988012e0a96004b80c58012e0c4201a2801cc1274007305e9001cc121400730699001cc0a8c007307e7001cc1eb4007307df001cc1f8c0073064b001cc18b40073009f001cc1fcc00730955001cc04b40073011d001cc1804007306bf001cc1b0c0073069f001cc194400730853001cc0444007300fd001cc25ac0e750035824f800d611620035833d800d60ce600358333800d60d520035832c800d60a3200358140800d60c22003583f7800d600ca00358336800d60fd20035824e800d600120035801d800d611be003582ed800d60c4600358134800d602d2003582fa800d60cf200358307800d60c6600358133800d610aa003580aa800d602b200358367800d60dae0035833f800d6092200358258800d6092e00358412800d60fb60035801c800d60d7e00358037800d600ce00358035800d600da003582b7800d600c600358263800d60982073a8007c22a4001f02810007c1844001f00010007c000c001f00070007c0014001f04ab0007c097c001f049b0007c1274001f049f0007c003c006b04d3001ac1354006b0547001ac1524006b04fb001ac13dc006b092b001ac18cc006b0485001ac17a4006b0639001ac22b4006b0683001ac18dc006b0677001ac19b4006b065f001ac18f4006b065b001ac1964006b00bb001ac210c006b08fb001ac15a4006b0807001ac204c006b0221001ac0a5c006b01dd001ac0524006b014d001ac1424006b050f001ac0a9c006b022d001ac074c0c61) (ReplayFast.packedGroup 3 0x6370016c195c005b06770016c22c4005b066d0016c18f4005b08430016c065c005b05690016c09f4005b07eb0016c1e3c005b07f90016c201c005b08170016c2054005b08130016c09c4005b002d0022c1904008b06310022c173c008b06470022c0a9c008b02a50022c1694008b089f0022c01cc008b05010022c183c008b06350022c144c008b05250022c14a4008b05270022c1604008b04e70022c1b34008b06290022c17d4008b05a70022c19c4008b04950022c124c008b04970022c0d0c008b03350022c21f4008b00170022c01b4008b08350022c01c40089006b8324801ae0a2606908016c003c005b057f0016c17a4005b05530016c153c005b053d0016c14ec005b00010016c001c005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8140800b60516002d841a800b612aa002d80fb800b6023a002d84b3800b61246002d810f82582001f00010007c001c001f00050007c12a4001f025f0007c22a4001f049b0007c1264001f049f0007c0a04001f000f0016c13fc005b05370016c14ec005b053d0016c153c005b05530016c1a14005b006b0016c120c005b05770016c22cc005b) (ReplayFast.packedGroup 0 0xb6050e))))
def a17 : List (Nat × Nat) := [(7,0x13805a02b013404401d), (22,0x1dac2000f3072035015a09c03f81b00c205c02d813c09a01d), (26,0x17401ca0db06a033c17c0a0047022404401e), (28,0xe820fc07282e80f407103601840b803e01e00ec05401a), (37,0x1c80d406782c01440a00490244118010), (43,0x1e40f107203781a80cf065031814408e), (49,0x3bc1a20cf), (51,0x1b40ba0558270136092), (52,0x17401e40d406782f814009a049023804401e), (53,0x6b106a01680ac054)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8402801360f9e004d8206801360faa004d83d38013610a6004d807f8220a002b0287000ac22bc002b067b000ac19cc002b0667000ac1aa4002b0659000ac0a04002b0611000ac2374002b062f000ac12b4002b049b000ac1274002b049f000ac22c4002b0657000ac1a9c002b065f000ac1984002b066d000ac19dc002b0637000ac1a0c002b0639000ac1cf4002b0485000ac1a64002b00150026c13cc009b04cd0026c1344009b04f50026c1474009b06cb0026c1b0c009b004d0039c0a8c00e707e90039c1fac00e705cb0039c20dc00e7002f0039c004c00e700a30039c01c400e7076d0039c192c00e707b10039c1f8400e707e70039c170400e7069f0039c02dc00e707f30039c034c00e700ff00c0401c6005e0071841b801c604d600718143801c6016200718383801c601da0071814e801c6036206788026c12b4009b051d0026c1afc009b049d0026c1214009b06990026c127c009b08b10026c195c009b06a70026c197c009b066d0026c19ec009b06730026c199c009b02810026c1844009b08dd0026c18bc009b02870026c12bc009b007b0026c02dc009b004d0038c09ac00e308370038c00bc00e300130038c028c00e3006f0038c192c00e300710039c09fc00e7003f0039c017c00e700e30039c04a400e706ff0039c01cc010305c10040c2014010300d30040c041c01030925039d401ce04fe0073824e801ce093e007383dc801ce0f76007383d9801ce05620073833f801ce056e0073806a801ce0f9605828038c184400e308dd0038c18bc00e300a30038c00bc00e304f50038c13cc00e300710039c170400e707f30039c201400e700d30039c266c00e701810039c19e400e7029d0039c2054036100718308801c611ba00718317801c6014600718017801c6106e00718135801c60a3a00718143801c60542007182dc801c603f60071842f801c604aa00718484801c6053a00718121801c60dfe0071807680ada00df00a30037c09ac00df08a10037c200c00df00b10037c03a400df003f0037c20741149004d82e5801360d5a004d84bf8013604fe004d83ff801360f8e004d82e0801360b92004d815b801360142004d84028266a002b0287000ac126c002b08af000ac127c002b08b1000ac195c002b06a7000ac197c002b066d000ac19dc002b0637000ac1a0c002b0639000ac1cf4002b0485000ac19ec002b0673000ac1984002b0667000ac1aa4002b0659000ac0a04002b0611000ac2374002b062f000ac12bc002b049d000ac147c002b06cf000ac1504002b0545000ac18cc002b058f000ac1d74002b069d000ac0054009b02a30026c01bc009b08370026c013400e3076d0038c192c00e307b10038c1f8400e307e50038c1a8400e306510038c1fcc00e309670038c04cc12d9004d805180136106e004d8135801360fd2004d805880136009a007183ba801c605fe00718310801c6044e07668037c1fac00df07ed0037c1fa400df02a30037c150400df04850037c127400df05450037c1d7400df069d0037c127c00df08b10037c195c00df06a70037c198400df02810037c184400df08dd0037c18bc00df00090037c237c00df00450037c1a8400df004d0037c028400df006d0037c192c00df07e10037c1f9c00df01fd0037c088400df01770037c13ac0335006d841a81642009b05410026c1514009b075d0026c1a74009b06a10026c0a8c009b012d0026c03a4009b011d0026c259c009b08470026c1f7c009b06510026c0c9c009b096d0026c20740171004583f5801160fda004583f4801160f5a004583da801160406004581108011602ee004582758066a002b0287000ac147c002b0541000ac126c002b08af000ac127c002b08b1000ac195c002b06a7000ac197c002b066d000ac19dc002b0637000ac1a0c002b0639000ac1cf4002b0485000ac1274002b0545000ac1d74002b069d000ac157c002b0563000ac19ec002b0673000ac1984002b0281000ac1844002b08dd000ac18bc002b04af000ac12b4002b00150022c09ac008b08370022c00bc008b00130022c028c008b00330022c09fc008b07f90022c00fc008b005f0022c02c4008b00e30022c045c008b01290022c1bfc008b00450026c192c009b004d0036c1a8400db09670036c041c00db08f30036c1aec00db03270036c170c00db080504924013604fe004d82b1801360ac2004d824e80136093e004d81508013603f6004d8478801360f72004d812b801360f76004d83d980136064e004d833a80136052a004d818180136061a004d83e58160a008b02870022c0a2c008b07870022c07dc008b0251034f400ce014600338017800ce106e00338135800ce0aca003382b1800ce050e003382d9800ce0d42003383f9800ce007e0033808b800ce0dfe003384b3800ce021600338409800ce0cf2003380c6806ca002b0287000ac147c002b0541000ac126c002b08af000ac127c002b08b1000ac195c002b06a7000ac197c002b066d000ac19dc002b0637000ac1a0c002b0639000ac1cf4002b0485000ac1274002b0545000ac1d74002b069d000ac19cc002b0661000ac0a04002b0611000ac2374002b062f000ac0024002b0033000ac16cc002b0045000ac1a84002b0275000ac20e4002b084b000ac20b4002b0327000ac0bb4002b0675000ac0354002b0805000ac0374002b004d000ac005400db00e50444400ce050e0033813f800ce0f5e003383ff800ce0f8e00338400800ce0d420033833a800ce061a00338181800ce01420033800a800ce01b200338019801b60216006d8028801b61336006d8381801b6107e08888022c0a1c008b08af0022c237c008b051f0022c1504008b04850022c1274008b05450022c1d74008b069d0022c132c008b02810022c1844008b08dd0022c18bc008b05b30022c1a84008b002d0022c192c008b061b0022c07f4008b020d0022c216c008b059f0022c25a4008b09090022c07c4008b04eb0022c204c008b00370022c23ec008b07950022c2124008b026f0022c21640c25) (ReplayFast.packedGroup 4 0x1360c32004d833980136093a004d831d801360d2e004d8140801360c22004d846e801360c5e004d825680136093e004d80268017e09a2005f828e8017e10e2005f83198017e029a005f80a48017e0b7e005f81308017e0286005f80a28017e0b6a005f80e98017e0a1e005f82e28017e0c3e005f841b8017e005e005f80518017e00b6005f80398017e0102005f814e8017e04fe005f801f8017e0162005f83b68017e12aa005f84638017e107e005f83cf8017e0b82005f812b8017e0676005f83638017e0d92005f84688017e0ca2005f811a81aba00b705c5002dc028c00b7002f002dc20dc00b704ad002dc147400b706bf002dc0a1c00b704af002dc193400b7074f002dc0d1c00b700d5002dc1f2c00b707cd002dc1dd400b708d1002dc017c00b706ff002dc1cec00b704c7002d402060b8a0081805180206005e0081841b8020600e60081814e802060bca008182e0802060fe6008184aa802060162003e8039c028c00e702870039c1c1c00e706ff0039c1db400e70821001f401360c32004d814380136115e004d83088013611ba004d8317801360a3e004d8025801360156004d83b9801360ac6004d82af801360a8a004d813a801360ff6004d840c80136107a004d841580136108a004d82048013607e6004d81f7801360cc2004d80a8801360b66004d82d68013601aa004d835380136026e004d84bd801360b42004d836a801360142))
def a18 : List (Nat × Nat) := [(10,0x32503901ac0d4067828013809004601b00b805b028013409402c011007402000a), (25,0x76b32518842000f306782f815a08b03601700b604f025007c03a00e), (34,0x4041fe0ea072033c1980ad050027c11c08c04581b005801e), (38,0x37698882000e406b035019e0a004882300b805b028013409402c011007402000a), (45,0x1bb4c4455507803901c00ae04f024c0c806002e016c0a004f025008803a00e), (54,0x58010006102f01700a001d), (55,0x3a11c0c1e00e403881b00c806102e016c0a004f010007c03400e), (56,0xc946210b082f81780b204d01780b805b025007c03a00e), (57,0x4f01e80c205c02d814009e04a010007c03400e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49f000ac145c002b067b000ac19cc002b0005000ac165c002b08b1000ac195c002b0515000ac0a1c002b04ad000ac126c002b049d000ac0194002b06a7000ac237c002b038f000ac19b4002b0661000ac01dc002b0177000ac17d4002b0679000ac19dc002b0269000ac05b4002b015d000ac14ac002b0637000ac19fc002b0683000ac2094002b0639000ac1a24002b063b000ac1a5c002b0007000ac2274002b00b7000ac1b24002b0737000ac004c002b06a1000ac1fc41335001381508004e0b7202528003c19d4000f05a303b340016059200088001c22a4000702810001c1844000708dd0001c18bc0007000f0001c0a1c000704ad0001c0004000700030002c001c000b04a30002c0014002704ab0009c129c002704a90009c097c0027049b0009c12740027049f0009c1a2c002706490009c22bc0027063b0009c120c002706970009c1a1c002704810009c19ec002706730009c199c002700150009c09b4002707ef0009c201c002708090009c1ff4002700250009c1334002704d10009c1474002706330009c1afc0027002d0009c202c002707bf0009c2034002705c50009c07dc0027002f0009c028c00270013000ec00740043064b0010c0ce40043064d0010c1cf40043007b0010c037c004306390010c016c004306830010c09cc004305a30010c0514004308630010c1e0c004306370010c09c40043018b0010c1904004306b70010c03b40043010d0010c033c0e21001d8140800760c22001d846e800760c5e001d82e2800760146001d8017800760c32001d828e8007609a2001d826680076050e001d845780076095a001d824d80076093a001d824f8007600e6001d802680076053a001d82e0800760b72001d82f2800760b6a001d80a78007604b6001d8287800760272001d802a80076002e001d8242800760e7a001d831c800760d06001d831b800760cee001d8336800760cbe001d8331800760d4e001d832b800760daa001d832a800760f4e001d8010800760eca001d8024800760162001d8013800760052001d8463800760f0e001d804980076003a003f8364800fe069e003f8128800fe0ca2003f811980cfa002f04ad000bc1afc002f006f006f4004e01460013833d8004e0ce6001381438004e095e001382568004e093a0013824f8004e04c20013800b8004e0b5200138009800fe1322003f832b800fe0d4e003f832f800fe0cc2003f8336800fe0cea003f82d1800fe10c6003f83c1800fe04e2003f80c5800fe0cf2003f82a5800fe051a003f8394800fe021a07148016c12b4005b051d0016c1afc005b04f50016c1344005b04cd0016c13cc005b07fd0016c201c005b07ef0016c09b4005b02870016c22bc005b06a90016c1964005b02810016c1844005b08dd0016c18bc005b049b0016c1274005b049f0016c22c4005b02af0016c1b2c005b06570016c01ec005b06a70016c0af4005b065f0016c19b4005b06770016c18dc005b06830016c18e4005b073d0016c1214005b002d001fc09ac007f002f001fc028c007f0013001fc01bc007f064b001fc1f0c007f02a9001fc0084007f0043001fc1bfc007f029d001fc00cc007f05c1001fc042c007f01b1015b400ce0b72003380fd81792005b02bd0016c127c005b08b10016c195c005b04ad0016c1474005b06bf0016c1ff4005b08090016c09b4005b049d0016c1ab4005b008d0016c0ae4005b00990016c200c005b08a10016c1ddc005b00e90016c0ac4005b08a50016c168c005b01470016c0684005b01a30016c1e84005b018b0016c0ab4005b017f02a540096002a002583fe80096101200258403800960f22002583f78009604da0025833d80096093a0025831d80096050e00258457800960502002583088009611ba0025831780096095e0025828f800960ac2002582af800960a82002582a2800960b66002582b9800960d3600258016800960c3200258405800960f7e00258406800960ee6002580fb80096029e0025812d80096026a00258286800960a1e0025809c800960c1e0025811f80096004a00338017800ce014600338019800fe00be003f8326800fe08d2003f8231800fe0fe6003f83fa800fe007e00718094825b200bf00a3002fc00bc00bf0565002fc158c00bf07fd002fc201c00bf026d002fc013400bf0411002fc1a9400bf079f002fc01b400bf00b1002fc1dd400bf00ed002fc109400bf0443002fc06240365004d83f98013612aa004d8058800fa006705450019c19cc0067049f0019c0a04006700170019c1824006706cd0019c195c006706a70019c197c006706610019c19d4006707670019c0624006702230019c066c006709230110400960aca002582af800960e8e002581aa80096077e002581d38009606ea0025832f800960f4e002583cf8009601260025804c8009600da0025805680096004a00338132800ce003a003380d4819ba005b07ef0016c1ff4005b02810016c1844005b08dd0016c18bc005b02870016c147c005b05b30016c1514005b05410016c22bc005b067b0016c19cc005b06670016c1aa4005b06590016c12bc005b049b0016c1274005b049f0016c22c4005b06cf0016c0bd4005b032f0016c195c005b06330016c163c005b06a70016c197c005b066d0016c19dc005b06370016c1a0c005b06390016c1cf4005b04850016c1d74005b069d0016c00b40067064b0019c0234006700130019400560cf60015814380056115e00158140800560c220015846e800560c5e0015825780056095a0015824e80056093e0015800a801360c32004d80268017e0546005f83f48017e0fda005f83f58017e0096005f80a68017e0292005f82798017e09a2005f827a8017e0a3a005f82e58017e04c2005f80a18017e028a005f82da8017e0a1a005f83198017e106e005f80518017e1216005f802f801c60eda00718326801c60e9e0071802d801c60d32007183ba801c60f5a007183ef801c60d860071808b801c612ce05c0802fc028c00bf0837002fc02c400bf0071002fc1dd40ce1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x633000ec1b4c003b0511000ec02ec003b0659000ec196c003b065f000ec0074004308cb0010c21ec004305f70010c17f4004301d30010c0b7c0043015d0010c055c004306e90010c0b84004306d90010c1b9c004307db0010c0144004307d30010c1b74004306e50010c0094004308390010c16ac004308fb0010c0854004300210013c0b6c004f07a3037040096113a02e68010c13f40043078f0010c205c004308150010c1b8c0043066f0010c018405c5001d827e8007609ee001d827d8007609a6001d804c80076050e001d81348007602da001d813d80076102a001d847d800760366001d841c80076053a001d8173800760e0e08a0800ac0a04002b0611000ac2374002b062f000ac0264002b) (ReplayFast.packedGroup 2 0x2b06db000ac127c002b0281000ac1844002b0517000ac19ec002b0673000ac0014002b0597000ac199c002b065d000ac0a1c002b08bd000ac07dc002b0515000ac2374002b062f000ac12bc002b0099000ac1b7c002b0015000ec133c003b04f9000ec134c003b0547000ec13ec003b04f7000ec0b74003b))))
def a19 : List (Nat × Nat) := [(1,0x72035819e09c02b013404401d), (2,0xbf40e406a033c1920a004f024812002c0110078020004), (3,0x1888bf20f2072033c17c0ad051023811602e), (9,0x10007f83d81e40e406f033c17c0a2), (10,0x64a08003901ae0d406782f814009c04802300d806102e016c0a004d02500b004402000f007402000a), (11,0x1c0c1e40f007201b00c806102e016c0a004f010007c03400e), (18,0x78028c12006c03081700b605002780bc040010), (25,0x10007f83e81e40e4070833c17c0a2), (38,0x2780fe06102f013c09a02000f807403400e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x49d0014c127c005300650014c237c0053066d0014c19d4005300770014c19dc005306790014c18dc005306830014c18e4005306890014c18ec005300270014c20d400410027818f8009e0632002780508009e01a6002784028266a004300990010c2274004300b70010c0cac004307370010c1fc4133500158140800560c220015845e80056095a0015828a800560d7e001580dc800560a2e0015846e800560c5e0015814380056095e0015824d80056093a0015824f80056002a00218240800860d0e00218241800860d1e00218242800860c960021834c8008612560021841a8008601320021836180086003a002182cb8008611be002181c78008602ee002182fa8008604d2002180b68008609da002182958008600ae0021800980086016e00218350800861006002184508008601a6002180968008601d20021838380086124a0021808381cea003b08dd000ec18bc003b02cb000ec1aac003b007b000ec1964003b02d5000ec1b3c003b0777000ec18cc003b02cd000ec168c003b062103b34005605020015830880056093e0015800e80056106a0014800ec145c003b067b000ec19cc003b0005000ec165c003b08bd000ec1454003b08dd000ec18bc003b0287000ec0bbc003b02e5000ec01ec003b0065000ec237c003b038f000ec0c64003b066d000ec05dc003b05f5000ec19e4003b0269000ec05b4003b052b000ec001c003b0013000ec0354003b07d1000ec0c7c003b00a1000ec20141335) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x298242800a60c960029834c800a6106a0029804c800a60d8600298014800fe0f5e003f83ff800fe0f8e003f8350800fe0fe2003f8017800fe01be003f83bb800fe01a6003f84cd80bea005f0297000d400a6050200298308800a611ba00298317800a601320029841a800a604fe0029828a800a6095a00298165800a600f60029816a800a61006002983bb800a6059a0029849f800a60f920029816c800a6059e002980698266a000b07fb0002c1fe4000b002d0002c09fc000b02810002c1844000b049f0002c19ec000b06730002c0014005307af0014c1ffc005307c70014400b609f6002d827b800b611f602dc8014c19ec005306730014c0a04005306110014c23740053062f0014c126c0053) (ReplayFast.packedGroup 1 0x16095a0005824d80016093a0005800a8001604fe000583fd800160ff20005801680016000a00298240800a60d0e00298241800a60d1e))))
def a20 : List (Nat × Nat) := [(2,0x4001e40e407003681ae0d4067833014009c049024011806c02e016c0a004f026812805802200f007402000a), (14,0x8003c81c80d4067832417c0a204f024812006c03081780b8050016008804001e0090040014004), (16,0xe2e0fe07903c012006c03081700b6050027812807c03b017808003a010), (19,0xfe078038012006002e016c09e04a01f00ec03a010), (22,0x2f01600a30480230058010), (23,0x8003c41c80da06b83501980a204f827009401e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s21 := by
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
  exact h21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1257 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1257 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1257 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1257 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1257 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1257 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1257 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1257 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1257 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1257 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1257 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1257 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1257 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1257 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1257 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1257 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1257 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1257 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1257 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1257 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1257 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1257 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1257 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1257 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1257 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1257 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1257 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1257 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1257 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1257 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1257 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1257 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1257 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1257 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1257 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1257 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1257 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1257 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1257 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1257 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1257 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1257 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1257 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1257 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1257 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1257 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1257 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1257 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1257 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1257 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1257 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1257 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1257 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1257 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1257 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1257 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1257 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1257 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1257 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1257 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1257 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1257 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1257 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1257 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1257 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1257 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1257 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1257 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1257 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1257 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1257 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1257 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1257 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1257 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 50, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1257 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4786) : outRef i%2≠0 → outRef i/2<1257 ∧ newAt (outRef i/2)=i := by
  by_cases he0_37 : i<2368
  · by_cases he0_18 : i<1152
    · by_cases he0_9 : i<576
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
            · by_cases he7_8 : i<512
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
      · by_cases he9_13 : i<832
        · by_cases he9_11 : i<704
          · by_cases he9_10 : i<640
            · have h := routePg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases he11_12 : i<768
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
        · by_cases he13_15 : i<960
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
    · by_cases he18_27 : i<1728
      · by_cases he18_22 : i<1408
        · by_cases he18_20 : i<1280
          · by_cases he18_19 : i<1216
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
          · by_cases he20_21 : i<1344
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := routePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
        · by_cases he22_24 : i<1536
          · by_cases he22_23 : i<1472
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
      · by_cases he27_32 : i<2048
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
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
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
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
  · by_cases he37_56 : i<3584
    · by_cases he37_46 : i<2944
      · by_cases he37_41 : i<2624
        · by_cases he37_39 : i<2496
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
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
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
      · by_cases he46_51 : i<3264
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
    · by_cases he56_65 : i<4160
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
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
      · by_cases he65_70 : i<4480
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
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4786 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4786 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4786 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4786 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4786 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4786 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4786 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4786 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4786 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4786 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4786 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4786 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4786 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4786 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4786 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4786 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4786 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4786 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4786 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 41, newAt (1216+i.val)<4786 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1257) : newAt i<4786 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_10 : i<640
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
